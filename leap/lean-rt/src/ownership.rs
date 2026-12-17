//! The ownership discipline of Lean's IR (`Lean.Compiler.LCNF.ExplicitRC`, `ExpandResetReuse`), checked on a decoded
//! function: every reference a value of a type that may be a reference holds is consumed exactly once on every path
//! (by `dec`, `del`, a `ret`, an owned argument of a call, a field of a constructor or closure, a `set`, a `reset`), a
//! borrowed one never. References are counted by value: a variable, or every projection of one field of one cell (they
//! are the same object). A projection is borrowed from its cell, usable while the cell is, owned only through `inc`s.
//! A global constant (a call without arguments) is persistent: borrowed for good, consumed without a reference, and the
//! borrowing getters' results (`Array.getInternalBorrowed`, `get!InternalBorrowed`, `ugetBorrowed`) are borrowed from
//! their array. Where `isShared y` is false, y is exclusive: each of its fields' references belongs to the field's
//! value, its projections (expanded reset/reuse); a `set` refills a field, `del` frees the cell without its fields, and
//! passing the cell on refills the fields not set from their values (the self-sets Lean drops). In an alternative for a
//! constructor without fields, and for an erased join point argument, the value is a scalar and holds no reference.
//! Every executor of the IR (the interpreter, native code) trusts these counts, so a violation is a use after free, a
//! double free or a leak.
use crate::ir::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A path's references.
#[derive(Clone, Default)]
struct State {
    /// The value each variable denotes (itself unless it is a projection or an alias).
    value: FxHashMap<u32, u32>,
    /// The references each value owns.
    owned: FxHashMap<u32, u32>,
    /// A borrowed value's owner (a variable); `u32::MAX` for one borrowed for good (a borrowed parameter, a constant).
    from: FxHashMap<u32, u32>,
    /// The value of each field of a cell read so far.
    field: FxHashMap<(u32, u32), u32>,
    /// The constructor (or value) a `case` on the path chose, carried into join points.
    known: FxHashMap<u32, u32>,
    /// Scalars (by the alternative the path took, or an erased argument) and constants: consumed for free.
    free: FxHashSet<u32>,
    /// The cells the path knows exclusive, and the fields of each whose reference its value took.
    exclusive: FxHashSet<u32>,
    holes: FxHashMap<u32, Vec<u32>>,
    next: u32,
}

/// A hash of a projected state (its values numbered in order): equal states hash equal.
fn key(st: &State) -> u64 {
    use std::hash::{Hash, Hasher};
    fn sorted<T: Ord + Clone>(it: impl Iterator<Item = T>) -> Vec<T> { let mut v: Vec<T> = it.collect(); v.sort(); v }
    let mut h = rustc_hash::FxHasher::default();
    sorted(st.value.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
    sorted(st.owned.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
    sorted(st.from.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
    sorted(st.field.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
    sorted(st.known.iter().map(|(a, b)| (*a, *b))).hash(&mut h);
    sorted(st.free.iter().copied()).hash(&mut h);
    sorted(st.exclusive.iter().copied()).hash(&mut h);
    sorted(st.holes.iter().map(|(a, b)| (*a, b.clone()))).hash(&mut h);
    h.finish()
}

struct Check<'a> {
    code: &'a Code,
    counted: FxHashSet<u32>,
    shared: FxHashMap<u32, u32>,
    params: &'a dyn Fn(u32) -> Option<Vec<Param>>,
    name: &'a dyn Fn(u32) -> String,
    depth: u32,
    /// Blocks left to check: paths multiply through `case`s and join points.
    budget: u32,
    /// Whether some path went unchecked, past the budget.
    exceeded: bool,
    /// The variables each join point's body reads, those of the join points it jumps to included.
    reads: Vec<FxHashSet<u32>>,
    /// The join points checked, each in the states it was entered in.
    seen: FxHashSet<(u32, u64)>,
    /// The alternatives (scrutinee, constructor) and join points (`u32::MAX`, index) the current path took.
    path: Vec<(u32, Option<u32>)>,
}

/// Blocks the check of one function visits at most.
const BUDGET: u32 = 200_000;

/// Whether a value of type `ty` may be a reference (`isPossibleRef`): `tagged` is always a scalar.
fn counted(ty: &Ty) -> bool {
    ty.is_obj() && !matches!(ty, Ty::Tagged)
}

/// The variables `b` reads; `jps` the variables each join point reads.
fn reads(b: &Block, jps: &[FxHashSet<u32>], out: &mut FxHashSet<u32>) {
    let args = |ys: &[Arg], out: &mut FxHashSet<u32>| for y in ys { if let Arg::Var(y) = y { out.insert(*y); } };
    for i in &b.instrs {
        match i {
            Instr::VDecl(_, _, e) => match e {
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => args(ys, out),
                Expr::Reuse(y, _, _, ys) | Expr::Ap(y, ys) => { out.insert(*y); args(ys, out) }
                Expr::Reset(_, y) | Expr::Proj(_, y) | Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Unbox(y)
                | Expr::IsShared(y) | Expr::Box(_, y) => { out.insert(*y); }
                Expr::Lit(_) => {}
            },
            Instr::Set(x, _, a) => { out.insert(*x); args(std::slice::from_ref(a), out) }
            Instr::SetTag(x, _) | Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _) | Instr::Inc(x, _, _)
            | Instr::Dec(x, _, _) | Instr::Del(x) => { out.insert(*x); }
        }
    }
    match &*b.term {
        Term::Case(_, x, _, alts) => { out.insert(*x); for (_, _, a) in alts { reads(a, jps, out); } }
        Term::Ret(a) => args(std::slice::from_ref(a), out),
        Term::Jmp(j, ys) => { args(ys, out); out.extend(jps[*j as usize].iter().copied()); }
        Term::Unreachable => {}
    }
}

fn collect(b: &Block, out: &mut FxHashSet<u32>) {
    for i in &b.instrs {
        if let Instr::VDecl(x, ty, _) = i && counted(ty) { out.insert(*x); }
    }
    if let Term::Case(_, _, _, alts) = &*b.term {
        for (_, _, a) in alts { collect(a, out); }
    }
}

/// Functions outside the discipline: the borrowing getters' boxed variants return the borrowed element, as the getters
/// do.
pub fn exempt(name: &str) -> bool {
    matches!(name.strip_suffix("._boxed"), Some("Array.getInternalBorrowed" | "Array.get!InternalBorrowed" | "Array.ugetBorrowed"))
}

/// Check `code`, of parameters `params`; `callee` gives a called function's parameters, `name` its name: whether every
/// path was checked (none past the budget), or the first violation found and its path.
pub fn check(code: &Code, params: &[Param], callee: &dyn Fn(u32) -> Option<Vec<Param>>, name: &dyn Fn(u32) -> String) -> Result<bool, String> {
    let mut counted_vars = FxHashSet::default();
    let mut st = State { next: code.nvars, ..State::default() };
    for p in params {
        if !counted(&p.ty) { continue; }
        counted_vars.insert(p.x);
        if p.borrow { st.from.insert(p.x, u32::MAX); } else { st.owned.insert(p.x, 1); }
    }
    collect(&code.body, &mut counted_vars);
    for jp in &code.jps {
        for p in &jp.params { if counted(&p.ty) { counted_vars.insert(p.x); } }
        collect(&jp.body, &mut counted_vars);
    }
    let mut jp_reads = vec![FxHashSet::default(); code.jps.len()];
    loop {
        let mut changed = false;
        for (j, jp) in code.jps.iter().enumerate() {
            let mut r: FxHashSet<u32> = jp.params.iter().map(|p| p.x).collect();
            reads(&jp.body, &jp_reads, &mut r);
            if r.len() != jp_reads[j].len() { jp_reads[j] = r; changed = true; }
        }
        if !changed { break; }
    }
    let mut c = Check { code, counted: counted_vars, shared: FxHashMap::default(), params: callee, name, depth: 0, budget: BUDGET, exceeded: false, reads: jp_reads, seen: FxHashSet::default(), path: Vec::new() };
    c.block(&code.body, st).map(|()| !c.exceeded).map_err(|e| {
        let steps: Vec<String> = c.path.iter().map(|&(x, a)| match (x, a) {
            (u32::MAX, Some(j)) => format!("jmp({})", code.jps[j as usize].params.iter().map(|p| format!("x_{}", p.x)).collect::<Vec<_>>().join(" ")),
            (x, Some(k)) => format!("x_{x}={k}"),
            (x, None) => format!("x_{x}=default"),
        }).collect();
        format!("{e}; path: {}", steps.join(" "))
    })
}

impl Check<'_> {
    fn val(st: &State, x: u32) -> u32 {
        st.value.get(&x).copied().unwrap_or(x)
    }

    fn valid(&self, st: &State, x: u32) -> bool {
        let mut v = Self::val(st, x);
        if st.free.contains(&x) || st.free.contains(&v) { return true; }
        for _ in 0..1024 {
            if st.owned.get(&v).is_some_and(|&n| n > 0) || st.free.contains(&v) { return true; }
            match st.from.get(&v) {
                Some(&u32::MAX) => return true,
                Some(&p) => v = Self::val(st, p),
                None => return false,
            }
        }
        false
    }

    fn use_(&self, st: &State, x: u32, what: &str) -> Result<(), String> {
        if !self.counted.contains(&x) || self.valid(st, x) { return Ok(()); }
        Err(format!("{what} reads x_{x}, which holds no reference"))
    }

    /// Take one reference of `x`'s value.
    fn take(&self, st: &mut State, x: u32, what: &str) -> Result<(), String> {
        let v = Self::val(st, x);
        match st.owned.get_mut(&v) {
            Some(n) if *n > 0 => { *n -= 1; Ok(()) }
            _ if st.free.contains(&x) || st.free.contains(&v) => Ok(()),
            _ => Err(format!("{what} consumes x_{x}, which owns no reference")),
        }
    }

    fn consume(&self, st: &mut State, x: u32, what: &str) -> Result<(), String> {
        if !self.counted.contains(&x) { return Ok(()); }
        self.take(st, x, what)?;
        // A cell passed on holds its fields: those not set again take a reference of their value.
        if let Some(holes) = st.holes.remove(&x) {
            st.exclusive.remove(&x);
            for i in holes {
                let f = st.field[&(x, i)];
                match st.owned.get_mut(&f) {
                    Some(n) if *n > 0 => *n -= 1,
                    _ if st.free.contains(&f) => {}
                    _ => return Err(format!("{what} consumes x_{x}, whose field {i} lost its reference")),
                }
            }
        }
        Ok(())
    }

    fn consume_args(&self, st: &mut State, args: &[Arg], what: &str) -> Result<(), String> {
        for a in args {
            if let Arg::Var(y) = a { self.consume(st, *y, what)?; }
        }
        Ok(())
    }

    fn own(&self, st: &mut State, x: u32) {
        if self.counted.contains(&x) { *st.owned.entry(x).or_default() += 1; }
    }

    /// The value of field `i` of cell `y`, made on its first read: borrowed from the cell, or owning the field's
    /// reference when the cell is exclusive.
    fn field_value(st: &mut State, y: u32, i: u32) -> u32 {
        if let Some(&f) = st.field.get(&(y, i)) { return f; }
        let f = st.next;
        st.next += 1;
        st.field.insert((y, i), f);
        st.from.insert(f, y);
        if st.exclusive.contains(&y) {
            *st.owned.entry(f).or_default() += 1;
            st.holes.entry(y).or_default().push(i);
        }
        f
    }

    fn block(&mut self, b: &Block, mut st: State) -> Result<(), String> {
        if self.budget == 0 { self.exceeded = true; return Ok(()); }
        self.budget -= 1;
        for i in &b.instrs {
            match i {
                Instr::VDecl(x, _, e) => match e {
                    Expr::Ctor(info, ys) => {
                        self.consume_args(&mut st, ys, "a constructor")?;
                        self.own(&mut st, *x);
                        st.known.insert(*x, info.cidx);
                    }
                    Expr::Reuse(y, info, _, ys) => {
                        self.consume(&mut st, *y, "reuse")?;
                        self.consume_args(&mut st, ys, "reuse")?;
                        self.own(&mut st, *x);
                        st.known.insert(*x, info.cidx);
                    }
                    Expr::Reset(_, y) => { self.consume(&mut st, *y, "reset")?; self.own(&mut st, *x); }
                    Expr::Proj(i, y) => {
                        self.use_(&st, *y, "proj")?;
                        // A scalar field holds no reference.
                        if self.counted.contains(x) {
                            let f = Self::field_value(&mut st, *y, *i);
                            st.value.insert(*x, f);
                        }
                    }
                    Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Unbox(y) => self.use_(&st, *y, "a read")?,
                    Expr::IsShared(y) => { self.use_(&st, *y, "isShared")?; self.shared.insert(*x, *y); }
                    Expr::Fap(_, ys) if ys.is_empty() => { st.from.insert(*x, u32::MAX); st.free.insert(*x); }
                    Expr::Fap(f, ys) => {
                        let from = match (self.name)(*f).as_str() {
                            "Array.getInternalBorrowed" | "Array.ugetBorrowed" => Some(1),
                            "Array.get!InternalBorrowed" => Some(2),
                            _ => None,
                        };
                        let ps = (self.params)(*f);
                        for (k, a) in ys.iter().enumerate() {
                            let Arg::Var(y) = a else { continue };
                            if ps.as_ref().and_then(|ps| ps.get(k)).is_some_and(|p| p.borrow) {
                                self.use_(&st, *y, "a borrowed argument")?;
                            } else {
                                self.consume(&mut st, *y, &format!("an owned argument of {}", (self.name)(*f)))?;
                            }
                        }
                        match from.and_then(|k| match ys.get(k) { Some(Arg::Var(a)) => Some(*a), _ => None }) {
                            Some(a) => { st.from.insert(*x, a); }
                            None => self.own(&mut st, *x),
                        }
                    }
                    Expr::Pap(_, ys) => { self.consume_args(&mut st, ys, "a closure")?; self.own(&mut st, *x); }
                    Expr::Ap(c, ys) => {
                        self.consume(&mut st, *c, "an applied closure")?;
                        self.consume_args(&mut st, ys, "a closure's argument")?;
                        self.own(&mut st, *x);
                    }
                    Expr::Box(_, _) | Expr::Lit(_) => self.own(&mut st, *x),
                },
                Instr::Set(x, i, a) => {
                    self.use_(&st, *x, "set")?;
                    if let Arg::Var(y) = a { self.consume(&mut st, *y, "set")?; }
                    if let Some(h) = st.holes.get_mut(x) { h.retain(|f| f != i); }
                    st.field.remove(&(*x, *i));
                }
                Instr::SetTag(x, t) => { self.use_(&st, *x, "a write")?; st.known.insert(*x, *t); }
                Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _) => self.use_(&st, *x, "a write")?,
                Instr::Inc(x, n, _) => {
                    self.use_(&st, *x, "inc")?;
                    // An `inc` of a scalar does nothing.
                    let v = Self::val(&st, *x);
                    if self.counted.contains(x) && !st.free.contains(x) && !st.free.contains(&v) { *st.owned.entry(v).or_default() += n; }
                }
                Instr::Dec(x, n, _) => for _ in 0..*n.max(&1) { self.consume(&mut st, *x, "dec")?; },
                Instr::Del(x) => {
                    st.holes.remove(x);
                    st.exclusive.remove(x);
                    self.consume(&mut st, *x, "del")?;
                }
            }
        }
        match &*b.term {
            Term::Case(_, x, _, alts) => {
                self.use_(&st, *x, "case")?;
                let taken = st.known.get(x).map(|&k| alts.iter().position(|(c, _, _)| *c == Some(k))
                    .or_else(|| alts.iter().position(|(c, _, _)| c.is_none())));
                for (i, (c, scalar, a)) in alts.iter().enumerate() {
                    if taken.is_some_and(|t| t != Some(i)) { continue; }
                    let mut st = st.clone();
                    if let Some(c) = c { st.known.insert(*x, *c); }
                    if *scalar { let v = Self::val(&st, *x); st.owned.remove(&v); st.free.insert(*x); st.free.insert(v); }
                    // `false`: the tested cell is exclusive; the fields read so far own their references.
                    if let (Some(0), Some(&y)) = (c, self.shared.get(x)) {
                        st.exclusive.insert(y);
                        let read: Vec<(u32, u32)> = st.field.iter().filter(|((c, _), _)| *c == y).map(|((_, i), f)| (*i, *f)).collect();
                        for (i, f) in read {
                            // A field already taken (the cell was known exclusive) or a scalar holds nothing to take.
                            if st.free.contains(&f) || st.holes.get(&y).is_some_and(|h| h.contains(&i)) { continue; }
                            *st.owned.entry(f).or_default() += 1;
                            st.holes.entry(y).or_default().push(i);
                        }
                    }
                    self.path.push((*x, *c));
                    self.block(a, st)?;
                    self.path.pop();
                }
                Ok(())
            }
            Term::Ret(a) => {
                if let Arg::Var(x) = a { self.consume(&mut st, *x, "ret")?; }
                match st.owned.iter().filter(|(_, n)| **n > 0).map(|(v, _)| *v).min() {
                    Some(v) => Err(format!("{} still owns a reference at a return", self.describe(&st, v))),
                    None => Ok(()),
                }
            }
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                for (p, a) in jp.params.iter().zip(args) {
                    // An erased argument is the scalar `box 0`.
                    let Arg::Var(y) = a else { st.free.insert(p.x); continue };
                    if let Some(&k) = st.known.get(y) { st.known.insert(p.x, k); }
                    if let Some(&t) = self.shared.get(y) { self.shared.insert(p.x, t); }
                    // An object passed for a scalar is one: what it owns ends with it.
                    if !counted(&p.ty) {
                        if self.counted.contains(y) { let _ = self.take(&mut st, *y, ""); }
                        continue;
                    }
                    // A scalar passed for an object: the parameter holds no reference.
                    if !self.counted.contains(y) { st.free.insert(p.x); continue; }
                    if p.borrow {
                        self.use_(&st, *y, "a borrowed join point argument")?;
                        let v = Self::val(&st, *y);
                        st.value.insert(p.x, v);
                    } else {
                        // The cell moves into the join point with its fields.
                        if let Some(h) = st.holes.remove(y) { st.holes.insert(p.x, h); }
                        if st.exclusive.remove(y) { st.exclusive.insert(p.x); }
                        let moved: Vec<(u32, u32)> = st.field.iter().filter(|((c, _), _)| c == y).map(|((_, i), f)| (*i, *f)).collect();
                        for (i, f) in moved { st.field.remove(&(*y, i)); st.field.insert((p.x, i), f); }
                        // The parameter is the argument's value, which a reference of it now reaches.
                        self.use_(&st, *y, "a join point argument")?;
                        let v = Self::val(&st, *y);
                        st.value.insert(p.x, v);
                    }
                }
                let st = self.project(st, *j)?;
                if !self.seen.insert((*j, key(&st))) { return Ok(()); }
                self.depth += 1;
                if self.depth > 1024 { return Err("join points nest more than 1024 deep".into()); }
                self.path.push((u32::MAX, Some(*j)));
                self.block(&jp.body, st)?;
                self.path.pop();
                self.depth -= 1;
                Ok(())
            }
            Term::Unreachable => Ok(()),
        }
    }

    /// `st` cut down to what join point `j` reads (its variables, their values and fields, the owners those are
    /// borrowed from), values other than those variables renumbered in order: two paths that differ in no reference
    /// the join point can reach enter it in one state. A reference nothing it reads reaches leaks.
    fn project(&self, st: State, j: u32) -> Result<State, String> {
        let mut vars: Vec<u32> = self.reads[j as usize].iter().copied().collect();
        vars.sort();
        let mut kept: FxHashSet<u32> = vars.iter().copied().collect();
        let mut fields: Vec<((u32, u32), u32)> = st.field.iter().map(|(k, f)| (*k, *f)).collect();
        fields.sort();
        // Values in order of first reach; owners join the kept variables.
        let mut order: Vec<u32> = Vec::new();
        let mut reached: FxHashSet<u32> = FxHashSet::default();
        let mut k = 0;
        while k < vars.len() {
            let x = vars[k];
            k += 1;
            let mut new = vec![Self::val(&st, x)];
            new.extend(fields.iter().filter(|((c, _), _)| *c == x).map(|(_, f)| *f));
            for v in new {
                if !reached.insert(v) { continue; }
                order.push(v);
                if let Some(&p) = st.from.get(&v) && p != u32::MAX && kept.insert(p) { vars.push(p); }
            }
        }
        if let Some(v) = st.owned.iter().filter(|(v, n)| **n > 0 && !reached.contains(v)).map(|(v, _)| *v).min() {
            let ps: Vec<String> = self.code.jps[j as usize].params.iter().map(|p| format!("x_{}", p.x)).collect();
            return Err(format!("{} still owns a reference at a jump to the join point ({})", self.describe(&st, v), ps.join(" ")));
        }
        let mut rename: FxHashMap<u32, u32> = FxHashMap::default();
        let mut next = self.code.nvars;
        for &v in &order {
            if kept.contains(&v) { rename.insert(v, v); } else { rename.insert(v, next); next += 1; }
        }
        let r = |v: u32| rename[&v];
        let mut out = State { next, ..State::default() };
        for &x in &vars {
            let v = r(Self::val(&st, x));
            if v != x { out.value.insert(x, v); }
            if let Some(&c) = st.known.get(&x) { out.known.insert(x, c); }
            if st.free.contains(&x) { out.free.insert(x); }
            if st.exclusive.contains(&x) { out.exclusive.insert(x); }
            if let Some(h) = st.holes.get(&x) { let mut h = h.clone(); h.sort(); out.holes.insert(x, h); }
        }
        for ((c, i), f) in fields { if kept.contains(&c) { out.field.insert((c, i), r(f)); } }
        for &v in &order {
            if let Some(&n) = st.owned.get(&v) && n > 0 { out.owned.insert(r(v), n); }
            if let Some(&p) = st.from.get(&v) { out.from.insert(r(v), p); }
            if st.free.contains(&v) { out.free.insert(r(v)); }
        }
        Ok(out)
    }

    /// Value `v` by a field it is and the variables it is the value of.
    fn describe(&self, st: &State, v: u32) -> String {
        let mut vars: Vec<u32> = st.value.iter().filter(|(_, w)| **w == v).map(|(x, _)| *x).collect();
        vars.sort();
        let vars: Vec<String> = vars.iter().map(|x| format!("x_{x}")).collect();
        let what = match st.field.iter().find(|(_, f)| **f == v) {
            Some(((c, i), _)) => format!("field {i} of x_{c}"),
            None => format!("x_{v}"),
        };
        if vars.is_empty() { what } else { format!("{what} ({})", vars.join(" ")) }
    }
}

impl<H: crate::interp::Host> crate::interp::Rt<H> {
    /// Check function `f`'s ownership discipline when it runs from an IR declaration: a violation ends the process
    /// with a report.
    pub(crate) fn check_function(&mut self, f: u32) {
        struct Res<'a, H: crate::interp::Host>(&'a mut crate::interp::Rt<H>, Vec<u32>);
        impl<H: crate::interp::Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: crate::obj::Ref<'_, crate::views::Name>) -> u32 {
                let g = self.0.fun_id_of(name);
                self.1.push(g);
                g
            }
        }
        let fun = &self.fns[f as usize];
        let name = fun.name().to_string();
        if !matches!(fun.kind, crate::interp::Kind::Ir) || fun.host || exempt(&name) || !fun.head.as_ref().is_some_and(|h| !h.is_extern()) {
            return;
        }
        let head = self.fns[f as usize].head.take().unwrap();
        let mut res = Res(self, Vec::new());
        let code = decode_code(&head, &mut res);
        let decoded = std::mem::take(&mut res.1);
        // Back in its slot before the host resolves callees, which may run Lean code that calls `f`.
        self.fns[f as usize].head = Some(head);
        // The callees' declarations, as calling them adds them: their parameters' borrow flags.
        for g in decoded {
            if self.fns[g as usize].head.is_none() {
                let _ = H::resolve(self, g);
            }
        }
        let own = self.fns[f as usize].head.as_ref().unwrap().params.clone();
        let params = |g: u32| self.fns[g as usize].head.as_ref().map(|h| h.params.clone());
        let callee = |g: u32| self.fns[g as usize].name().to_string();
        let r = check(&code, &own, &params, &callee);
        if let Err(e) = r {
            eprintln!("ownership: {name}: {e}");
            std::process::abort();
        }
    }
}
