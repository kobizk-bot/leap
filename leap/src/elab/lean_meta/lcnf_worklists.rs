//! Native Rust implementations of the LCNF dataflow worklists:
//! - `Lean.Compiler.LCNF.Decl.elimDeadBranches` (replaces `UnreachableBranches.inferMain` + `elimDead`)
//! - `_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer`
//!
//! Reads `LcnfDecl` / `LcnfCode` directly via zero-copy `Ref` field accessors without running a
//! recursive `Shape` verification walk over `LetDecl.type_` `Expr` trees.
#![forbid(unsafe_code)]

use super::env;
use super::lend::Lend as _;
use super::syntax;
use super::terms::fvar_hash_index;
use super::{MetaHost, Rt};
use crate::core::Core;
use crate::env::Kind as ConstKind;
use hashbrown::HashTable;
use lean_rt::interp::{Own, R, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Value;
use lean_rt::view::Nat;
use lean_rt::views::{FVarId, Name, NameView, Options};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::collections::BTreeSet;
use std::ops::Range;

type H<C> = MetaHost<C>;

#[inline]
fn is_name_1(n: Ref<'_, Name>, a: &str) -> bool {
    match n.view() {
        NameView::Str(s) => {
            s.str().bytes() == a.as_bytes() && matches!(s.pre().view(), NameView::Anonymous)
        }
        _ => false,
    }
}

#[inline]
fn is_name_2(n: Ref<'_, Name>, a: &str, b: &str) -> bool {
    match n.view() {
        NameView::Str(s) => s.str().bytes() == b.as_bytes() && is_name_1(s.pre(), a),
        _ => false,
    }
}

#[inline]
fn lean_name_to_native<C: Core>(rt: &mut Rt<H<C>>, n: Ref<'_, Name>) -> crate::name::Name {
    syntax::native_name_ref(&mut rt.host, n)
}

fn lean_name_to_string(n: Ref<'_, Name>) -> String {
    fn go(n: Ref<'_, Name>, out: &mut String) {
        match n.view() {
            NameView::Anonymous => out.push_str("[anonymous]"),
            NameView::Str(s) => {
                if !matches!(s.pre().view(), NameView::Anonymous) {
                    go(s.pre(), out);
                    out.push('.');
                }
                if let Ok(t) = std::str::from_utf8(s.str().bytes()) {
                    out.push_str(t);
                }
            }
            NameView::Num(u) => {
                if !matches!(u.pre().view(), NameView::Anonymous) {
                    go(u.pre(), out);
                    out.push('.');
                }
                if let Some(k) = u.i().to_machine::<u64>() {
                    use std::fmt::Write;
                    let _ = write!(out, "{k}");
                }
            }
        }
    }
    let mut s = String::new();
    go(n, &mut s);
    s
}

#[inline]
fn scramble_hash(hash: u64) -> usize {
    let fold = hash ^ (hash >> 32);
    (fold ^ (fold >> 16)) as usize
}

#[inline]
fn as_name(r: Ref<'_>) -> R<Ref<'_, Name>> {
    r.downcast::<Name>().map_err(Trap)
}

#[inline]
fn raw_nat_u64(r: Ref<'_>) -> Option<u64> {
    if r.is_scalar() {
        Some(r.unbox() as u64)
    } else {
        r.downcast::<Nat>().ok().and_then(|n| n.to_machine::<u64>())
    }
}

#[inline]
fn raw_sig_safe(sig: Ref<'_>) -> bool {
    sig.scalar_field(4, 0)
}

#[inline]
fn raw_param_borrow(p: Ref<'_>) -> bool {
    p.scalar_field(3, 0)
}

/// Read `core_ctx.to_cold().options().has_trace()` without walking `CoreContext.ref: Syntax` or `FileMap`.
#[inline]
fn raw_core_ctx_has_trace(core_ctx: Ref<'_>) -> Option<bool> {
    if core_ctx.is_scalar() || core_ctx.tag() != 0 {
        return None;
    }
    let cold = core_ctx.field(0);
    if cold.is_scalar() || cold.tag() != 0 {
        return None;
    }
    let opts = cold.field(2).downcast::<Options>().ok()?;
    Some(opts.has_trace())
}

#[inline]
fn raw_c_ctx_phase(c_ctx: Ref<'_>) -> Option<u8> {
    if c_ctx.is_scalar() || c_ctx.tag() != 0 {
        return None;
    }
    Some(c_ctx.scalar_field(1, 0))
}

#[inline]
fn raw_alt_code(alt: Ref<'_>) -> Ref<'_> {
    match alt.tag() {
        0 => alt.field(2), // Alt(ctor, params, code)
        1 => alt.field(1), // CtorAlt(info, code)
        _ => alt.field(0), // Default(code)
    }
}

/// O(1) lookup in a `Std.HashMap FVarId V` without running a full `Shape` walk on the map.
fn raw_fvar_hashmap_find<'a>(map: Ref<'a>, fv: Ref<'_, FVarId>) -> Option<Ref<'a>> {
    if map.is_scalar() {
        return None;
    }
    let buckets = map.field(1);
    let cap = buckets.array_size();
    if cap == 0 {
        return None;
    }
    let idx = fvar_hash_index(fv) & (cap - 1);
    let mut list = buckets.array_get(idx);
    while !list.is_scalar() {
        let k = list.field(0);
        if k.same(fv.erase()) {
            return Some(list.field(1));
        }
        if let Ok(kn) = k.downcast::<Name>() {
            if lean_rt::name::eq(kn, fv) {
                return Some(list.field(1));
            }
        }
        list = list.field(2);
    }
    None
}

#[inline]
fn raw_st_ref_field0_owned(cell: Ref<'_>) -> Obj {
    cell.read_ref_cell(false).borrow().field(0).to_owned()
}

fn raw_st_ref_set_field0<C: Core>(rt: &mut Rt<H<C>>, cell: Ref<'_>, new_field0: Obj) -> R<()> {
    let mut st = lean_rt::prims::sys::swap_ref(rt, cell, Obj::scalar(0))?;
    if st.borrow().is_shared() {
        st = st.borrow().copy_ctor();
    }
    st.set(0, new_field0);
    lean_rt::prims::sys::ref_set(rt, cell, st)
}

// ===========================================================================
// Part 1: Native `Lean.Compiler.LCNF.Decl.elimDeadBranches`
// ===========================================================================

const MAX_VALUE_DEPTH: usize = 8;

#[derive(Clone, Debug)]
enum RsVal {
    Bot,
    Top,
    Ctor(u32, Vec<RsVal>),
    Choice(Vec<RsVal>),
}

struct CtorTable {
    table: HashTable<(u64, u32)>,
    names: Vec<Obj<Name>>,
    induct_info: Vec<Option<(crate::name::Name, u32, bool)>>,
    nat_zero: u32,
    nat_succ: u32,
}

impl CtorTable {
    fn new<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let mut t = Self {
            table: HashTable::new(),
            names: Vec::new(),
            induct_info: Vec::new(),
            nat_zero: 0,
            nat_succ: 0,
        };
        let nat = Obj::<Name>::of_str("Nat");
        let nz = lean_rt::name::mk_str(nat.clone(), "zero");
        let ns = lean_rt::name::mk_str(nat, "succ");
        t.nat_zero = t.intern(rt, nz.borrow());
        t.nat_succ = t.intern(rt, ns.borrow());
        t
    }

    fn intern<C: Core>(&mut self, rt: &mut Rt<H<C>>, name: Ref<'_, Name>) -> u32 {
        let h = lean_rt::name::hash(name);
        if let Some(&(_, id)) = self.table.find(h, |&(eh, id)| {
            eh == h
                && (self.names[id as usize].borrow().same(name)
                    || lean_rt::name::eq(self.names[id as usize].borrow(), name))
        }) {
            return id;
        }
        let id = self.names.len() as u32;
        self.names.push(name.to_owned());
        let native = lean_name_to_native(rt, name);
        let info = match rt.elab().m.find(native).map(|c| c.kind.clone()) {
            Some(ConstKind::Ctor { induct, .. }) => match rt.elab().m.find(induct).map(|c| c.kind.clone()) {
                Some(ConstKind::Induct { ctors, is_rec, .. }) => Some((induct, ctors.len() as u32, is_rec)),
                _ => None,
            },
            _ => None,
        };
        self.induct_info.push(info);
        self.table.insert_unique(h, (h, id), |&(eh, _)| eh);
        id
    }

    #[inline]
    fn induct_of(&self, ctor_id: u32) -> Option<(crate::name::Name, u32, bool)> {
        self.induct_info[ctor_id as usize]
    }
}

impl RsVal {
    fn beq(&self, other: &RsVal) -> bool {
        match (self, other) {
            (RsVal::Bot, RsVal::Bot) | (RsVal::Top, RsVal::Top) => true,
            (RsVal::Ctor(i1, vs1), RsVal::Ctor(i2, vs2)) => {
                i1 == i2 && vs1.len() == vs2.len() && vs1.iter().zip(vs2.iter()).all(|(a, b)| a.beq(b))
            }
            (RsVal::Choice(vs1), RsVal::Choice(vs2)) => {
                vs1.iter().all(|a| vs2.iter().any(|b| a.beq(b)))
                    && vs2.iter().all(|a| vs1.iter().any(|b| a.beq(b)))
            }
            _ => false,
        }
    }

    #[inline]
    fn eligible(&self) -> bool {
        match self {
            RsVal::Ctor(_, args) => args.iter().all(|a| matches!(a, RsVal::Top)),
            _ => false,
        }
    }

    fn add_choice(ctors: &CtorTable, mut vs: Vec<RsVal>, v: RsVal) -> Vec<RsVal> {
        let RsVal::Ctor(i2, vs2) = v else {
            vs.push(v);
            return vs;
        };
        for existing in &mut vs {
            if let RsVal::Ctor(i1, vs1) = existing {
                if *i1 == i2 {
                    let n = vs1.len().min(vs2.len());
                    let mut merged: Vec<RsVal> = Vec::with_capacity(n);
                    for (a, b) in vs1.drain(..).zip(vs2.into_iter()) {
                        merged.push(RsVal::merge(ctors, a, b));
                    }
                    *vs1 = merged;
                    return vs;
                }
            }
        }
        vs.push(RsVal::Ctor(i2, vs2));
        vs
    }

    fn merge(ctors: &CtorTable, v1: RsVal, v2: RsVal) -> RsVal {
        let new_val = match (v1, v2) {
            (RsVal::Bot, v) | (v, RsVal::Bot) => v,
            (RsVal::Top, _) | (_, RsVal::Top) => RsVal::Top,
            (RsVal::Ctor(i1, vs1), RsVal::Ctor(i2, vs2)) => {
                if i1 == i2 {
                    let n = vs1.len().min(vs2.len());
                    let mut merged: Vec<RsVal> = Vec::with_capacity(n);
                    for (a, b) in vs1.into_iter().zip(vs2.into_iter()) {
                        merged.push(RsVal::merge(ctors, a, b));
                    }
                    RsVal::Ctor(i1, merged)
                } else {
                    RsVal::Choice(vec![RsVal::Ctor(i1, vs1), RsVal::Ctor(i2, vs2)])
                }
            }
            (RsVal::Choice(vs1), RsVal::Choice(vs2)) => {
                let mut acc = vs2;
                for v in vs1 {
                    acc = RsVal::add_choice(ctors, acc, v);
                }
                RsVal::Choice(acc)
            }
            (RsVal::Choice(vs), v) | (v, RsVal::Choice(vs)) => {
                RsVal::Choice(RsVal::add_choice(ctors, vs, v))
            }
        };
        match new_val {
            RsVal::Top | RsVal::Bot => new_val,
            RsVal::Choice(vs) => {
                if vs.iter().all(RsVal::eligible) {
                    if let Some(RsVal::Ctor(c0, _)) = vs.first() {
                        if ctors.induct_of(*c0).is_some_and(|(_, num_ctors, _)| num_ctors as usize == vs.len()) {
                            return RsVal::Top;
                        }
                    }
                }
                RsVal::Choice(vs)
            }
            RsVal::Ctor(c, ref args) => {
                if args.iter().all(|a| matches!(a, RsVal::Top))
                    && ctors.induct_of(c).is_some_and(|(_, num_ctors, _)| num_ctors == 1)
                {
                    RsVal::Top
                } else {
                    new_val
                }
            }
        }
    }

    fn truncate(ctors: &CtorTable, v: RsVal) -> RsVal {
        fn go(
            ctors: &CtorTable,
            v: RsVal,
            forbidden: &mut SmallVec<[crate::name::Name; 8]>,
            rem: usize,
        ) -> RsVal {
            if rem == 0 {
                return RsVal::Top;
            }
            match v {
                RsVal::Ctor(c, vs) => {
                    if let Some((ind_name, _, is_rec)) = ctors.induct_of(c) {
                        if forbidden.contains(&ind_name) {
                            return RsVal::Top;
                        }
                        if is_rec {
                            forbidden.push(ind_name);
                        }
                        let mut out: Vec<RsVal> = Vec::with_capacity(vs.len());
                        for child in vs {
                            out.push(go(ctors, child, forbidden, rem - 1));
                        }
                        if is_rec {
                            forbidden.pop();
                        }
                        RsVal::Ctor(c, out)
                    } else {
                        let mut out: Vec<RsVal> = Vec::with_capacity(vs.len());
                        for child in vs {
                            out.push(go(ctors, child, forbidden, rem - 1));
                        }
                        RsVal::Ctor(c, out)
                    }
                }
                RsVal::Choice(vs) => {
                    let mut out = Vec::with_capacity(vs.len());
                    for child in vs {
                        let t = go(ctors, child, forbidden, rem - 1);
                        if matches!(t, RsVal::Top) {
                            return RsVal::Top;
                        }
                        out.push(t);
                    }
                    RsVal::Choice(out)
                }
                other => other,
            }
        }
        let mut forbidden = SmallVec::new();
        go(ctors, v, &mut forbidden, MAX_VALUE_DEPTH)
    }

    #[inline]
    fn widen(ctors: &CtorTable, a: RsVal, b: RsVal) -> RsVal {
        match (&a, &b) {
            (RsVal::Top, _) | (_, RsVal::Top) => RsVal::Top,
            (RsVal::Bot, RsVal::Bot) => RsVal::Bot,
            _ => RsVal::truncate(ctors, RsVal::merge(ctors, a, b)),
        }
    }

    fn proj(&self, ctors: &CtorTable, idx: usize) -> RsVal {
        match self {
            RsVal::Ctor(_, vs) => vs.get(idx).cloned().unwrap_or(RsVal::Bot),
            RsVal::Choice(vs) => {
                let mut acc = RsVal::Bot;
                for v in vs {
                    let p = v.proj(ctors, idx);
                    acc = RsVal::widen(ctors, acc, p);
                }
                acc
            }
            other => other.clone(),
        }
    }

    fn get_ctor_args(&self, ctor_id: u32) -> Option<&[RsVal]> {
        match self {
            RsVal::Ctor(c, args) if *c == ctor_id => Some(args.as_slice()),
            RsVal::Choice(vs) => {
                for v in vs {
                    if let RsVal::Ctor(c, args) = v {
                        if *c == ctor_id {
                            return Some(args.as_slice());
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn contains_ctor(&self, ctor_id: u32) -> bool {
        match self {
            RsVal::Top | RsVal::Bot => true,
            RsVal::Ctor(c, _) => *c == ctor_id,
            RsVal::Choice(vs) => vs.iter().any(|v| v.contains_ctor(ctor_id)),
        }
    }

    fn is_literal(&self) -> bool {
        match self {
            RsVal::Ctor(_, vs) => vs.iter().all(RsVal::is_literal),
            _ => false,
        }
    }

    fn of_nat(ctors: &CtorTable, n: u64) -> RsVal {
        if n > MAX_VALUE_DEPTH as u64 {
            return RsVal::Top;
        }
        let mut cur = RsVal::Ctor(ctors.nat_zero, Vec::new());
        for _ in 0..n {
            cur = RsVal::Ctor(ctors.nat_succ, vec![cur]);
        }
        cur
    }

    fn of_raw_lcnf_lit(ctors: &CtorTable, lit: Ref<'_>) -> RsVal {
        if !lit.is_scalar() && lit.tag() == 0 {
            // LcnfLitValue::Nat(val)
            match raw_nat_u64(lit.field(0)) {
                Some(k) => RsVal::of_nat(ctors, k),
                None => RsVal::Top,
            }
        } else {
            RsVal::Top
        }
    }

    fn from_lean<C: Core>(rt: &mut Rt<H<C>>, ctors: &mut CtorTable, o: Ref<'_>) -> R<RsVal> {
        if o.is_scalar() {
            return match o.unbox() {
                0 => Ok(RsVal::Bot),
                1 => Ok(RsVal::Top),
                _ => Ok(RsVal::Top),
            };
        }
        match o.tag() {
            0 => Ok(RsVal::Bot),
            1 => Ok(RsVal::Top),
            2 => {
                let nm = as_name(o.field(0))?;
                let cid = ctors.intern(rt, nm);
                let arr = o.field(1);
                let n = arr.array_size();
                let mut vs = Vec::with_capacity(n);
                for i in 0..n {
                    vs.push(RsVal::from_lean(rt, ctors, arr.array_get(i))?);
                }
                Ok(RsVal::Ctor(cid, vs))
            }
            3 => {
                let mut list = o.field(0);
                let mut vs = Vec::new();
                while !list.is_scalar() {
                    vs.push(RsVal::from_lean(rt, ctors, list.field(0))?);
                    list = list.field(1);
                }
                Ok(RsVal::Choice(vs))
            }
            _ => Ok(RsVal::Top),
        }
    }

    fn to_lean(&self, ctors: &CtorTable) -> Obj {
        match self {
            RsVal::Bot => Obj::scalar(0),
            RsVal::Top => Obj::scalar(1),
            RsVal::Ctor(cid, vs) => {
                let nm = ctors.names[*cid as usize].clone().erase();
                let arr = Obj::array_of(vs.iter().map(|v| v.to_lean(ctors))).erase();
                Obj::ctor(2, [nm, arr], 0)
            }
            RsVal::Choice(vs) => {
                let mut list = Obj::scalar(0);
                for v in vs.iter().rev() {
                    list = Obj::ctor(1, [v.to_lean(ctors), list], 0);
                }
                Obj::ctor(3, [list], 0)
            }
        }
    }
}

fn raw_code_size(mut c: Ref<'_>, mut acc: usize) -> usize {
    loop {
        match c.tag() {
            0 => {
                // Let(decl, k)
                acc += 1;
                c = c.field(1);
            }
            1 | 2 => {
                // Fun / Jp(fdecl, k)
                acc = raw_code_size(c.field(0).field(4), acc);
                c = c.field(1);
            }
            3 => return acc + 1, // Jmp
            4 => {
                // Cases(cs)
                acc += 1;
                let alts = c.field(0).field(3);
                for i in 0..alts.array_size() {
                    acc = raw_code_size(raw_alt_code(alts.array_get(i)), acc + 1);
                }
                return acc;
            }
            5 | 6 => return acc, // Return / Unreach
            7 | 8 | 12 => { acc += 1; c = c.field(3); } // Oset / Uset / Dec
            9 => { acc += 1; c = c.field(5); } // Sset
            10 | 11 => { acc += 1; c = c.field(2); } // SetTag / Inc
            13 => { acc += 1; c = c.field(1); } // Del
            _ => return acc,
        }
    }
}

fn raw_decl_size(d: Ref<'_>) -> usize {
    let val = d.field(1);
    if !val.is_scalar() && val.tag() == 0 {
        raw_code_size(val.field(0), 0)
    } else {
        0
    }
}

enum LetV {
    Value(RsVal),
    Proj(usize, u32),
    Const(SmallVec<[u32; 2]>, RsVal),
    FunVal(SmallVec<[u32; 2]>, usize),
    Ctor(u32, SmallVec<[u32; 2]>, SmallVec<[u32; 4]>),
    Fvar(SmallVec<[u32; 4]>, SmallVec<[u32; 2]>, u32),
}

struct LetI {
    x: u32,
    v: LetV,
}

enum Branch {
    Alt { ctor: u32, params: SmallVec<[u32; 4]>, body: u32 },
    Default { body: u32 },
}

enum Node {
    Lets { range: Range<usize>, k: u32 },
    Fdecl { fn_idx: Option<usize>, value: u32, k: u32 },
    Jmp { fn_idx: usize, args: SmallVec<[u32; 4]>, fun_args: SmallVec<[u32; 2]> },
    Cases { discr: u32, alts: SmallVec<[Branch; 4]> },
    Ret(u32),
    Unreach,
}

struct ProgFn {
    params: SmallVec<[u32; 4]>,
    body: u32,
}

struct Prog {
    params: SmallVec<[u32; 8]>,
    body: Option<u32>,
    nodes: Vec<Node>,
    lets: Vec<LetI>,
    funs: Vec<ProgFn>,
    var_fun: Vec<u32>,
    vars: Vec<Option<Obj<FVarId>>>,
    var_table: HashTable<(u64, u32)>,
}

impl Prog {
    #[inline]
    fn lookup_var(&self, fv: Ref<'_, FVarId>) -> Option<u32> {
        let h = lean_rt::name::hash(fv);
        self.var_table
            .find(h, |&(eh, id)| {
                eh == h
                    && self.vars[id as usize]
                        .as_ref()
                        .is_some_and(|k| k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv))
            })
            .map(|&(_, id)| id)
    }
}

struct DeclCompileEnv<'a> {
    phase: u8,
    env_obj: Ref<'a>,
    fun_decls: Ref<'a>,
    block_names: &'a [Obj<Name>],
    block_indices: &'a HashTable<(u64, usize)>,
    get_summary_fn: u32,
    summary_cache: FxHashMap<u64, SmallVec<[(Obj<Name>, Option<RsVal>); 1]>>,
    decl_arity_cache: FxHashMap<u64, SmallVec<[(Obj<Name>, Option<usize>); 1]>>,
    ctors: &'a mut CtorTable,
}

impl<'a> DeclCompileEnv<'a> {
    fn block_index(&self, name: Ref<'_, Name>) -> Option<usize> {
        let h = lean_rt::name::hash(name);
        self.block_indices
            .find(h, |&(eh, idx)| {
                eh == h && (self.block_names[idx].borrow().same(name) || lean_rt::name::eq(self.block_names[idx].borrow(), name))
            })
            .map(|&(_, idx)| idx)
    }

    fn get_decl_arity<C: Core>(&mut self, rt: &mut Rt<H<C>>, name: Ref<'_, Name>) -> R<Option<usize>> {
        let h = lean_rt::name::hash(name);
        if let Some(bucket) = self.decl_arity_cache.get(&h) {
            for (k, v) in bucket {
                if k.borrow().same(name) || lean_rt::name::eq(k.borrow(), name) {
                    return Ok(*v);
                }
            }
        }
        let arity = env::compiler::lookup_decl_arity_in_env(rt, self.env_obj, name, self.phase)?;
        self.decl_arity_cache.entry(h).or_default().push((name.to_owned(), arity));
        Ok(arity)
    }

    fn get_summary<C: Core>(&mut self, rt: &mut Rt<H<C>>, name: Ref<'_, Name>) -> R<Option<RsVal>> {
        let h = lean_rt::name::hash(name);
        if let Some(bucket) = self.summary_cache.get(&h) {
            for (k, v) in bucket {
                if k.borrow().same(name) || lean_rt::name::eq(k.borrow(), name) {
                    return Ok(v.clone());
                }
            }
        }
        let out = rt.call_values(
            self.get_summary_fn,
            vec![Value::Obj(self.env_obj.to_owned()), Value::Obj(name.to_owned().erase())],
        )?;
        let val = if out.borrow().is_scalar() {
            None
        } else {
            Some(RsVal::from_lean(rt, self.ctors, out.borrow().field(0))?)
        };
        self.summary_cache.entry(h).or_default().push((name.to_owned(), val.clone()));
        Ok(val)
    }
}

struct ProgBuilder {
    var_table: HashTable<(u64, u32)>,
    vars: Vec<Option<Obj<FVarId>>>,
    var_fun: Vec<u32>,
    is_fun: Vec<bool>,
    funs: Vec<ProgFn>,
    fun_of: HashTable<(u64, Obj<FVarId>, u32)>,
    nodes: Vec<Node>,
    lets: Vec<LetI>,
}

enum CompileErr {
    Trap(Trap),
    Bail,
}

impl From<Trap> for CompileErr {
    fn from(t: Trap) -> Self { Self::Trap(t) }
}

impl ProgBuilder {
    fn new() -> Self {
        Self {
            var_table: HashTable::new(),
            vars: vec![None],
            var_fun: vec![0],
            is_fun: vec![false],
            funs: Vec::new(),
            fun_of: HashTable::new(),
            nodes: Vec::new(),
            lets: Vec::new(),
        }
    }

    fn var<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env: &mut DeclCompileEnv<'_>,
        fv: Ref<'_, FVarId>,
    ) -> Result<u32, CompileErr> {
        let h = lean_rt::name::hash(fv);
        if let Some(&(_, id)) = self.var_table.find(h, |&(eh, id)| {
            eh == h
                && self.vars[id as usize]
                    .as_ref()
                    .is_some_and(|k| k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv))
        }) {
            return Ok(id);
        }
        let id = self.vars.len() as u32;
        self.vars.push(Some(fv.to_owned()));
        self.var_fun.push(0);
        self.is_fun.push(false);
        self.var_table.insert_unique(h, (h, id), |&(eh, _)| eh);
        if raw_fvar_hashmap_find(env.fun_decls, fv).is_some() {
            self.is_fun[id as usize] = true;
            let Some(fn_idx) = self.fun_of(rt, env, fv)? else {
                return Err(CompileErr::Bail);
            };
            self.var_fun[id as usize] = (fn_idx + 1) as u32;
        }
        Ok(id)
    }

    fn fun_of<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env: &mut DeclCompileEnv<'_>,
        fv: Ref<'_, FVarId>,
    ) -> Result<Option<usize>, CompileErr> {
        let h = lean_rt::name::hash(fv);
        if let Some(&(_, _, slot)) = self
            .fun_of
            .find(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
        {
            if slot == 0 {
                return Err(CompileErr::Bail);
            }
            return Ok(Some((slot - 1) as usize));
        }
        let Some(decl_raw) = raw_fvar_hashmap_find(env.fun_decls, fv) else {
            return Ok(None);
        };
        let decl_owned = decl_raw.to_owned();
        self.fun_of.insert_unique(h, (h, fv.to_owned(), 0), |&(eh, _, _)| eh);
        let ps = decl_owned.borrow().field(2);
        let mut params = SmallVec::with_capacity(ps.array_size());
        for i in 0..ps.array_size() {
            let pfv = as_name(ps.array_get(i).field(0))?;
            params.push(self.var(rt, env, pfv)?);
        }
        let body = self.code(rt, env, decl_owned.borrow().field(4))?;
        let fn_idx = self.funs.len();
        self.funs.push(ProgFn { params, body });
        if let Some(entry) = self
            .fun_of
            .find_mut(h, |&(eh, ref k, _)| eh == h && (k.borrow().same(fv) || lean_rt::name::eq(k.borrow(), fv)))
        {
            entry.2 = (fn_idx + 1) as u32;
        }
        Ok(Some(fn_idx))
    }

    fn args<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env: &mut DeclCompileEnv<'_>,
        as_: Ref<'_>,
    ) -> Result<SmallVec<[u32; 4]>, CompileErr> {
        let n = as_.array_size();
        let mut ids = SmallVec::with_capacity(n);
        for i in 0..n {
            let arg = as_.array_get(i);
            if !arg.is_scalar() && arg.tag() == 1 {
                let fv = as_name(arg.field(0))?;
                ids.push(self.var(rt, env, fv)?);
            } else {
                ids.push(0);
            }
        }
        Ok(ids)
    }

    #[inline]
    fn filter_fun_args(&self, ids: &[u32]) -> SmallVec<[u32; 2]> {
        let mut out = SmallVec::new();
        for &id in ids {
            if self.is_fun[id as usize] {
                out.push(id);
            }
        }
        out
    }

    fn let_value<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env: &mut DeclCompileEnv<'_>,
        val: Ref<'_>,
    ) -> Result<LetV, CompileErr> {
        if val.is_scalar() {
            // tag 1 = Erased
            return Ok(LetV::Value(RsVal::Top));
        }
        match val.tag() {
            0 => Ok(LetV::Value(RsVal::of_raw_lcnf_lit(env.ctors, val.field(0)))),
            1 => Ok(LetV::Value(RsVal::Top)),
            2 => {
                let Some(idx) = raw_nat_u64(val.field(1)) else {
                    return Err(CompileErr::Bail);
                };
                let s = self.var(rt, env, as_name(val.field(2))?)?;
                Ok(LetV::Proj(idx as usize, s))
            }
            4 => {
                let ids = self.args(rt, env, val.field(1))?;
                let fs = self.filter_fun_args(&ids);
                let fv = self.var(rt, env, as_name(val.field(0))?)?;
                Ok(LetV::Fvar(ids, fs, fv))
            }
            3 => {
                let decl_name = as_name(val.field(0))?;
                let as_ = val.field(2);
                let ids = self.args(rt, env, as_)?;
                let fs = self.filter_fun_args(&ids);
                if let Some(arity) = env.get_decl_arity(rt, decl_name)? {
                    if arity == as_.array_size() {
                        if let Some(v) = env.get_summary(rt, decl_name)? {
                            Ok(LetV::Const(fs, v))
                        } else if let Some(idx) = env.block_index(decl_name) {
                            Ok(LetV::FunVal(fs, idx))
                        } else {
                            Ok(LetV::Const(fs, RsVal::Top))
                        }
                    } else {
                        Ok(LetV::Const(fs, RsVal::Top))
                    }
                } else {
                    let native = lean_name_to_native(rt, decl_name);
                    let ctor_info = match rt.elab().m.find(native).map(|c| c.kind.clone()) {
                        Some(ConstKind::Ctor { nparams, nfields, .. }) => Some((nparams as usize, nfields as usize)),
                        _ => None,
                    };
                    if let Some((num_params, num_fields)) = ctor_info {
                        if as_.array_size() >= num_params && num_fields == as_.array_size() - num_params {
                            let cid = env.ctors.intern(rt, decl_name);
                            let fields: SmallVec<[u32; 4]> = ids[num_params..].iter().copied().collect();
                            return Ok(LetV::Ctor(cid, fs, fields));
                        }
                    }
                    Ok(LetV::Const(fs, RsVal::Top))
                }
            }
            _ => Err(CompileErr::Bail),
        }
    }

    fn code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env: &mut DeclCompileEnv<'_>,
        mut c: Ref<'_>,
    ) -> Result<u32, CompileErr> {
        let mut local_lets: Vec<LetI> = Vec::new();
        while !c.is_scalar() && c.tag() == 0 {
            let ld = c.field(0);
            let v = self.let_value(rt, env, ld.field(3))?;
            let x = self.var(rt, env, as_name(ld.field(0))?)?;
            local_lets.push(LetI { x, v });
            c = c.field(1);
        }
        let k_node = match c.tag() {
            1 | 2 => {
                // Fun / Jp(fdecl, k)
                let d = c.field(0);
                let dfv = as_name(d.field(0))?;
                let i = self.var(rt, env, dfv)?;
                let fn_slot = self.var_fun[i as usize];
                let dval = d.field(4);
                let (fdecl_idx, val_node) = if let Some(fd_raw) = raw_fvar_hashmap_find(env.fun_decls, dfv) {
                    if fn_slot != 0 && !fd_raw.is_scalar() && fd_raw.field(4).same(dval) {
                        let idx = (fn_slot - 1) as usize;
                        (Some(idx), self.funs[idx].body)
                    } else {
                        (None, self.code(rt, env, dval)?)
                    }
                } else {
                    (None, self.code(rt, env, dval)?)
                };
                let next = self.code(rt, env, c.field(1))?;
                let id = self.nodes.len() as u32;
                self.nodes.push(Node::Fdecl { fn_idx: fdecl_idx, value: val_node, k: next });
                id
            }
            3 => {
                // Jmp(fv, args)
                let Some(fn_idx) = self.fun_of(rt, env, as_name(c.field(0))?)? else {
                    return Err(CompileErr::Bail);
                };
                let ids = self.args(rt, env, c.field(1))?;
                let fs = self.filter_fun_args(&ids);
                let id = self.nodes.len() as u32;
                self.nodes.push(Node::Jmp { fn_idx, args: ids, fun_args: fs });
                id
            }
            4 => {
                // Cases(cs)
                let cs = c.field(0);
                let discr = self.var(rt, env, as_name(cs.field(2))?)?;
                let alts_ref = cs.field(3);
                let mut alts = SmallVec::with_capacity(alts_ref.array_size());
                for i in 0..alts_ref.array_size() {
                    let alt = alts_ref.array_get(i);
                    match alt.tag() {
                        0 => {
                            let ctor = env.ctors.intern(rt, as_name(alt.field(0))?);
                            let ps = alt.field(1);
                            let mut p_ids = SmallVec::with_capacity(ps.array_size());
                            for j in 0..ps.array_size() {
                                p_ids.push(self.var(rt, env, as_name(ps.array_get(j).field(0))?)?);
                            }
                            let body = self.code(rt, env, alt.field(2))?;
                            alts.push(Branch::Alt { ctor, params: p_ids, body });
                        }
                        2 => {
                            let body = self.code(rt, env, alt.field(0))?;
                            alts.push(Branch::Default { body });
                        }
                        _ => return Err(CompileErr::Bail),
                    }
                }
                let id = self.nodes.len() as u32;
                self.nodes.push(Node::Cases { discr, alts });
                id
            }
            5 => {
                // Return(fv)
                let x = self.var(rt, env, as_name(c.field(0))?)?;
                let id = self.nodes.len() as u32;
                self.nodes.push(Node::Ret(x));
                id
            }
            6 => {
                // Unreach
                let id = self.nodes.len() as u32;
                self.nodes.push(Node::Unreach);
                id
            }
            _ => return Err(CompileErr::Bail),
        };
        if local_lets.is_empty() {
            Ok(k_node)
        } else {
            let start = self.lets.len();
            self.lets.extend(local_lets);
            let end = self.lets.len();
            let id = self.nodes.len() as u32;
            self.nodes.push(Node::Lets { range: start..end, k: k_node });
            Ok(id)
        }
    }

    fn compile<C: Core>(
        rt: &mut Rt<H<C>>,
        env: &mut DeclCompileEnv<'_>,
        decl: Ref<'_>,
    ) -> Result<Prog, CompileErr> {
        let mut b = Self::new();
        let ps = decl.field(0).field(3);
        let mut params = SmallVec::with_capacity(ps.array_size());
        for i in 0..ps.array_size() {
            params.push(b.var(rt, env, as_name(ps.array_get(i).field(0))?)?);
        }
        let val = decl.field(1);
        let body = if !val.is_scalar() && val.tag() == 0 {
            Some(b.code(rt, env, val.field(0))?)
        } else {
            None
        };
        Ok(Prog {
            params,
            body,
            nodes: b.nodes,
            lets: b.lets,
            funs: b.funs,
            var_fun: b.var_fun,
            vars: b.vars,
            var_table: b.var_table,
        })
    }
}

fn collect_used_block_decls(
    mut c: Ref<'_>,
    env: &DeclCompileEnv<'_>,
    caller: usize,
    callers: &mut [Vec<usize>],
    seen: &mut FxHashSet<usize>,
) -> R<()> {
    loop {
        match c.tag() {
            0 => {
                let lv = c.field(0).field(3);
                if !lv.is_scalar() && lv.tag() == 3 {
                    if let Some(callee) = env.block_index(as_name(lv.field(0))?) {
                        if seen.insert(callee) {
                            callers[callee].push(caller);
                        }
                    }
                }
                c = c.field(1);
            }
            1 | 2 => {
                collect_used_block_decls(c.field(0).field(4), env, caller, callers, seen)?;
                c = c.field(1);
            }
            4 => {
                let alts = c.field(0).field(3);
                for i in 0..alts.array_size() {
                    collect_used_block_decls(raw_alt_code(alts.array_get(i)), env, caller, callers, seen)?;
                }
                return Ok(());
            }
            _ => return Ok(()),
        }
    }
}

struct BranchInterp<'a> {
    ctors: &'a CtorTable,
    vals: Vec<RsVal>,
    fun_vals: Vec<RsVal>,
    /// Dirty local `fun`/`jp` indices queued for worklist evaluation (drained in descending
    /// `fn_idx` order = caller-before-callee topological order).
    dirty_funs: Vec<u64>,
}

impl<'a> BranchInterp<'a> {
    #[inline]
    fn mark_dirty(&mut self, fn_idx: usize) {
        let wi = fn_idx >> 6;
        if wi >= self.dirty_funs.len() {
            self.dirty_funs.resize(wi + 1, 0);
        }
        self.dirty_funs[wi] |= 1u64 << (fn_idx & 63);
    }

    #[inline]
    fn pop_highest_dirty(&mut self) -> Option<usize> {
        for wi in (0..self.dirty_funs.len()).rev() {
            let w = self.dirty_funs[wi];
            if w != 0 {
                let bit = 63 - w.leading_zeros() as usize;
                self.dirty_funs[wi] = w & !(1u64 << bit);
                return Some((wi << 6) | bit);
            }
        }
        None
    }

    #[inline]
    fn update(&mut self, x: u32, v: RsVal) {
        let slot = &mut self.vals[x as usize];
        let old = std::mem::replace(slot, RsVal::Bot);
        *slot = RsVal::widen(self.ctors, old, v);
    }

    /// Update a local callee's parameters with the call-site arguments and report whether any
    /// parameter's abstract value changed. `elimDeadBranches` runs in `monoPassesNoLambda` after
    /// `lambdaLifting`, so the only local functions remaining are join points called with full
    /// arity (`params.len() == args.len()`); the trailing `params.len() != args.len()` loop mirrors
    /// Lean's `UnreachableBranches.updateParams` verbatim (including its `ret =` overwrite) for
    /// partial applications that do not arise in that pipeline.
    fn update_params(&mut self, params: &[u32], args: &[u32]) -> bool {
        let mut ret = false;
        for (&param, &arg) in params.iter().zip(args.iter()) {
            if matches!(self.vals[param as usize], RsVal::Top) {
                continue;
            }
            match &self.vals[arg as usize] {
                RsVal::Bot => continue,
                RsVal::Top => {
                    self.vals[param as usize] = RsVal::Top;
                    ret = true;
                    continue;
                }
                _ => {}
            }
            if self.vals[param as usize].beq(&self.vals[arg as usize]) {
                continue;
            }
            let arg_val = self.vals[arg as usize].clone();
            if matches!(self.vals[param as usize], RsVal::Bot) {
                self.vals[param as usize] = RsVal::widen(self.ctors, RsVal::Bot, arg_val);
                ret = true;
                continue;
            }
            let old = self.vals[param as usize].clone();
            let new_val = RsVal::widen(self.ctors, old.clone(), arg_val);
            if !new_val.beq(&old) {
                self.vals[param as usize] = new_val;
                ret = true;
            }
        }
        if params.len() != args.len() {
            for &param in &params[args.len().min(params.len())..] {
                ret = matches!(self.vals[param as usize], RsVal::Bot);
                self.vals[param as usize] = RsVal::Top;
            }
        }
        ret
    }

    fn update_params_top(&mut self, params: &[u32]) -> bool {
        let mut ret = false;
        for &param in params {
            if !matches!(self.vals[param as usize], RsVal::Top) {
                self.vals[param as usize] = RsVal::Top;
                ret = true;
            }
        }
        ret
    }

    fn handle_var(&mut self, p: &Prog, x: u32) {
        let fn_slot = p.var_fun[x as usize];
        if fn_slot != 0 {
            let fn_idx = (fn_slot - 1) as usize;
            if self.update_params_top(&p.funs[fn_idx].params) {
                self.mark_dirty(fn_idx);
            }
        }
    }

    fn handle_args(&mut self, p: &Prog, fs: &[u32]) {
        for &x in fs {
            self.handle_var(p, x);
        }
    }

    fn call(&mut self, p: &Prog, fn_idx: usize, args: &[u32]) {
        if self.update_params(&p.funs[fn_idx].params, args) {
            self.mark_dirty(fn_idx);
        }
    }

    fn eval_let_value(&mut self, p: &Prog, lv: &LetV) -> RsVal {
        match lv {
            LetV::Value(v) => v.clone(),
            LetV::Proj(idx, s) => self.vals[*s as usize].proj(self.ctors, *idx),
            LetV::Const(fs, v) => {
                self.handle_args(p, fs);
                v.clone()
            }
            LetV::FunVal(fs, idx) => {
                self.handle_args(p, fs);
                self.fun_vals[*idx].clone()
            }
            LetV::Ctor(cid, fs, fields) => {
                self.handle_args(p, fs);
                let mut fvals = Vec::with_capacity(fields.len());
                for &f in fields {
                    fvals.push(self.vals[f as usize].clone());
                }
                RsVal::Ctor(*cid, fvals)
            }
            LetV::Fvar(_, fs, _) => {
                self.handle_args(p, fs);
                RsVal::Top
            }
        }
    }

    fn run_node(&mut self, p: &Prog, cur: usize, mut node_id: u32, is_initial: bool) {
        loop {
            match &p.nodes[node_id as usize] {
                Node::Lets { range, k } => {
                    for li in &p.lets[range.clone()] {
                        let v = self.eval_let_value(p, &li.v);
                        self.update(li.x, v);
                        if let LetV::Fvar(args, _, f) = &li.v {
                            let fn_slot = p.var_fun[*f as usize];
                            if fn_slot != 0 {
                                self.call(p, (fn_slot - 1) as usize, args);
                            }
                        }
                    }
                    node_id = *k;
                }
                Node::Fdecl { fn_idx, value, k } => {
                    if is_initial {
                        self.run_node(p, cur, *value, true);
                    } else if let Some(idx) = *fn_idx {
                        self.mark_dirty(idx);
                    } else {
                        self.run_node(p, cur, *value, false);
                    }
                    node_id = *k;
                }
                Node::Jmp { fn_idx, args, fun_args } => {
                    self.handle_args(p, fun_args);
                    self.call(p, *fn_idx, args);
                    return;
                }
                Node::Cases { discr, alts } => {
                    let discr_val = self.vals[*discr as usize].clone();
                    for alt in alts {
                        match alt {
                            Branch::Alt { ctor, params, body } => {
                                if let Some(arg_vals) = discr_val.get_ctor_args(*ctor) {
                                    for (&param, val) in params.iter().zip(arg_vals.iter()) {
                                        self.update(param, val.clone());
                                    }
                                } else {
                                    for &param in params {
                                        self.update(param, RsVal::Top);
                                    }
                                }
                                self.run_node(p, cur, *body, is_initial);
                            }
                            Branch::Default { body } => {
                                self.run_node(p, cur, *body, is_initial);
                            }
                        }
                    }
                    return;
                }
                Node::Ret(x) => {
                    self.handle_var(p, *x);
                    let val = self.vals[*x as usize].clone();
                    let old = std::mem::replace(&mut self.fun_vals[cur], RsVal::Bot);
                    self.fun_vals[cur] = RsVal::widen(self.ctors, val, old);
                    return;
                }
                Node::Unreach => return,
            }
        }
    }

    fn visit(&mut self, p: &Prog, cur: usize) {
        self.vals.clear();
        self.vals.resize(p.vars.len(), RsVal::Bot);
        self.vals[0] = RsVal::Top;
        for &param in &p.params {
            self.vals[param as usize] = RsVal::Top;
        }
        self.dirty_funs.clear();
        match p.body {
            Some(body) => {
                self.run_node(p, cur, body, true);
                while let Some(fn_idx) = self.pop_highest_dirty() {
                    let fbody = p.funs[fn_idx].body;
                    self.run_node(p, cur, fbody, false);
                }
            }
            None => {
                let old = std::mem::replace(&mut self.fun_vals[cur], RsVal::Bot);
                self.fun_vals[cur] = RsVal::widen(self.ctors, RsVal::Top, old);
            }
        }
    }
}

fn build_lean_assignment(prog: &Prog, vals: &[RsVal], ctors: &CtorTable) -> Obj {
    let mut entries: Vec<(usize, Obj<FVarId>, Obj)> = Vec::new();
    for i in 1..prog.vars.len() {
        let v = &vals[i];
        if !matches!(v, RsVal::Bot) {
            if let Some(fv) = &prog.vars[i] {
                entries.push((fvar_hash_index(fv.borrow()), fv.clone(), v.to_lean(ctors)));
            }
        }
    }
    let size = entries.len();
    let needed = size * 4 / 3;
    let mut cap = 8usize;
    while needed > cap {
        cap *= 2;
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj> = (0..cap).map(|_| Obj::scalar(0)).collect();
    for (ih, k, v) in entries {
        let idx = ih & mask;
        let tail = std::mem::replace(&mut buckets[idx], Obj::scalar(0));
        buckets[idx] = Obj::ctor(1, [k.erase(), v, tail], 0);
    }
    Obj::ctor(0, [Obj::small(size).erase(), Obj::array_of(buckets.into_iter()).erase()], 0)
}

/// Fast read-only check: returns `true` if `elimDead` on this `code` is a complete no-op
/// (no dead `Cases` branch and no `Cases` alt param with a literal `RsVal`).
fn elim_dead_is_noop<C: Core>(
    rt: &mut Rt<H<C>>,
    ctors: &mut CtorTable,
    prog: &Prog,
    vals: &[RsVal],
    mut code: Ref<'_>,
) -> R<bool> {
    loop {
        match code.tag() {
            0 => code = code.field(1),
            1 | 2 => {
                if !elim_dead_is_noop(rt, ctors, prog, vals, code.field(0).field(4))? {
                    return Ok(false);
                }
                code = code.field(1);
            }
            4 => {
                let cs = code.field(0);
                let discr_val = prog
                    .lookup_var(as_name(cs.field(2))?)
                    .map(|id| &vals[id as usize])
                    .unwrap_or(&RsVal::Bot);
                let alts = cs.field(3);
                for i in 0..alts.array_size() {
                    let alt = alts.array_get(i);
                    match alt.tag() {
                        0 => {
                            let cid = ctors.intern(rt, as_name(alt.field(0))?);
                            if !discr_val.contains_ctor(cid) {
                                return Ok(false);
                            }
                            let ps = alt.field(1);
                            for j in 0..ps.array_size() {
                                if let Some(pid) = prog.lookup_var(as_name(ps.array_get(j).field(0))?) {
                                    if vals[pid as usize].is_literal() {
                                        return Ok(false);
                                    }
                                }
                            }
                            if !elim_dead_is_noop(rt, ctors, prog, vals, alt.field(2))? {
                                return Ok(false);
                            }
                        }
                        2 => {
                            if !elim_dead_is_noop(rt, ctors, prog, vals, alt.field(0))? {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                return Ok(true);
            }
            3 | 5 | 6 => return Ok(true),
            _ => return Ok(false),
        }
    }
}

fn lcnf_decl_elim_dead_branches<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    if args.len() != 6 {
        return rt.fallback(args);
    }
    let Some(decls_raw) = rt.object_arg(args, 0) else { return rt.fallback(args); };
    let Some(c_ctx_raw) = rt.object_arg(args, 1) else { return rt.fallback(args); };
    let Some(c_st_raw) = rt.object_arg(args, 2) else { return rt.fallback(args); };
    let Some(core_ctx_raw) = rt.object_arg(args, 3) else { return rt.fallback(args); };
    let Some(core_st_raw) = rt.object_arg(args, 4) else { return rt.fallback(args); };

    let Some(phase) = raw_c_ctx_phase(c_ctx_raw) else { return rt.fallback(args); };
    let Some(has_trace) = raw_core_ctx_has_trace(core_ctx_raw) else { return rt.fallback(args); };

    if has_trace || phase > 1 {
        return rt.fallback(args);
    }
    let env_obj = raw_st_ref_field0_owned(core_st_raw);
    let Ok(checked_env) = env::Env::of(env_obj.borrow()) else {
        return rt.fallback(args);
    };
    if !env::elaborates_natively(rt, checked_env) {
        return rt.fallback(args);
    }
    let env_exporting = checked_env.exporting();
    let Some(get_summary_fn) = rt.find_str("Lean.Compiler.LCNF.UnreachableBranches.getFunctionSummary?") else {
        return rt.fallback(args);
    };
    let Some(add_summary_fn) = rt.find_str("Lean.Compiler.LCNF.UnreachableBranches.addFunctionSummary") else {
        return rt.fallback(args);
    };
    let Some(elim_dead_fn) = rt.find_str("Lean.Compiler.LCNF.UnreachableBranches.elimDead") else {
        return rt.fallback(args);
    };

    // 1. Sort declarations by `(decl.size, decl.name.toString)`.
    let n = decls_raw.array_size();
    let mut sorted: Vec<Obj> = (0..n).map(|i| decls_raw.array_get(i).to_owned()).collect();
    if n > 1 {
        let mut keys: Vec<(usize, String, usize)> = Vec::with_capacity(n);
        for (i, d) in sorted.iter().enumerate() {
            let nm = as_name(d.borrow().field(0).field(0))?;
            keys.push((raw_decl_size(d.borrow()), lean_name_to_string(nm), i));
        }
        keys.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let orig = sorted;
        sorted = keys.into_iter().map(|(_, _, i)| orig[i].clone()).collect();
    }

    let mut block_names: Vec<Obj<Name>> = Vec::with_capacity(n);
    let mut block_indices: HashTable<(u64, usize)> = HashTable::with_capacity(n);
    for (i, d) in sorted.iter().enumerate() {
        let nm = as_name(d.borrow().field(0).field(0))?;
        let h = lean_rt::name::hash(nm);
        if block_indices
            .find(h, |&(eh, idx)| eh == h && lean_rt::name::eq(block_names[idx].borrow(), nm))
            .is_none()
        {
            block_indices.insert_unique(h, (h, i), |&(eh, _)| eh);
        }
        block_names.push(nm.to_owned());
    }

    let saved_view = rt.elab().m.enter_view(env_exporting);
    let mut ctors = CtorTable::new(rt);
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut dirty: BTreeSet<usize> = BTreeSet::new();
    let mut progs: Vec<Option<Prog>> = Vec::with_capacity(n);

    // 2. Compile each safe decl while borrowing `fun_decls_pure`, then drop it before any mutation.
    let compiled_ok = {
        let fun_decls_obj = c_st_raw.read_ref_cell(false).borrow().field(0).field(4).to_owned();
        let mut cenv = DeclCompileEnv {
            phase,
            env_obj: env_obj.borrow(),
            fun_decls: fun_decls_obj.borrow(),
            block_names: &block_names,
            block_indices: &block_indices,
            get_summary_fn,
            summary_cache: FxHashMap::default(),
            decl_arity_cache: FxHashMap::default(),
            ctors: &mut ctors,
        };
        let mut ok = true;
        let mut seen = FxHashSet::default();
        for (i, d) in sorted.iter().enumerate() {
            if !raw_sig_safe(d.borrow().field(0)) {
                progs.push(None);
                continue;
            }
            match ProgBuilder::compile(rt, &mut cenv, d.borrow()) {
                Ok(prog) => {
                    progs.push(Some(prog));
                    dirty.insert(i);
                    let val = d.borrow().field(1);
                    if !val.is_scalar() && val.tag() == 0 {
                        seen.clear();
                        if let Err(t) = collect_used_block_decls(val.field(0), &cenv, i, &mut callers, &mut seen) {
                            rt.elab().m.leave_view(saved_view);
                            return Err(t);
                        }
                    }
                }
                Err(CompileErr::Trap(t)) => {
                    rt.elab().m.leave_view(saved_view);
                    return Err(t);
                }
                Err(CompileErr::Bail) => {
                    ok = false;
                    break;
                }
            }
        }
        ok
    };
    rt.elab().m.leave_view(saved_view);
    if !compiled_ok {
        return rt.fallback(args);
    }

    // 3. Worklist fixpoint in exact smallest-index widening order.
    let init_fun_vals: Vec<RsVal> = sorted
        .iter()
        .map(|d| if raw_sig_safe(d.borrow().field(0)) { RsVal::Bot } else { RsVal::Top })
        .collect();
    let mut interp = BranchInterp { ctors: &ctors, vals: Vec::new(), fun_vals: init_fun_vals, dirty_funs: Vec::new() };
    let mut last: Vec<Option<Vec<RsVal>>> = vec![None; n];
    while let Some(i) = dirty.pop_first() {
        let Some(p) = progs[i].as_ref() else { continue };
        let current = interp.fun_vals[i].clone();
        interp.visit(p, i);
        let updated = &interp.fun_vals[i];
        last[i] = Some(std::mem::take(&mut interp.vals));
        if !updated.beq(&current) {
            for &caller in &callers[i] {
                dirty.insert(caller);
            }
            if !matches!(updated, RsVal::Top) {
                dirty.insert(i);
            }
        }
    }
    let fun_vals = interp.fun_vals;

    // 4. Add function summaries to `core_st.env`.
    drop(env_obj);
    let mut new_env = raw_st_ref_field0_owned(core_st_raw);
    for i in 0..n {
        let nm = block_names[i].clone().erase();
        let val = fun_vals[i].to_lean(&ctors);
        new_env = rt.call_values(add_summary_fn, vec![Value::Obj(new_env), Value::Obj(nm), Value::Obj(val)])?;
    }
    raw_st_ref_set_field0(rt, core_st_raw, new_env)?;

    // 5. Fast-path check: only invoke Lean's `elimDead` on decls that actually have a dead branch or literal param!
    let mut out_decls: Vec<Obj> = sorted;
    let saved_view2 = rt.elab().m.enter_view(env_exporting);
    let mut need_lean: SmallVec<[usize; 4]> = SmallVec::new();
    for i in 0..n {
        if !raw_sig_safe(out_decls[i].borrow().field(0)) {
            continue;
        }
        let val = out_decls[i].borrow().field(1);
        if val.is_scalar() || val.tag() != 0 {
            continue;
        }
        let (Some(p), Some(vals)) = (progs[i].as_ref(), last[i].as_deref()) else {
            continue;
        };
        match elim_dead_is_noop(rt, &mut ctors, p, vals, val.field(0)) {
            Ok(true) => {}
            Ok(false) => need_lean.push(i),
            Err(t) => {
                rt.elab().m.leave_view(saved_view2);
                return Err(t);
            }
        }
    }
    rt.elab().m.leave_view(saved_view2);

    for pos in need_lean {
        let p = progs[pos].as_ref().unwrap();
        let vals = last[pos].as_deref().unwrap();
        let assign_obj = build_lean_assignment(p, vals, &ctors);
        let d = std::mem::replace(&mut out_decls[pos], Obj::scalar(0));
        let res = rt.call_values(
            elim_dead_fn,
            vec![
                Value::Obj(assign_obj),
                Value::Obj(d),
                Value::Obj(c_ctx_raw.to_owned()),
                Value::Obj(c_st_raw.to_owned()),
                Value::Obj(core_ctx_raw.to_owned()),
                Value::Obj(core_st_raw.to_owned()),
                Value::Scalar(0),
            ],
        )?;
        if res.borrow().tag() != 0 {
            return Ok(res.into_raw() as u64);
        }
        out_decls[pos] = res.borrow().field(0).to_owned();
    }

    let out_arr = Obj::array_of(out_decls.into_iter()).erase();
    Ok(Obj::ctor(0, [out_arr], 0).into_raw() as u64)
}

// ===========================================================================
// Part 2: Native `_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer`
// ===========================================================================

#[inline]
fn raw_impure_type_name(ty: Ref<'_>) -> Option<&[u8]> {
    // Lean.Expr.const (tag 4, field 0 = Name)
    if !ty.is_scalar() && ty.tag() == 4 {
        let nm = ty.field(0);
        // Name.str (tag 1, field 0 = pre, field 1 = str) with pre == anonymous (scalar 0)
        if !nm.is_scalar() && nm.tag() == 1 && nm.field(0).is_scalar() {
            return Some(nm.field(1).bytes());
        }
    }
    None
}

#[inline]
fn raw_impure_type_is_scalar(ty: Ref<'_>) -> bool {
    matches!(
        raw_impure_type_name(ty),
        Some(b"Float" | b"Float32" | b"UInt8" | b"UInt16" | b"UInt32" | b"UInt64" | b"USize")
    )
}

#[inline]
fn raw_impure_type_is_possible_ref(ty: Ref<'_>) -> bool {
    matches!(raw_impure_type_name(ty), Some(b"obj" | b"tobj"))
}

#[inline]
fn raw_ctor_info_is_scalar(info: Ref<'_>) -> bool {
    raw_nat_u64(info.field(2)) == Some(0)
        && raw_nat_u64(info.field(3)) == Some(0)
        && raw_nat_u64(info.field(4)) == Some(0)
}

struct BorrowFVars {
    table: HashTable<(u64, u32)>,
    fvars: Vec<Obj<FVarId>>,
    annotated_borrow: Vec<bool>,
    owners: Vec<bool>,
    edges: Vec<SmallVec<[u32; 2]>>,
    queue: Vec<u32>,
}

impl BorrowFVars {
    fn new() -> Self {
        Self {
            table: HashTable::new(),
            fvars: Vec::new(),
            annotated_borrow: Vec::new(),
            owners: Vec::new(),
            edges: Vec::new(),
            queue: Vec::new(),
        }
    }

    #[inline]
    fn intern(&mut self, fv: Ref<'_, FVarId>) -> u32 {
        let h = lean_rt::name::hash(fv);
        if let Some(&(_, id)) = self.table.find(h, |&(eh, id)| {
            eh == h
                && (self.fvars[id as usize].borrow().same(fv)
                    || lean_rt::name::eq(self.fvars[id as usize].borrow(), fv))
        }) {
            return id;
        }
        let id = self.fvars.len() as u32;
        self.fvars.push(fv.to_owned());
        self.annotated_borrow.push(false);
        self.owners.push(false);
        self.edges.push(SmallVec::new());
        self.table.insert_unique(h, (h, id), |&(eh, _)| eh);
        id
    }

    #[inline]
    fn seed(&mut self, x: u32, forced: bool) {
        if forced || !self.annotated_borrow[x as usize] {
            if !self.owners[x as usize] {
                self.owners[x as usize] = true;
                self.queue.push(x);
            }
        }
    }

    #[inline]
    fn edge(&mut self, src: u32, dst: u32, forced: bool) {
        if forced || !self.annotated_borrow[dst as usize] {
            self.edges[src as usize].push(dst);
        }
    }
}

struct ParamEntry {
    fvar_id: u32,
    borrow: bool,
    is_scalar: bool,
    is_possible_ref: bool,
    raw: Obj,
}

enum BorrowKey {
    Decl(Obj<Name>),
    Jp(Obj<Name>, Obj<FVarId>),
}

struct BorrowGroup {
    key: BorrowKey,
    params: SmallVec<[ParamEntry; 8]>,
}

struct BorrowCtx<'a> {
    env_obj: Ref<'a>,
    fvs: BorrowFVars,
    groups: Vec<BorrowGroup>,
    decl_map: HashTable<(u64, usize)>,
    jp_map: HashTable<(u64, usize)>,
    ext_sig_cache: FxHashMap<u64, SmallVec<[(Obj<Name>, SmallVec<[(bool, bool); 8]>); 1]>>,
    in_scope: FxHashSet<u32>,
}

impl<'a> BorrowCtx<'a> {
    fn find_decl_group(&self, name: Ref<'_, Name>) -> Option<usize> {
        let h = lean_rt::name::hash(name);
        self.decl_map
            .find(h, |&(eh, idx)| {
                eh == h
                    && match &self.groups[idx].key {
                        BorrowKey::Decl(n) => n.borrow().same(name) || lean_rt::name::eq(n.borrow(), name),
                        _ => false,
                    }
            })
            .map(|&(_, idx)| idx)
    }

    fn find_jp_group(&self, decl_name: Ref<'_, Name>, jp: Ref<'_, FVarId>) -> Option<usize> {
        let h = lean_rt::name::mix_hash(lean_rt::name::hash(decl_name), lean_rt::name::hash(jp));
        self.jp_map
            .find(h, |&(eh, idx)| {
                eh == h
                    && match &self.groups[idx].key {
                        BorrowKey::Jp(n, j) => {
                            (j.borrow().same(jp) || lean_rt::name::eq(j.borrow(), jp))
                                && (n.borrow().same(decl_name) || lean_rt::name::eq(n.borrow(), decl_name))
                        }
                        _ => false,
                    }
            })
            .map(|&(_, idx)| idx)
    }

    fn init_params(&mut self, ps: Ref<'_>, exported: bool) -> R<SmallVec<[ParamEntry; 8]>> {
        let n = ps.array_size();
        let mut out = SmallVec::with_capacity(n);
        for i in 0..n {
            let p = ps.array_get(i);
            let id = self.fvs.intern(as_name(p.field(0))?);
            if raw_param_borrow(p) {
                self.fvs.annotated_borrow[id as usize] = true;
            }
            let ty = p.field(2);
            let is_scalar = raw_impure_type_is_scalar(ty);
            let is_possible_ref = raw_impure_type_is_possible_ref(ty);
            let init_borrow = if exported { false } else { is_possible_ref };
            out.push(ParamEntry {
                fvar_id: id,
                borrow: init_borrow,
                is_scalar,
                is_possible_ref,
                raw: p.to_owned(),
            });
        }
        Ok(out)
    }

    fn collect_init_code(&mut self, decl_name: Ref<'_, Name>, mut code: Ref<'_>) -> R<bool> {
        loop {
            match code.tag() {
                2 => {
                    // Jp(fdecl, k)
                    let jp = code.field(0);
                    let jp_fv = as_name(jp.field(0))?;
                    let params = self.init_params(jp.field(2), false)?;
                    let idx = self.groups.len();
                    let h = lean_rt::name::mix_hash(lean_rt::name::hash(decl_name), lean_rt::name::hash(jp_fv));
                    self.groups.push(BorrowGroup {
                        key: BorrowKey::Jp(decl_name.to_owned(), jp_fv.to_owned()),
                        params,
                    });
                    if let Some(slot) = self.jp_map.find_mut(h, |&(eh, gi)| {
                        eh == h
                            && match &self.groups[gi].key {
                                BorrowKey::Jp(n, j) => {
                                    lean_rt::name::eq(n.borrow(), decl_name) && lean_rt::name::eq(j.borrow(), jp_fv)
                                }
                                _ => false,
                            }
                    }) {
                        slot.1 = idx;
                    } else {
                        self.jp_map.insert_unique(h, (h, idx), |&(eh, _)| eh);
                    }
                    if !self.collect_init_code(decl_name, jp.field(4))? {
                        return Ok(false);
                    }
                    code = code.field(1);
                }
                4 => {
                    let alts = code.field(0).field(3);
                    for i in 0..alts.array_size() {
                        if !self.collect_init_code(decl_name, raw_alt_code(alts.array_get(i)))? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                0 => code = code.field(1), // Let
                8 => code = code.field(3), // Uset
                9 => code = code.field(5), // Sset
                3 | 5 | 6 => return Ok(true),
                _ => return Ok(false),
            }
        }
    }

    fn mark_args(&mut self, args: Ref<'_>, forced: bool) -> R<()> {
        for i in 0..args.array_size() {
            let a = args.array_get(i);
            if !a.is_scalar() && a.tag() == 1 {
                let x = self.fvs.intern(as_name(a.field(0))?);
                self.fvs.seed(x, forced);
            }
        }
        Ok(())
    }

    fn mark_packed_args(&mut self, args: Ref<'_>) -> R<()> {
        for i in 0..args.array_size() {
            let a = args.array_get(i);
            if !a.is_scalar() && a.tag() == 1 {
                let x = self.fvs.intern(as_name(a.field(0))?);
                if self.in_scope.contains(&x) {
                    self.fvs.seed(x, false);
                }
            }
        }
        Ok(())
    }

    fn pass_local_args(&mut self, args: Ref<'_>, group_idx: usize, forced: bool) -> R<()> {
        let n = args.array_size();
        for i in 0..n {
            let (is_scalar, p_borrow, p_fv) = {
                let p = &self.groups[group_idx].params[i];
                (p.is_scalar, p.borrow, p.fvar_id)
            };
            if !is_scalar {
                let a = args.array_get(i);
                if !a.is_scalar() && a.tag() == 1 {
                    let x = self.fvs.intern(as_name(a.field(0))?);
                    if !p_borrow {
                        self.fvs.seed(x, forced);
                    } else {
                        self.fvs.edge(p_fv, x, forced);
                    }
                }
            }
        }
        Ok(())
    }

    fn own_local_params(&mut self, args: Ref<'_>, group_idx: usize, forced: bool) -> R<()> {
        let n = args.array_size();
        for i in 0..n {
            let p_fv = self.groups[group_idx].params[i].fvar_id;
            let a = args.array_get(i);
            if !a.is_scalar() && a.tag() == 1 {
                let x = self.fvs.intern(as_name(a.field(0))?);
                self.fvs.edge(x, p_fv, forced);
            }
        }
        Ok(())
    }

    fn ext_sig<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        fn_name: Ref<'_, Name>,
    ) -> R<Option<SmallVec<[(bool, bool); 8]>>> {
        let h = lean_rt::name::hash(fn_name);
        if let Some(bucket) = self.ext_sig_cache.get(&h) {
            for (k, v) in bucket {
                if k.borrow().same(fn_name) || lean_rt::name::eq(k.borrow(), fn_name) {
                    return Ok(Some(v.clone()));
                }
            }
        }
        let Some(opt) = env::compiler::lookup_impure_sig_raw_in_env(rt, self.env_obj, fn_name)? else {
            return Ok(None);
        };
        let opt_ref = opt.borrow();
        if opt_ref.is_scalar() {
            return Ok(None);
        }
        let ps = opt_ref.field(0).field(3);
        let mut info = SmallVec::with_capacity(ps.array_size());
        for i in 0..ps.array_size() {
            let p = ps.array_get(i);
            info.push((raw_impure_type_is_scalar(p.field(2)), raw_param_borrow(p)));
        }
        self.ext_sig_cache.entry(h).or_default().push((fn_name.to_owned(), info.clone()));
        Ok(Some(info))
    }

    fn collect_let_value<C: Core>(&mut self, rt: &mut Rt<H<C>>, result: u32, val: Ref<'_>) -> R<bool> {
        if val.is_scalar() {
            return Ok(true);
        }
        match val.tag() {
            11 => {
                // Reset(n, var)
                let x = self.fvs.intern(as_name(val.field(1))?);
                self.fvs.seed(result, true);
                self.fvs.seed(x, true);
            }
            12 => {
                // Reuse(var, i, args)
                let x = self.fvs.intern(as_name(val.field(0))?);
                self.fvs.seed(result, true);
                self.fvs.seed(x, true);
                self.mark_packed_args(val.field(2))?;
            }
            6 => {
                // Oproj(i, var)
                let x = self.fvs.intern(as_name(val.field(1))?);
                self.fvs.edge(x, result, false);
                self.fvs.edge(result, x, false);
            }
            9 => {
                // Fap(fn, args)
                let fn_name = as_name(val.field(0))?;
                let args = val.field(1);
                if is_name_2(fn_name, "Array", "getInternal") || is_name_2(fn_name, "Array", "uget") {
                    if args.array_size() > 1 {
                        let a = args.array_get(1);
                        if !a.is_scalar() && a.tag() == 1 {
                            let x = self.fvs.intern(as_name(a.field(0))?);
                            self.fvs.edge(x, result, false);
                        }
                    }
                } else if is_name_2(fn_name, "Array", "get!Internal") {
                    for idx in [1usize, 2usize] {
                        if args.array_size() > idx {
                            let a = args.array_get(idx);
                            if !a.is_scalar() && a.tag() == 1 {
                                let x = self.fvs.intern(as_name(a.field(0))?);
                                self.fvs.edge(x, result, false);
                            }
                        }
                    }
                } else if args.array_size() > 0 {
                    self.fvs.seed(result, true);
                    if let Some(gi) = self.find_decl_group(fn_name) {
                        if args.array_size() > self.groups[gi].params.len() {
                            return Ok(false);
                        }
                        self.pass_local_args(args, gi, false)?;
                    } else {
                        let Some(sig) = self.ext_sig(rt, fn_name)? else {
                            return Ok(false);
                        };
                        if args.array_size() > sig.len() {
                            return Ok(false);
                        }
                        for i in 0..args.array_size() {
                            let (is_scalar, p_borrow) = sig[i];
                            if !is_scalar && !p_borrow {
                                let a = args.array_get(i);
                                if !a.is_scalar() && a.tag() == 1 {
                                    let x = self.fvs.intern(as_name(a.field(0))?);
                                    self.fvs.seed(x, false);
                                }
                            }
                        }
                    }
                }
            }
            5 => {
                // Ctor(i, args)
                if !raw_ctor_info_is_scalar(val.field(0)) {
                    self.fvs.seed(result, true);
                    self.mark_packed_args(val.field(1))?;
                }
            }
            4 => {
                // Fvar(fv, args)
                let x = self.fvs.intern(as_name(val.field(0))?);
                self.fvs.seed(result, true);
                self.fvs.seed(x, false);
                self.mark_args(val.field(1), false)?;
            }
            10 => {
                // Pap(fn, args)
                self.fvs.seed(result, true);
                self.mark_args(val.field(1), false)?;
            }
            0 => {
                // Lit(val): Lean 4.37 `LitValue.isPossibleRef` (`.str` or `.nat n` with `n > 2^31 - 1`).
                let lit = val.field(0);
                if !lit.is_scalar() {
                    let is_ref = match lit.tag() {
                        1 => true, // Str
                        0 => raw_nat_u64(lit.field(0)).map_or(true, |v| v > (1u64 << 31) - 1),
                        _ => false,
                    };
                    if is_ref {
                        self.fvs.seed(result, true);
                    }
                }
            }
            _ => {}
        }
        Ok(true)
    }

    fn collect_code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl_name: Ref<'_, Name>,
        code: Ref<'_>,
    ) -> R<bool> {
        let mut lets: Vec<(u32, Ref<'_>, Option<(Ref<'_, Name>, Ref<'_>, Ref<'_, FVarId>, Ref<'_, FVarId>)>)> = Vec::new();
        let mut cur = code;
        let ok = loop {
            match cur.tag() {
                0 => {
                    // Let(decl, k)
                    let ld = cur.field(0);
                    let next = cur.field(1);
                    let ld_fv = as_name(ld.field(0))?;
                    let res_id = self.fvs.intern(ld_fv);
                    let lv = ld.field(3);
                    let tail = if !lv.is_scalar() && lv.tag() == 9 && !next.is_scalar() && next.tag() == 5 {
                        Some((as_name(lv.field(0))?, lv.field(1), ld_fv, as_name(next.field(0))?))
                    } else {
                        None
                    };
                    lets.push((res_id, lv, tail));
                    cur = next;
                }
                2 => {
                    // Jp(fdecl, k)
                    let jp = cur.field(0);
                    let ps = jp.field(2);
                    let mut added: SmallVec<[u32; 8]> = SmallVec::with_capacity(ps.array_size());
                    for i in 0..ps.array_size() {
                        let id = self.fvs.intern(as_name(ps.array_get(i).field(0))?);
                        if self.in_scope.insert(id) {
                            added.push(id);
                        }
                    }
                    let ok_val = self.collect_code(rt, decl_name, jp.field(4))?;
                    for id in added {
                        self.in_scope.remove(&id);
                    }
                    if !ok_val {
                        break false;
                    }
                    cur = cur.field(1);
                }
                3 => {
                    // Jmp(jp, args)
                    let Some(gi) = self.find_jp_group(decl_name, as_name(cur.field(0))?) else {
                        break false;
                    };
                    let args = cur.field(1);
                    if args.array_size() > self.groups[gi].params.len() {
                        break false;
                    }
                    self.pass_local_args(args, gi, false)?;
                    self.own_local_params(args, gi, true)?;
                    break true;
                }
                4 => {
                    let alts = cur.field(0).field(3);
                    let mut all_ok = true;
                    for i in 0..alts.array_size() {
                        if !self.collect_code(rt, decl_name, raw_alt_code(alts.array_get(i)))? {
                            all_ok = false;
                            break;
                        }
                    }
                    break all_ok;
                }
                8 => cur = cur.field(3), // Uset
                9 => cur = cur.field(5), // Sset
                5 | 6 => break true,     // Return / Unreach
                _ => break false,
            }
        };
        if !ok {
            return Ok(false);
        }
        for (res_id, val, tail) in lets.into_iter().rev() {
            if !self.collect_let_value(rt, res_id, val)? {
                return Ok(false);
            }
            if let Some((f, args, decl_fv, ret_fv)) = tail {
                if lean_rt::name::eq(f, decl_name) && lean_rt::name::eq(ret_fv, decl_fv) {
                    let Some(gi) = self.find_decl_group(f) else {
                        return Ok(false);
                    };
                    if args.array_size() > self.groups[gi].params.len() {
                        return Ok(false);
                    }
                    self.own_local_params(args, gi, true)?;
                }
            }
        }
        Ok(true)
    }
}

fn lcnf_infer_borrow<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    if args.len() != 6 {
        return rt.fallback(args);
    }
    let Some(decls_raw) = rt.object_arg(args, 0) else { return rt.fallback(args); };
    let Some(core_ctx_raw) = rt.object_arg(args, 3) else { return rt.fallback(args); };
    let Some(core_st_raw) = rt.object_arg(args, 4) else { return rt.fallback(args); };

    let Some(has_trace) = raw_core_ctx_has_trace(core_ctx_raw) else { return rt.fallback(args); };
    if has_trace {
        return rt.fallback(args);
    }
    let env_obj = raw_st_ref_field0_owned(core_st_raw);
    let Ok(checked_env) = env::Env::of(env_obj.borrow()) else {
        return rt.fallback(args);
    };
    if !env::elaborates_natively(rt, checked_env) {
        return rt.fallback(args);
    }
    let Some(is_export_fn) = rt.find_str("Lean.isExport") else {
        return rt.fallback(args);
    };

    let n = decls_raw.array_size();
    let decls: Vec<Obj> = (0..n).map(|i| decls_raw.array_get(i).to_owned()).collect();

    let mut ctx = BorrowCtx {
        env_obj: env_obj.borrow(),
        fvs: BorrowFVars::new(),
        groups: Vec::new(),
        decl_map: HashTable::new(),
        jp_map: HashTable::new(),
        ext_sig_cache: FxHashMap::default(),
        in_scope: FxHashSet::default(),
    };

    // 1. Initialize ParamMap entries (`mkInitParamMap`).
    for d in &decls {
        let val = d.borrow().field(1);
        if !val.is_scalar() && val.tag() == 0 {
            let sig = d.borrow().field(0);
            let dname = as_name(sig.field(0))?;
            let exported_val = rt.call_values_scalar(
                is_export_fn,
                vec![Value::Obj(env_obj.clone()), Value::Obj(dname.to_owned().erase())],
            )?;
            let exported = exported_val != 0;
            let params = ctx.init_params(sig.field(3), exported)?;
            let idx = ctx.groups.len();
            let h = lean_rt::name::hash(dname);
            ctx.groups.push(BorrowGroup { key: BorrowKey::Decl(dname.to_owned()), params });
            if let Some(slot) = ctx.decl_map.find_mut(h, |&(eh, gi)| {
                eh == h
                    && match &ctx.groups[gi].key {
                        BorrowKey::Decl(nm) => lean_rt::name::eq(nm.borrow(), dname),
                        _ => false,
                    }
            }) {
                slot.1 = idx;
            } else {
                ctx.decl_map.insert_unique(h, (h, idx), |&(eh, _)| eh);
            }
            if !ctx.collect_init_code(dname, val.field(0))? {
                drop(ctx);
                drop(env_obj);
                return rt.fallback(args);
            }
        }
    }

    // 2. Seed initially owned parameters (`!p.borrow && p.type.isPossibleRef`).
    let mut initial_seeds: SmallVec<[u32; 16]> = SmallVec::new();
    for g in &ctx.groups {
        for p in &g.params {
            if !p.borrow && p.is_possible_ref {
                initial_seeds.push(p.fvar_id);
            }
        }
    }
    for fv in initial_seeds {
        ctx.fvs.seed(fv, true);
    }

    // 3. Build ownership constraints across all decls.
    for d in &decls {
        let val = d.borrow().field(1);
        if !val.is_scalar() && val.tag() == 0 {
            let sig = d.borrow().field(0);
            let dname = as_name(sig.field(0))?;
            let ps = sig.field(3);
            ctx.in_scope.clear();
            for i in 0..ps.array_size() {
                let id = ctx.fvs.intern(as_name(ps.array_get(i).field(0))?);
                ctx.in_scope.insert(id);
            }
            if !ctx.collect_code(rt, dname, val.field(0))? {
                drop(ctx);
                drop(env_obj);
                return rt.fallback(args);
            }
        }
    }

    // 4. Worklist BFS propagation.
    let mut pos = 0usize;
    while pos < ctx.fvs.queue.len() {
        let x = ctx.fvs.queue[pos];
        pos += 1;
        let edges = std::mem::take(&mut ctx.fvs.edges[x as usize]);
        for y in edges {
            if !ctx.fvs.owners[y as usize] {
                ctx.fvs.owners[y as usize] = true;
                ctx.fvs.queue.push(y);
            }
        }
    }

    // 5. Build Lean `ParamMap`.
    let n_groups = ctx.groups.len();
    let needed = n_groups * 4 / 3;
    let mut cap = 8usize;
    while needed > cap {
        cap *= 2;
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj> = (0..cap).map(|_| Obj::scalar(0)).collect();
    let mut map_size = 0usize;
    let mut active = vec![false; n_groups];
    for &(_, idx) in ctx.decl_map.iter() {
        active[idx] = true;
    }
    for &(_, idx) in ctx.jp_map.iter() {
        active[idx] = true;
    }
    for (idx, g) in ctx.groups.into_iter().enumerate() {
        if !active[idx] {
            continue;
        }
        let (key_obj, key_hash) = match g.key {
            BorrowKey::Decl(name) => {
                let h = lean_rt::name::mix_hash(0, lean_rt::name::hash(name.borrow()));
                (Obj::ctor(0, [name.erase()], 0), h)
            }
            BorrowKey::Jp(name, jp) => {
                let h = lean_rt::name::mix_hash(
                    lean_rt::name::mix_hash(1, lean_rt::name::hash(name.borrow())),
                    lean_rt::name::mix_hash(0, lean_rt::name::hash(jp.borrow())),
                );
                (Obj::ctor(1, [name.erase(), jp.erase()], 0), h)
            }
        };
        let ps_arr = Obj::array_of(g.params.into_iter().map(|p| {
            let final_borrow = p.borrow && !ctx.fvs.owners[p.fvar_id as usize];
            if raw_param_borrow(p.raw.borrow()) == final_borrow {
                p.raw
            } else {
                let mut o = p.raw.borrow().copy_ctor();
                o.set_scalar_field(3, 0, final_borrow);
                o
            }
        }))
        .erase();
        let bidx = scramble_hash(key_hash) & mask;
        let tail = std::mem::replace(&mut buckets[bidx], Obj::scalar(0));
        buckets[bidx] = Obj::ctor(1, [key_obj, ps_arr, tail], 0);
        map_size += 1;
    }
    let map_obj = Obj::ctor(0, [Obj::small(map_size).erase(), Obj::array_of(buckets.into_iter()).erase()], 0);

    let ann_fvs: Vec<Obj<FVarId>> = ctx
        .fvs
        .fvars
        .into_iter()
        .zip(ctx.fvs.annotated_borrow.into_iter())
        .filter_map(|(fv, ann)| ann.then_some(fv))
        .collect();
    let ann_size = ann_fvs.len();
    let ann_needed = ann_size * 4 / 3;
    let mut ann_cap = 8usize;
    while ann_needed > ann_cap {
        ann_cap *= 2;
    }
    let ann_mask = ann_cap - 1;
    let mut ann_buckets: Vec<Obj> = (0..ann_cap).map(|_| Obj::scalar(0)).collect();
    for fv in ann_fvs {
        let bidx = fvar_hash_index(fv.borrow()) & ann_mask;
        let tail = std::mem::replace(&mut ann_buckets[bidx], Obj::scalar(0));
        ann_buckets[bidx] = Obj::ctor(1, [fv.erase(), Obj::scalar(0), tail], 0);
    }
    let ann_obj = Obj::ctor(
        0,
        [Obj::small(ann_size).erase(), Obj::array_of(ann_buckets.into_iter()).erase()],
        0,
    );

    let param_map = Obj::ctor(0, [map_obj, ann_obj], 0);
    Ok(Obj::ctor(0, [param_map], 0).into_raw() as u64)
}

// ===========================================================================
// Part 3: Native `Lean.IR.checkDecls` (`Lean/Compiler/IR/Checker.lean`)
// ===========================================================================

const IR_MAX_CTOR_TAG: u64 = 243;
const IR_MAX_CTOR_NUM_OBJS: u64 = 255;
const IR_MAX_CTOR_SCALARS_SIZE: u64 = 1023;
const IR_FAST_IDX_LIMIT: usize = 65_536;

#[inline]
fn ir_type_tag(ty: Ref<'_>) -> usize {
    if ty.is_scalar() {
        ty.unbox()
    } else {
        ty.tag() as usize
    }
}

#[inline]
fn ir_type_is_obj(ty: Ref<'_>) -> bool {
    matches!(ir_type_tag(ty), 7 | 8 | 12 | 13)
}

#[inline]
fn ir_type_is_scalar(ty: Ref<'_>) -> bool {
    matches!(ir_type_tag(ty), 0..=5 | 9)
}

fn ir_type_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    if a.is_scalar() || b.is_scalar() {
        return a.is_scalar() && b.is_scalar() && a.unbox() == b.unbox();
    }
    let ta = a.tag();
    if ta != b.tag() {
        return false;
    }
    match ta {
        10 => {
            let na = a.field(0);
            let nb = b.field(0);
            let names_eq = if na.is_scalar() && nb.is_scalar() {
                true
            } else if !na.is_scalar() && !nb.is_scalar() {
                match (na.field(0).downcast::<Name>(), nb.field(0).downcast::<Name>()) {
                    (Ok(x), Ok(y)) => x.same(y) || lean_rt::name::eq(x, y),
                    _ => false,
                }
            } else {
                false
            };
            if !names_eq {
                return false;
            }
            let tsa = a.field(1);
            let tsb = b.field(1);
            let len = tsa.array_size();
            if len != tsb.array_size() {
                return false;
            }
            (0..len).all(|i| ir_type_eq(tsa.array_get(i), tsb.array_get(i)))
        }
        11 => {
            let names_eq = match (a.field(0).downcast::<Name>(), b.field(0).downcast::<Name>()) {
                (Ok(x), Ok(y)) => x.same(y) || lean_rt::name::eq(x, y),
                _ => false,
            };
            if !names_eq {
                return false;
            }
            let tsa = a.field(1);
            let tsb = b.field(1);
            let len = tsa.array_size();
            if len != tsb.array_size() {
                return false;
            }
            (0..len).all(|i| ir_type_eq(tsa.array_get(i), tsb.array_get(i)))
        }
        _ => false,
    }
}

/// The arity of an IR declaration of the environment by its name, `None` when the environment has no IR for it
/// (`Lean.IR.findEnvDecl'`'s lookup outside the declarations checked together).
type EnvArity<'f> = dyn FnMut(Ref<'_, Name>) -> R<Option<Option<usize>>> + 'f;

struct IrChecker<'a> {
    local_decls: FxHashMap<u64, SmallVec<[(Ref<'a, Name>, usize); 1]>>,
    env_arity_cache: FxHashMap<u64, SmallVec<[(Obj<Name>, Option<usize>); 1]>>,
    found_vars_fast: Vec<bool>,
    found_vars_slow: FxHashSet<u64>,
    found_jps_fast: Vec<bool>,
    found_jps_slow: FxHashSet<u64>,
    local_vars_fast: Vec<Option<Ref<'a>>>,
    local_vars_slow: FxHashMap<u64, Ref<'a>>,
    local_jps_fast: Vec<bool>,
    local_jps_slow: FxHashSet<u64>,
    var_trail: Vec<(u64, Option<Ref<'a>>)>,
    jp_trail: Vec<(u64, bool)>,
}

impl<'a> IrChecker<'a> {
    fn new(decls: Ref<'a>) -> R<Self> {
        let n = decls.array_size();
        let mut local_decls: FxHashMap<u64, SmallVec<[(Ref<'a, Name>, usize); 1]>> = FxHashMap::default();
        for i in 0..n {
            let d = decls.array_get(i);
            let nm = as_name(d.field(0))?;
            let arity = d.field(1).array_size();
            let h = lean_rt::name::hash(nm);
            let bucket = local_decls.entry(h).or_default();
            if !bucket.iter().any(|(k, _)| k.same(nm) || lean_rt::name::eq(*k, nm)) {
                bucket.push((nm, arity));
            }
        }
        Ok(Self {
            local_decls,
            env_arity_cache: FxHashMap::default(),
            found_vars_fast: Vec::new(),
            found_vars_slow: FxHashSet::default(),
            found_jps_fast: Vec::new(),
            found_jps_slow: FxHashSet::default(),
            local_vars_fast: Vec::new(),
            local_vars_slow: FxHashMap::default(),
            local_jps_fast: Vec::new(),
            local_jps_slow: FxHashSet::default(),
            var_trail: Vec::new(),
            jp_trail: Vec::new(),
        })
    }

    fn reset_for_decl(&mut self) {
        self.found_vars_fast.fill(false);
        self.found_vars_slow.clear();
        self.found_jps_fast.fill(false);
        self.found_jps_slow.clear();
        self.local_vars_fast.fill(None);
        self.local_vars_slow.clear();
        self.local_jps_fast.fill(false);
        self.local_jps_slow.clear();
        self.var_trail.clear();
        self.jp_trail.clear();
    }

    #[inline]
    fn mark_var(&mut self, id: u64) -> bool {
        let idx = id as usize;
        if idx < IR_FAST_IDX_LIMIT {
            if idx >= self.found_vars_fast.len() {
                self.found_vars_fast.resize((idx + 1).next_power_of_two().min(IR_FAST_IDX_LIMIT), false);
            }
            if self.found_vars_fast[idx] {
                return false;
            }
            self.found_vars_fast[idx] = true;
            true
        } else {
            self.found_vars_slow.insert(id)
        }
    }

    #[inline]
    fn mark_jp(&mut self, id: u64) -> bool {
        let idx = id as usize;
        if idx < IR_FAST_IDX_LIMIT {
            if idx >= self.found_jps_fast.len() {
                self.found_jps_fast.resize((idx + 1).next_power_of_two().min(IR_FAST_IDX_LIMIT), false);
            }
            if self.found_jps_fast[idx] {
                return false;
            }
            self.found_jps_fast[idx] = true;
            true
        } else {
            self.found_jps_slow.insert(id)
        }
    }

    #[inline]
    fn add_local_var(&mut self, id: u64, ty: Ref<'a>) {
        let idx = id as usize;
        if idx < IR_FAST_IDX_LIMIT {
            if idx >= self.local_vars_fast.len() {
                self.local_vars_fast.resize((idx + 1).next_power_of_two().min(IR_FAST_IDX_LIMIT), None);
            }
            let prev = self.local_vars_fast[idx].replace(ty);
            self.var_trail.push((id, prev));
        } else {
            let prev = self.local_vars_slow.insert(id, ty);
            self.var_trail.push((id, prev));
        }
    }

    #[inline]
    fn add_local_jp(&mut self, id: u64) {
        let idx = id as usize;
        if idx < IR_FAST_IDX_LIMIT {
            if idx >= self.local_jps_fast.len() {
                self.local_jps_fast.resize((idx + 1).next_power_of_two().min(IR_FAST_IDX_LIMIT), false);
            }
            let prev = self.local_jps_fast[idx];
            self.local_jps_fast[idx] = true;
            self.jp_trail.push((id, prev));
        } else {
            let prev = !self.local_jps_slow.insert(id);
            self.jp_trail.push((id, prev));
        }
    }

    #[inline]
    fn unwind(&mut self, var_mark: usize, jp_mark: usize) {
        while self.var_trail.len() > var_mark {
            let (id, prev) = self.var_trail.pop().unwrap();
            let idx = id as usize;
            if idx < IR_FAST_IDX_LIMIT {
                self.local_vars_fast[idx] = prev;
            } else if let Some(p) = prev {
                self.local_vars_slow.insert(id, p);
            } else {
                self.local_vars_slow.remove(&id);
            }
        }
        while self.jp_trail.len() > jp_mark {
            let (id, prev) = self.jp_trail.pop().unwrap();
            let idx = id as usize;
            if idx < IR_FAST_IDX_LIMIT {
                self.local_jps_fast[idx] = prev;
            } else if prev {
                self.local_jps_slow.insert(id);
            } else {
                self.local_jps_slow.remove(&id);
            }
        }
    }

    #[inline]
    fn get_var_type(&self, id: u64) -> Option<Ref<'a>> {
        let idx = id as usize;
        if idx < IR_FAST_IDX_LIMIT {
            self.local_vars_fast.get(idx).copied().flatten()
        } else {
            self.local_vars_slow.get(&id).copied()
        }
    }

    #[inline]
    fn has_jp(&self, id: u64) -> bool {
        let idx = id as usize;
        if idx < IR_FAST_IDX_LIMIT {
            self.local_jps_fast.get(idx).copied().unwrap_or(false)
        } else {
            self.local_jps_slow.contains(&id)
        }
    }

    #[inline]
    fn check_var(&self, x: Ref<'_>) -> bool {
        raw_nat_u64(x).is_some_and(|id| self.get_var_type(id).is_some())
    }

    #[inline]
    fn check_obj_var(&self, x: Ref<'_>) -> bool {
        raw_nat_u64(x).and_then(|id| self.get_var_type(id)).is_some_and(ir_type_is_obj)
    }

    #[inline]
    fn check_arg(&self, a: Ref<'_>) -> bool {
        if a.is_scalar() {
            true
        } else if a.tag() == 0 {
            self.check_var(a.field(0))
        } else {
            false
        }
    }

    #[inline]
    fn check_args(&self, ys: Ref<'_>) -> bool {
        for i in 0..ys.array_size() {
            if !self.check_arg(ys.array_get(i)) {
                return false;
            }
        }
        true
    }

    fn get_decl_arity(&mut self, env_arity: &mut EnvArity<'_>, name: Ref<'_, Name>) -> R<Option<usize>> {
        let h = lean_rt::name::hash(name);
        if let Some(bucket) = self.local_decls.get(&h) {
            for &(k, arity) in bucket {
                if k.same(name) || lean_rt::name::eq(k, name) {
                    return Ok(Some(arity));
                }
            }
        }
        if let Some(bucket) = self.env_arity_cache.get(&h) {
            for (k, arity) in bucket {
                if k.borrow().same(name) || lean_rt::name::eq(k.borrow(), name) {
                    return Ok(*arity);
                }
            }
        }
        let Some(opt_arity) = env_arity(name)? else {
            return Ok(None);
        };
        self.env_arity_cache.entry(h).or_default().push((name.to_owned(), opt_arity));
        Ok(opt_arity)
    }

    fn check_expr(&mut self, env_arity: &mut EnvArity<'_>, ty: Ref<'a>, e: Ref<'a>) -> R<bool> {
        if e.is_scalar() {
            return Ok(false);
        }
        match e.tag() {
            0 => {
                let c = e.field(0);
                let ys = e.field(1);
                let (Some(cidx), Some(size), Some(usize_), Some(ssize)) = (
                    raw_nat_u64(c.field(1)),
                    raw_nat_u64(c.field(2)),
                    raw_nat_u64(c.field(3)),
                    raw_nat_u64(c.field(4)),
                ) else {
                    return Ok(false);
                };
                let is_ref = size > 0 || usize_ > 0 || ssize > 0;
                if cidx > IR_MAX_CTOR_TAG && is_ref {
                    return Ok(false);
                }
                if size > IR_MAX_CTOR_NUM_OBJS {
                    return Ok(false);
                }
                if ssize.saturating_add(usize_.saturating_mul(8)) > IR_MAX_CTOR_SCALARS_SIZE
                    || (usize_ > 0 && ssize.saturating_add(usize_.saturating_mul(64)) > IR_MAX_CTOR_SCALARS_SIZE)
                {
                    return Ok(false);
                }
                if is_ref {
                    return Ok(ir_type_is_obj(ty) && self.check_args(ys));
                }
                Ok(true)
            }
            1 => Ok(self.check_obj_var(e.field(1)) && ir_type_is_obj(ty)),
            2 => Ok(self.check_obj_var(e.field(0)) && self.check_args(e.field(2)) && ir_type_is_obj(ty)),
            3 => {
                let Some(idx) = raw_nat_u64(e.field(0)) else { return Ok(false); };
                let Some(x_id) = raw_nat_u64(e.field(1)) else { return Ok(false); };
                let Some(x_ty) = self.get_var_type(x_id) else { return Ok(false); };
                match ir_type_tag(x_ty) {
                    7 | 8 => Ok(ir_type_is_obj(ty)),
                    10 | 11 => {
                        let tys = x_ty.field(1);
                        let i = idx as usize;
                        Ok(i < tys.array_size() && ir_type_eq(tys.array_get(i), ty))
                    }
                    12 => Ok(true),
                    _ => Ok(false),
                }
            }
            4 => Ok(self.check_obj_var(e.field(1)) && ir_type_tag(ty) == 5),
            5 => Ok(self.check_obj_var(e.field(2)) && ir_type_is_scalar(ty)),
            6 => {
                let f = as_name(e.field(0))?;
                let ys = e.field(1);
                let Some(arity) = self.get_decl_arity(env_arity, f)? else { return Ok(false); };
                Ok(ys.array_size() == arity && self.check_args(ys))
            }
            7 => {
                let f = as_name(e.field(0))?;
                let ys = e.field(1);
                let Some(arity) = self.get_decl_arity(env_arity, f)? else { return Ok(false); };
                Ok(ys.array_size() < arity && self.check_args(ys) && ir_type_is_obj(ty))
            }
            8 => Ok(self.check_obj_var(e.field(0)) && self.check_args(e.field(1)) && ir_type_is_obj(ty)),
            9 => {
                if !ir_type_is_obj(ty) {
                    return Ok(false);
                }
                let Some(x_id) = raw_nat_u64(e.field(1)) else { return Ok(false); };
                let Some(x_ty) = self.get_var_type(x_id) else { return Ok(false); };
                Ok(ir_type_is_scalar(x_ty) && ir_type_eq(x_ty, e.field(0)))
            }
            10 => Ok(ir_type_is_scalar(ty) && self.check_obj_var(e.field(0))),
            11 => {
                let v = e.field(0);
                if !v.is_scalar() && v.tag() == 1 {
                    Ok(ir_type_is_obj(ty))
                } else {
                    Ok(true)
                }
            }
            12 => Ok(self.check_obj_var(e.field(0)) && ir_type_tag(ty) == 1),
            _ => Ok(false),
        }
    }

    fn bind_params(&mut self, ps: Ref<'a>) -> bool {
        for i in 0..ps.array_size() {
            let p = ps.array_get(i);
            let Some(id) = raw_nat_u64(p.field(0)) else { return false; };
            if !self.mark_var(id) {
                return false;
            }
            self.add_local_var(id, p.field(1));
        }
        true
    }

    fn check_fn_body(&mut self, env_arity: &mut EnvArity<'_>, mut body: Ref<'a>) -> R<bool> {
        let var_mark = self.var_trail.len();
        let jp_mark = self.jp_trail.len();
        let ok = loop {
            if body.is_scalar() {
                break body.unbox() == 12;
            }
            match body.tag() {
                0 => {
                    let Some(x_id) = raw_nat_u64(body.field(0)) else { break false; };
                    let t = body.field(1);
                    let v = body.field(2);
                    if !self.check_expr(env_arity, t, v)? {
                        break false;
                    }
                    if !self.mark_var(x_id) {
                        break false;
                    }
                    self.add_local_var(x_id, t);
                    body = body.field(3);
                }
                1 => {
                    let Some(j_id) = raw_nat_u64(body.field(0)) else { break false; };
                    if !self.mark_jp(j_id) {
                        break false;
                    }
                    let v_var_mark = self.var_trail.len();
                    let v_jp_mark = self.jp_trail.len();
                    let v_ok = self.bind_params(body.field(1)) && self.check_fn_body(env_arity, body.field(2))?;
                    self.unwind(v_var_mark, v_jp_mark);
                    if !v_ok {
                        break false;
                    }
                    self.add_local_jp(j_id);
                    body = body.field(3);
                }
                2 => {
                    if !self.check_var(body.field(0)) || !self.check_arg(body.field(2)) {
                        break false;
                    }
                    body = body.field(3);
                }
                3 => {
                    if !self.check_var(body.field(0)) {
                        break false;
                    }
                    body = body.field(2);
                }
                4 => {
                    if !self.check_var(body.field(0)) || !self.check_var(body.field(2)) {
                        break false;
                    }
                    body = body.field(3);
                }
                5 => {
                    if !self.check_var(body.field(0)) || !self.check_var(body.field(3)) {
                        break false;
                    }
                    body = body.field(5);
                }
                6 | 7 => {
                    if !self.check_var(body.field(0)) {
                        break false;
                    }
                    body = body.field(2);
                }
                8 => {
                    if !self.check_var(body.field(0)) {
                        break false;
                    }
                    body = body.field(1);
                }
                9 => {
                    if !self.check_var(body.field(1)) {
                        break false;
                    }
                    let alts = body.field(3);
                    let mut all_ok = true;
                    for i in 0..alts.array_size() {
                        let alt = alts.array_get(i);
                        let alt_body = if alt.tag() == 0 { alt.field(1) } else { alt.field(0) };
                        if !self.check_fn_body(env_arity, alt_body)? {
                            all_ok = false;
                            break;
                        }
                    }
                    break all_ok;
                }
                10 => break self.check_arg(body.field(0)),
                11 => {
                    let Some(j_id) = raw_nat_u64(body.field(0)) else { break false; };
                    break self.has_jp(j_id) && self.check_args(body.field(1));
                }
                _ => break false,
            }
        };
        self.unwind(var_mark, jp_mark);
        Ok(ok)
    }

    fn check_decl(&mut self, env_arity: &mut EnvArity<'_>, decl: Ref<'a>) -> R<bool> {
        self.reset_for_decl();
        let var_mark = self.var_trail.len();
        let jp_mark = self.jp_trail.len();
        let ok = if !self.bind_params(decl.field(1)) {
            false
        } else if decl.tag() == 0 {
            self.check_fn_body(env_arity, decl.field(3))?
        } else {
            true
        };
        self.unwind(var_mark, jp_mark);
        Ok(ok)
    }
}

fn ir_check_decl<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    if args.len() != 5 {
        return rt.fallback(args);
    }
    let Some(decls_raw) = rt.object_arg(args, 0) else { return rt.fallback(args); };
    let Some(decl_raw) = rt.object_arg(args, 1) else { return rt.fallback(args); };
    let Some(core_st_raw) = rt.object_arg(args, 3) else { return rt.fallback(args); };
    let env_obj = raw_st_ref_field0_owned(core_st_raw);
    let Ok(checked_env) = env::Env::of(env_obj.borrow()) else {
        return rt.fallback(args);
    };
    if !env::elaborates_natively(rt, checked_env) {
        return rt.fallback(args);
    }
    let mut checker = IrChecker::new(decls_raw)?;
    let env = env_obj.borrow();
    if !checker.check_decl(&mut |name| env::compiler::lookup_ir_decl_arity_in_env(rt, env, name), decl_raw)? {
        return rt.fallback(args);
    }
    Ok(Obj::ctor(0, [Obj::scalar(0)], 0).into_raw() as u64)
}

fn ir_check_decls<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    if args.len() != 4 {
        return rt.fallback(args);
    }
    let Some(decls_raw) = rt.object_arg(args, 0) else { return rt.fallback(args); };
    let Some(core_st_raw) = rt.object_arg(args, 2) else { return rt.fallback(args); };
    let env_obj = raw_st_ref_field0_owned(core_st_raw);
    let Ok(checked_env) = env::Env::of(env_obj.borrow()) else {
        return rt.fallback(args);
    };
    if !env::elaborates_natively(rt, checked_env) {
        return rt.fallback(args);
    }
    let mut checker = IrChecker::new(decls_raw)?;
    let env = env_obj.borrow();
    let mut env_arity = |name: Ref<'_, Name>| env::compiler::lookup_ir_decl_arity_in_env(rt, env, name);
    let mut checked = true;
    for i in 0..decls_raw.array_size() {
        if !checker.check_decl(&mut env_arity, decls_raw.array_get(i))? {
            checked = false;
            break;
        }
    }
    if !checked {
        return rt.fallback(args);
    }
    Ok(Obj::ctor(0, [Obj::scalar(0)], 0).into_raw() as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Compiler.LCNF.Decl.elimDeadBranches", lcnf_decl_elim_dead_branches::<C>, Own::Borrow);
    rt.over("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer", lcnf_infer_borrow::<C>, Own::Borrow);
    rt.over("Lean.IR.checkDecls", ir_check_decls::<C>, Own::Borrow);
    rt.over("Lean.IR.checkDecl", ir_check_decl::<C>, Own::Borrow);
}

#[cfg(test)]
mod ir_checker_tests {
    use super::*;

    // `Lean.IR` values as the runtime lays them out: an index (`VarId`, `JoinPointId`) is its `Nat`, `IRType`'s
    // constructors without fields are scalars, and every declaration here is named `[anonymous]`.
    const U8: usize = 1;
    const ERASED_ARG: usize = 1;

    fn index(i: usize) -> Obj {
        Obj::scalar(i)
    }
    fn array(items: Vec<Obj>) -> Obj {
        Obj::array(items.into_iter())
    }
    fn param(x: usize) -> Obj {
        Obj::ctor(0, [index(x), Obj::scalar(U8)], 1)
    }
    fn var(x: usize) -> Obj {
        Obj::ctor(0, [index(x)], 0)
    }
    /// `let x : u8 := n; b`
    fn vdecl(x: usize, n: usize, b: Obj) -> Obj {
        let lit = Obj::ctor(11, [Obj::ctor(0, [Obj::scalar(n)], 0)], 0);
        Obj::ctor(0, [index(x), Obj::scalar(U8), lit, b], 0)
    }
    /// `block_j (ps : u8) := v; b`
    fn jdecl(j: usize, ps: &[usize], v: Obj, b: Obj) -> Obj {
        Obj::ctor(1, [index(j), array(ps.iter().map(|&p| param(p)).collect()), v, b], 0)
    }
    fn ret(arg: Obj) -> Obj {
        Obj::ctor(10, [arg], 0)
    }
    fn jmp(j: usize, args: Vec<Obj>) -> Obj {
        Obj::ctor(11, [index(j), array(args)], 0)
    }
    /// `case x of` with a default alternative per body.
    fn case(x: usize, bodies: Vec<Obj>) -> Obj {
        let alts = bodies.into_iter().map(|b| Obj::ctor(1, [b], 0)).collect();
        Obj::ctor(9, [Obj::scalar(0), index(x), Obj::scalar(U8), array(alts)], 0)
    }
    fn fdecl(ps: &[usize], body: Obj) -> Obj {
        Obj::ctor(0, [Obj::scalar(0), array(ps.iter().map(|&p| param(p)).collect()), Obj::scalar(U8), body, Obj::scalar(0)], 0)
    }

    /// Whether the native check accepts `decl` without falling back to Lean's `checkDecl`.
    fn accepts(decl: Obj) -> bool {
        let decls = array(vec![decl.clone()]);
        let mut checker = IrChecker::new(decls.borrow()).unwrap();
        checker.check_decl(&mut |_| Ok(None), decl.borrow()).unwrap()
    }

    #[test]
    fn variables_and_join_points_number_apart() {
        // Lean's checker keeps variable and join point indices in separate sets (`foundVars`, `foundJPs`) and contexts
        // (`LocalContext.vars`, `.jps`): `x_1` and `block_1` are both fine.
        let body = vdecl(1, 0, jdecl(1, &[2], ret(var(2)), jmp(1, vec![var(1)])));
        assert!(accepts(fdecl(&[], body)));
        // A parameter is a variable: `block_1`'s parameter may reuse no variable index, a join point's may.
        assert!(accepts(fdecl(&[1], jdecl(1, &[2], ret(var(2)), jmp(1, vec![var(1)])))));
        assert!(!accepts(fdecl(&[1], jdecl(2, &[1], ret(var(1)), jmp(2, vec![var(1)])))));
    }

    #[test]
    fn a_variable_is_no_join_point_and_a_join_point_no_variable() {
        // `x_1` declares no `block_1`, and `block_1` no `x_1`.
        assert!(!accepts(fdecl(&[], vdecl(1, 0, jmp(1, vec![])))));
        assert!(!accepts(fdecl(&[], jdecl(1, &[], ret(Obj::scalar(ERASED_ARG)), ret(var(1))))));
    }

    #[test]
    fn indices_are_used_once_per_declaration_across_alternatives() {
        // `markVar`/`markJP` record every index of the declaration, across `case` alternatives.
        let twice = |b: fn(usize) -> Obj| fdecl(&[1], case(1, vec![b(0), b(1)]));
        assert!(!accepts(twice(|n| vdecl(2, n, ret(var(2))))));
        assert!(!accepts(twice(|_| jdecl(2, &[], ret(var(1)), jmp(2, vec![])))));
        assert!(accepts(fdecl(&[1], case(1, vec![vdecl(2, 0, ret(var(2))), vdecl(3, 1, ret(var(3)))]))));
    }

    #[test]
    fn scopes_end_with_their_bodies() {
        // A join point's parameter is not in scope after its declaration, nor a variable of one alternative in another.
        assert!(!accepts(fdecl(&[], jdecl(1, &[2], ret(var(2)), ret(var(2))))));
        assert!(!accepts(fdecl(&[1], case(1, vec![vdecl(2, 0, ret(var(2))), ret(var(2))]))));
        // A join point declared inside another's body is not in scope after it.
        let inner = jdecl(2, &[], ret(var(1)), jmp(2, vec![]));
        assert!(accepts(fdecl(&[1], jdecl(1, &[], inner.clone(), jmp(1, vec![])))));
        assert!(!accepts(fdecl(&[1], jdecl(1, &[], inner, jmp(2, vec![])))));
    }
}
