//! Native arithmetic for the binary `Nat` operations. An operation computes on numerals once its definition is
//! checked to satisfy a fixed set of equation schemas, from which its value on every pair of numerals follows by
//! induction (`ideas/kernel-soundness/native-equations.md`). A schema `Γ ⊢ lhs ≡ rhs : T` holds when `Π Γ, T` is a type,
//! `fun Γ => lhs` and `fun Γ => rhs` have that type and the two convert, all decided by this kernel's own inference
//! and conversion on closed terms, with native arithmetic off. The schemas are those of Lean 4.35's definitions: the
//! structural recursions, the fuel recursions of `Nat.div` and `Nat.mod`, and the `WellFounded.Nat.fix` recursions of
//! `Nat.gcd` and `Nat.bitwise`, through the structure `Decidable`.
//!
//! The constants a schema names besides the operation and the builtins (`nbe::Known`) are found among those its
//! definition reaches through definition bodies, by spelling: a helper operation, an auxiliary recursion, a
//! `Decidable` instance, a proof such as `Nat.div_rec_fuel_lemma` that the body applies. A spelling is only a hint:
//! what makes an operation native is that its schemas hold, whatever the constants are.
use crate::{
    env::{Environment, Kind, NameKey},
    nbe::{Engine, Known},
    synthetic::Context,
    term::*,
};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

pub(crate) use crate::verified_shift::shift_right;

/// The heartbeats the schemas of one operation may take. Lean 4.35's take a small fraction; the bound makes a
/// verdict on any definition a function of the definition alone.
const HEARTBEATS: u64 = 1 << 22;
/// The nesting depth of the engine that checks the schemas.
const DEPTH: u32 = 10_000;
/// The declarations an operation's definition may reach.
const CLOSURE: usize = 4096;

/// The binary `Nat` operations with a native implementation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Op {
    Add,
    Sub,
    Mul,
    Pow,
    Div,
    Mod,
    Gcd,
    Beq,
    Ble,
    Land,
    Lor,
    Xor,
    ShiftLeft,
    ShiftRight,
}

impl Op {
    /// The operation the declaration spelled `text` implements natively. The evaluator asks this of every constant
    /// applied to two arguments, so the `Nat.` prefix rejects most spellings first.
    pub(crate) fn of(text: &str) -> Option<Op> {
        if !text.as_bytes().starts_with(b"Nat.") {
            return None;
        }
        Some(match &text["Nat.".len()..] {
            "add" => Op::Add,
            "sub" => Op::Sub,
            "mul" => Op::Mul,
            "pow" => Op::Pow,
            "div" => Op::Div,
            "mod" => Op::Mod,
            "gcd" => Op::Gcd,
            "beq" => Op::Beq,
            "ble" => Op::Ble,
            "land" => Op::Land,
            "lor" => Op::Lor,
            "xor" => Op::Xor,
            "shiftLeft" => Op::ShiftLeft,
            "shiftRight" => Op::ShiftRight,
            _ => return None,
        })
    }

    /// Every operation.
    pub(crate) const ALL: [Op; 14] = [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Pow,
        Op::Div,
        Op::Mod,
        Op::Gcd,
        Op::Beq,
        Op::Ble,
        Op::Land,
        Op::Lor,
        Op::Xor,
        Op::ShiftLeft,
        Op::ShiftRight,
    ];

    /// The spelling of the declaration this operation is.
    pub(crate) fn spelling(self) -> &'static str {
        match self {
            Op::Add => "Nat.add",
            Op::Sub => "Nat.sub",
            Op::Mul => "Nat.mul",
            Op::Pow => "Nat.pow",
            Op::Div => "Nat.div",
            Op::Mod => "Nat.mod",
            Op::Gcd => "Nat.gcd",
            Op::Beq => "Nat.beq",
            Op::Ble => "Nat.ble",
            Op::Land => "Nat.land",
            Op::Lor => "Nat.lor",
            Op::Xor => "Nat.xor",
            Op::ShiftLeft => "Nat.shiftLeft",
            Op::ShiftRight => "Nat.shiftRight",
        }
    }

    /// The operations whose native values this one's schemas build on.
    fn dependencies(self) -> &'static [Op] {
        match self {
            Op::Add | Op::Sub | Op::Beq | Op::Ble => &[],
            Op::Mul => &[Op::Add],
            Op::Pow | Op::ShiftLeft => &[Op::Mul],
            Op::ShiftRight => &[Op::Div],
            Op::Div | Op::Mod => &[Op::Sub, Op::Ble],
            Op::Gcd => &[Op::Mod, Op::Beq],
            Op::Land | Op::Lor | Op::Xor => &[Op::Beq, Op::Mod, Op::Div, Op::Add],
        }
    }
}

/// Whether operation `n` computes natively in `env`, as a check in `context` resolves the builtins: the verdict
/// `verdicts` holds for it, or else the one its schemas give, which it records with those of the operations they
/// build on. The schemas are checked on terms appended to `t` and removed again. Only the owners of checks call it,
/// for the operation a check stopped at (`Engine::wanted`); no engine does.
pub(crate) fn authorized(
    t: &mut Terms,
    env: &Environment,
    context: &Context,
    verdicts: &mut FxHashMap<Name, bool>,
    n: Name,
) -> bool {
    if let Some(&verdict) = verdicts.get(&n) {
        return verdict;
    }
    let verdict = verify(t, env, context, verdicts, n);
    verdicts.insert(n, verdict);
    verdict
}

/// Record in `verdicts` the verdict of each of `operations` that has none yet, checked in `context`: for the checks
/// of inductive types, whose engines use only recorded verdicts (`nbe::Native::Recorded`), and for a frozen base.
pub(crate) fn record(t: &mut Terms, env: &Environment, context: &Context, verdicts: &mut FxHashMap<Name, bool>, operations: &[Name]) {
    let mut i = 0;
    while i < operations.len() {
        authorized(t, env, context, verdicts, operations[i]);
        i += 1;
    }
}

fn verify(t: &mut Terms, env: &Environment, context: &Context, verdicts: &mut FxHashMap<Name, bool>, n: Name) -> bool {
    #[cfg(test)]
    record_verification();
    let Some(op) = Op::of(&spelling(env, n)) else {
        return false;
    };
    let Some(decl) = env.decls().get(&n) else {
        return false;
    };
    if !decl.params.is_empty() || decl.unsafe_ || decl.partial || !matches!(decl.kind, Kind::Definition { .. }) {
        return false;
    }
    let Some(closure) = Closure::of(t, env, n) else {
        return false;
    };
    let dependencies = op.dependencies();
    let mut i = 0;
    while i < dependencies.len() {
        let dependency = dependencies[i];
        match closure.get(dependency.spelling()) {
            Some(d) => {
                if !authorized(t, env, context, verdicts, d) {
                    return false;
                }
            }
            None => return false,
        }
        i += 1;
    }
    let known = Known::new(env, context);
    let (Some(nat), Some(zero), Some(succ)) = (known.nat, known.nat_zero, known.nat_succ) else {
        return false;
    };
    let checkpoint = t.checkpoint();
    let unmasked = context.without_opaque();
    let engine = Engine::without_native(std::mem::take(t), env, &unmasked, HEARTBEATS, DEPTH);
    let mut verifier = Verifier { en: engine, next: 0, one: 0, nat, zero, succ, boolean: None };
    verifier.one = verifier.en.t.succ(0);
    verifier.boolean = boolean(env, &known);
    let verdict = verifier.op(op, n, env, &closure).is_some();
    *t = verifier.en.into_parts().0;
    t.rewind(checkpoint);
    verdict
}

/// `Bool`, `Bool.false` and `Bool.true`, when the builtins resolve both constructors of one type.
fn boolean(env: &Environment, known: &Known) -> Option<(Name, Name, Name)> {
    let (no, yes) = (known.bool_false?, known.bool_true?);
    let Kind::Constructor { induct, .. } = env.decls().get(&yes)?.kind else {
        return None;
    };
    let Kind::Constructor { induct: other, .. } = env.decls().get(&no)?.kind else {
        return None;
    };
    if induct != other {
        return None;
    }
    Some((induct, no, yes))
}

/// The spelling of `n` with the copy components `._leap_copy.k` of module views dropped (`Input::declaration_name`),
/// and the prefix `_private.M.0.` of a private name.
fn spelling(env: &Environment, mut n: Name) -> String {
    let keys = env.name_keys();
    let mut parts: Vec<(bool, String)> = Vec::new();
    loop {
        match &keys[n as usize] {
            NameKey::Root => break,
            NameKey::Str(p, s) => {
                parts.push((false, String::from(s.as_ref())));
                n = *p;
            }
            NameKey::Num(p, k) => {
                if let NameKey::Str(q, s) = &keys[*p as usize]
                    && s.as_ref() == crate::parse::COPY
                {
                    n = *q;
                } else {
                    parts.push((true, k.to_string()));
                    n = *p;
                }
            }
        }
    }
    let mut end = parts.len();
    if end > 0 && !parts[end - 1].0 && parts[end - 1].1 == "_private" {
        end -= 1;
        while end > 0 && !parts[end - 1].0 {
            end -= 1;
        }
        end = end.saturating_sub(1);
    }
    let mut text = String::new();
    while end > 0 {
        end -= 1;
        text.push_str(&parts[end].1);
        if end > 0 {
            text.push('.');
        }
    }
    text
}

/// The constants a declaration reaches through definition bodies, by spelling (`spelling`); a spelling two of them
/// share names none.
struct Closure {
    constants: FxHashMap<String, Option<Name>>,
}

impl Closure {
    /// The closure of `root`, or none past [`CLOSURE`] declarations.
    fn of(t: &Terms, env: &Environment, root: Name) -> Option<Closure> {
        let mut constants: FxHashMap<String, Option<Name>> = FxHashMap::default();
        let mut names: FxHashSet<Name> = FxHashSet::default();
        let mut exprs: FxHashSet<Expr> = FxHashSet::default();
        let mut todo = vec![root];
        let mut terms: Vec<Expr> = Vec::new();
        while let Some(n) = todo.pop() {
            if !names.insert(n) {
                continue;
            }
            if names.len() > CLOSURE {
                return None;
            }
            let text = spelling(env, n);
            if constants.contains_key(&text) {
                constants.insert(text, None);
            } else {
                constants.insert(text, Some(n));
            }
            let Some(decl) = env.decls().get(&n) else {
                continue;
            };
            let Kind::Definition { value, .. } = decl.kind else {
                continue;
            };
            terms.push(value);
            while let Some(e) = terms.pop() {
                if !exprs.insert(e) {
                    continue;
                }
                match t.view_node(e) {
                    crate::term::NodeView::Const(c, _) => todo.push(c),
                    crate::term::NodeView::App(a, b)
                    | crate::term::NodeView::Lam(a, b)
                    | crate::term::NodeView::Pi(a, b) => {
                        terms.push(a);
                        terms.push(b);
                    }
                    crate::term::NodeView::Let(a, b, c) => {
                        terms.push(a);
                        terms.push(b);
                        terms.push(c);
                    }
                    crate::term::NodeView::Proj(s, _, a) => {
                        todo.push(s);
                        terms.push(a);
                    }
                    _ => {}
                }
            }
        }
        Some(Closure { constants })
    }

    fn get(&self, text: &str) -> Option<Name> {
        match self.constants.get(text) {
            Some(&Some(n)) => Some(n),
            _ => None,
        }
    }
}

/// `Some(())` exactly when `b`.
fn yes(b: bool) -> Option<()> {
    if b { Some(()) } else { None }
}

/// The value of `f` on `false` and `true`, by `v = 2 * a + b`, for a bitwise operation.
fn table(op: Op) -> [bool; 4] {
    match op {
        Op::Land => [false, false, false, true],
        Op::Lor => [false, true, true, true],
        _ => [false, true, true, false],
    }
}

/// The constants of the decidability schemas.
#[derive(Clone, Copy)]
struct Logic {
    dite: Name,
    decidable: Name,
    intro: Name,
    false_: Name,
    reflects: Name,
    reflects_decide: Name,
}

/// The constants of a fuel recursion's schemas: `Nat.le`, `Nat.decLe`, `Nat.sub`, `Nat.lt_succ_self` and
/// `Nat.div_rec_fuel_lemma`.
#[derive(Clone, Copy)]
struct Fuel {
    le: Name,
    dec_le: Name,
    sub: Name,
    lt_succ_self: Name,
    lemma: Name,
}

/// A fuel recursion `go y hy fuel x h`, entered by `entry x y`, whose step wraps the recursive result in `succ`
/// (`Nat.div`) or nothing (`Nat.modCore`) and whose base case is `0` or `x`.
#[derive(Clone, Copy)]
struct Recursion {
    go: Name,
    entry: Name,
    division: bool,
}

/// The constants of the `WellFounded.Nat.fix` schemas over `(_ : Nat) ×' Nat`.
#[derive(Clone, Copy)]
struct Fix {
    sigma: Name,
    mk: Name,
    cases: Name,
    go: Name,
    eager: Name,
    /// `WellFounded.Nat.fix._proof_1`, the proof `fix.go` gives a recursive call.
    descent: Name,
    eq: Name,
    dec_eq_nat: Name,
    dec_eq_bool: Name,
    beq: Name,
}

/// The constants of `Nat.gcd`'s step: `Nat.mod` and the proof its recursive call passes.
#[derive(Clone, Copy)]
struct Euclid {
    l: Logic,
    f: Fuel,
    x: Fix,
    modulo: Name,
    proof: Name,
}

/// The constants of `Nat.bitwise`'s step.
#[derive(Clone, Copy)]
struct Bits {
    l: Logic,
    f: Fuel,
    x: Fix,
    modulo: Name,
    div: Name,
    add: Name,
    decide: Name,
    proof: Name,
    proof_takes_m: bool,
}

/// A decidable relation on `Nat`: `≤`, or `=`.
#[derive(Clone, Copy)]
enum Relation {
    Le(Fuel),
    Eq(Fix),
}

/// Checks schemas on an engine with native arithmetic off. Schema terms name the variables of their context, and
/// those of their own binders, by placeholder locals (`Node::Free`) that become bound variables where they are bound.
struct Verifier<'a> {
    en: Engine<'a>,
    /// The next placeholder.
    next: u32,
    /// The universe level `1`.
    one: Level,
    nat: Name,
    zero: Name,
    succ: Name,
    /// `Bool`, `Bool.false` and `Bool.true`.
    boolean: Option<(Name, Name, Name)>,
}

impl Verifier<'_> {
    // ------------------------------------------------------------ terms

    /// A new placeholder and its term.
    fn hole(&mut self) -> (u32, Expr) {
        let p = self.next;
        self.next += 1;
        (p, self.en.t.node(Node::Free(p)))
    }
    fn c(&mut self, n: Name) -> Expr {
        self.en.t.constant(n, &[])
    }
    /// Constant `n` at `k` universe arguments `1`.
    fn c1(&mut self, n: Name, k: usize) -> Expr {
        let levels = vec![self.one; k];
        self.en.t.constant(n, &levels)
    }
    fn app(&mut self, f: Expr, args: &[Expr]) -> Expr {
        self.en.t.apps(f, args)
    }
    fn app2(&mut self, f: Name, a: Expr, b: Expr) -> Expr {
        let f = self.c(f);
        self.app(f, &[a, b])
    }
    fn nat(&mut self) -> Expr {
        self.c(self.nat)
    }
    fn zero(&mut self) -> Expr {
        self.c(self.zero)
    }
    fn succ(&mut self, e: Expr) -> Expr {
        let s = self.c(self.succ);
        self.app(s, &[e])
    }
    fn lit(&mut self, k: u32) -> Expr {
        self.en.t.node(Node::Nat(Arc::new(BigUint::from(k))))
    }
    fn prop(&mut self) -> Expr {
        self.en.t.node(Node::Sort(0))
    }
    fn bool_type(&self) -> Option<Name> {
        match self.boolean {
            Some((b, _, _)) => Some(b),
            None => None,
        }
    }
    fn bool_lit(&mut self, v: bool) -> Option<Expr> {
        let (_, no, yes) = self.boolean?;
        Some(self.c(if v { yes } else { no }))
    }
    /// `dom → body`, for `body` without loose bound variables.
    fn arrow(&mut self, dom: Expr, body: Expr) -> Expr {
        self.en.t.node(Node::Pi(dom, body))
    }
    /// `fun _ : dom => body`, for `body` without loose bound variables.
    fn konst(&mut self, dom: Expr, body: Expr) -> Expr {
        self.en.t.node(Node::Lam(dom, body))
    }
    /// `fun p : dom => body`.
    fn lam(&mut self, p: u32, dom: Expr, body: Expr) -> Expr {
        let body = self.en.t.abstract_free(body, p, 0);
        self.en.t.node(Node::Lam(dom, body))
    }
    /// `(p : dom) → body`.
    fn pi(&mut self, p: u32, dom: Expr, body: Expr) -> Expr {
        let body = self.en.t.abstract_free(body, p, 0);
        self.en.t.node(Node::Pi(dom, body))
    }

    // ------------------------------------------------------------ checks

    /// `ctx ⊢ lhs ≡ rhs : ty`: `Π ctx, ty` is a type, `fun ctx => lhs` and `fun ctx => rhs` have it and convert.
    fn holds(&mut self, ctx: &[(u32, Expr)], ty: Expr, lhs: Expr, rhs: Expr) -> Option<()> {
        let (mut pi, mut l, mut r) = (ty, lhs, rhs);
        let mut i = ctx.len();
        while i > 0 {
            i -= 1;
            let (p, dom) = ctx[i];
            pi = self.pi(p, dom, pi);
            l = self.lam(p, dom, l);
            r = self.lam(p, dom, r);
        }
        self.en.check_decl_type(pi).ok()?;
        yes(self.en.check_decl_value(l, pi).ok()?)?;
        if r != l {
            yes(self.en.check_decl_value(r, pi).ok()?)?;
            let a = self.en.eval_term(l).ok()?;
            let b = self.en.eval_term(r).ok()?;
            yes(self.en.types_agree(a, b).ok()?)?;
        }
        Some(())
    }
    /// `ctx ⊢ e : ty`.
    fn typed(&mut self, ctx: &[(u32, Expr)], ty: Expr, e: Expr) -> Option<()> {
        self.holds(ctx, ty, e, e)
    }
    /// `(x y : Nat) ⊢ f x y : ty`.
    fn congruence(&mut self, f: Name, ty: Expr) -> Option<()> {
        let nat = self.nat();
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let e = self.app2(f, x, y);
        self.typed(&[(px, nat), (py, nat)], ty, e)
    }
    /// `(x : Nat) ⊢ op x 0 ≡ rhs x : Nat`, for `rhs` the variable or a numeral.
    fn base(&mut self, op: Name, rhs: Option<u32>) -> Option<()> {
        let nat = self.nat();
        let (px, x) = self.hole();
        let zero = self.zero();
        let lhs = self.app2(op, x, zero);
        let rhs = match rhs {
            Some(k) => self.lit(k),
            None => x,
        };
        self.holds(&[(px, nat)], nat, lhs, rhs)
    }

    // ------------------------------------------------------------ operations

    fn op(&mut self, op: Op, n: Name, env: &Environment, c: &Closure) -> Option<()> {
        match op {
            Op::Add => self.add(n),
            Op::Sub => self.sub(n, c),
            Op::Mul => self.power(n, c.get("Nat.add")?, 0),
            Op::Pow => self.power(n, c.get("Nat.mul")?, 1),
            Op::Beq => self.beq(n),
            Op::Ble => self.ble(n),
            Op::ShiftLeft => self.shift_left(n, c.get("Nat.mul")?),
            Op::ShiftRight => self.shift_right(n, c.get("Nat.div")?),
            Op::Div => {
                let recursion = Recursion { go: c.get("Nat.div.go")?, entry: n, division: true };
                self.fuel_recursion(c, recursion)
            }
            Op::Mod => self.modulo(n, c),
            Op::Gcd => self.gcd(n, env, c),
            Op::Land | Op::Lor | Op::Xor => self.bitwise(n, env, c, table(op)),
        }
    }

    /// `x + 0 ≡ x` and `x + succ y ≡ succ (x + y)`.
    fn add(&mut self, add: Name) -> Option<()> {
        let nat = self.nat();
        self.base(add, None)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app2(add, x, sy);
        let xy = self.app2(add, x, y);
        let rhs = self.succ(xy);
        self.holds(&[(px, nat), (py, nat)], nat, lhs, rhs)?;
        self.congruence(add, nat)?;
        let (px, x) = self.hole();
        let sx = self.succ(x);
        self.typed(&[(px, nat)], nat, sx)
    }

    /// `x - 0 ≡ x` and `x - succ y ≡ pred (x - y)`, with `pred 0 ≡ 0` and `pred (succ y) ≡ y`.
    fn sub(&mut self, sub: Name, c: &Closure) -> Option<()> {
        let pred = c.get("Nat.pred")?;
        let nat = self.nat();
        let zero = self.zero();
        let p = self.c(pred);
        let lhs = self.app(p, &[zero]);
        self.holds(&[], nat, lhs, zero)?;
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app(p, &[sy]);
        self.holds(&[(py, nat)], nat, lhs, y)?;
        let (px, x) = self.hole();
        let e = self.app(p, &[x]);
        self.typed(&[(px, nat)], nat, e)?;
        self.base(sub, None)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app2(sub, x, sy);
        let xy = self.app2(sub, x, y);
        let rhs = self.app(p, &[xy]);
        self.holds(&[(px, nat), (py, nat)], nat, lhs, rhs)?;
        self.congruence(sub, nat)
    }

    /// `x ∘ 0 ≡ unit` and `x ∘ succ y ≡ step (x ∘ y) x`: multiplication over `add` with unit `0`, power over `mul`
    /// with unit `1`.
    fn power(&mut self, op: Name, step: Name, unit: u32) -> Option<()> {
        let nat = self.nat();
        self.base(op, Some(unit))?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app2(op, x, sy);
        let xy = self.app2(op, x, y);
        let rhs = self.app2(step, xy, x);
        self.holds(&[(px, nat), (py, nat)], nat, lhs, rhs)?;
        self.congruence(op, nat)?;
        self.congruence(step, nat)
    }

    /// `x <<< 0 ≡ x` and `x <<< succ y ≡ (2 * x) <<< y`.
    fn shift_left(&mut self, shl: Name, mul: Name) -> Option<()> {
        let nat = self.nat();
        self.base(shl, None)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app2(shl, x, sy);
        let two = self.lit(2);
        let double = self.app2(mul, two, x);
        let rhs = self.app2(shl, double, y);
        self.holds(&[(px, nat), (py, nat)], nat, lhs, rhs)?;
        self.congruence(shl, nat)
    }

    /// `x >>> 0 ≡ x` and `x >>> succ y ≡ (x >>> y) / 2`.
    fn shift_right(&mut self, shr: Name, div: Name) -> Option<()> {
        let nat = self.nat();
        self.base(shr, None)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app2(shr, x, sy);
        let xy = self.app2(shr, x, y);
        let two = self.lit(2);
        let rhs = self.app2(div, xy, two);
        self.holds(&[(px, nat), (py, nat)], nat, lhs, rhs)?;
        self.congruence(shr, nat)?;
        self.congruence(div, nat)
    }

    /// `beq 0 0 ≡ true`, `beq 0 (succ y) ≡ false`, `beq (succ x) 0 ≡ false`, `beq (succ x) (succ y) ≡ beq x y`.
    fn beq(&mut self, beq: Name) -> Option<()> {
        let nat = self.nat();
        let b = self.bool_type()?;
        let b = self.c(b);
        let (yes_, no) = (self.bool_lit(true)?, self.bool_lit(false)?);
        let zero = self.zero();
        let lhs = self.app2(beq, zero, zero);
        self.holds(&[], b, lhs, yes_)?;
        let (py, y) = self.hole();
        let sy = self.succ(y);
        let lhs = self.app2(beq, zero, sy);
        self.holds(&[(py, nat)], b, lhs, no)?;
        let (px, x) = self.hole();
        let sx = self.succ(x);
        let lhs = self.app2(beq, sx, zero);
        self.holds(&[(px, nat)], b, lhs, no)?;
        self.succ_succ(beq, b)?;
        self.congruence(beq, b)
    }

    /// `ble 0 y ≡ true`, `ble (succ x) 0 ≡ false`, `ble (succ x) (succ y) ≡ ble x y`.
    fn ble(&mut self, ble: Name) -> Option<()> {
        let nat = self.nat();
        let b = self.bool_type()?;
        let b = self.c(b);
        let (yes_, no) = (self.bool_lit(true)?, self.bool_lit(false)?);
        let zero = self.zero();
        let (py, y) = self.hole();
        let lhs = self.app2(ble, zero, y);
        self.holds(&[(py, nat)], b, lhs, yes_)?;
        let (px, x) = self.hole();
        let sx = self.succ(x);
        let lhs = self.app2(ble, sx, zero);
        self.holds(&[(px, nat)], b, lhs, no)?;
        self.succ_succ(ble, b)?;
        self.congruence(ble, b)
    }

    /// `(x y : Nat) ⊢ op (succ x) (succ y) ≡ op x y : ty`.
    fn succ_succ(&mut self, op: Name, ty: Expr) -> Option<()> {
        let nat = self.nat();
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let sx = self.succ(x);
        let sy = self.succ(y);
        let lhs = self.app2(op, sx, sy);
        let rhs = self.app2(op, x, y);
        self.holds(&[(px, nat), (py, nat)], ty, lhs, rhs)
    }

    // ------------------------------------------------------------ decidability

    fn logic(&self, c: &Closure) -> Option<Logic> {
        Some(Logic {
            dite: c.get("dite")?,
            decidable: c.get("Decidable")?,
            intro: c.get("Decidable.intro")?,
            false_: c.get("False")?,
            reflects: c.get("Bool.Reflects")?,
            reflects_decide: c.get("Decidable.reflects_decide")?,
        })
    }
    fn not(&mut self, l: Logic, p: Expr) -> Expr {
        let f = self.c(l.false_);
        self.arrow(p, f)
    }
    fn decidable(&mut self, l: Logic, p: Expr) -> Expr {
        let d = self.c(l.decidable);
        self.app(d, &[p])
    }
    /// `dite (α := Nat) p d t e`.
    fn dite(&mut self, l: Logic, p: Expr, d: Expr, t: Expr, e: Expr) -> Expr {
        let f = self.c1(l.dite, 1);
        let nat = self.nat();
        self.app(f, &[nat, p, d, t, e])
    }
    /// `dite p d (fun _ => x) (fun _ => y)`, for `x` and `y` without loose bound variables.
    fn cdite(&mut self, l: Logic, p: Expr, d: Expr, x: Expr, y: Expr) -> Expr {
        let t = self.konst(p, x);
        let np = self.not(l, p);
        let e = self.konst(np, y);
        self.dite(l, p, d, t, e)
    }
    fn intro(&mut self, l: Logic, p: Expr, b: Expr, r: Expr) -> Expr {
        let f = self.c(l.intro);
        self.app(f, &[p, b, r])
    }
    fn reflects(&mut self, l: Logic, b: Expr, p: Expr) -> Expr {
        self.app2(l.reflects, b, p)
    }
    fn reflects_decide(&mut self, l: Logic, p: Expr, d: Expr) -> Expr {
        self.app2(l.reflects_decide, p, d)
    }

    /// `dite` at `Nat` reduces by the boolean of a structure `Decidable`.
    fn dite_schemas(&mut self, l: Logic) -> Option<()> {
        let nat = self.nat();
        let prop = self.prop();
        let b = self.bool_type()?;
        let b = self.c(b);
        // (P : Prop) (d : Decidable P) (t : P → Nat) (e : ¬P → Nat) ⊢ dite P d t e : Nat
        let (pp, p) = self.hole();
        let (pd, d) = self.hole();
        let (pt, t) = self.hole();
        let (pe, e) = self.hole();
        let dp = self.decidable(l, p);
        let tt = self.arrow(p, nat);
        let np = self.not(l, p);
        let et = self.arrow(np, nat);
        let x = self.dite(l, p, d, t, e);
        self.typed(&[(pp, prop), (pd, dp), (pt, tt), (pe, et)], nat, x)?;
        // (P : Prop) (β : Bool) (r : Reflects β P) (t) (e) ⊢ dite P (intro P β r) t e : Nat
        let (pp, p) = self.hole();
        let (pb, beta) = self.hole();
        let (pr, r) = self.hole();
        let (pt, t) = self.hole();
        let (pe, e) = self.hole();
        let rt = self.reflects(l, beta, p);
        let tt = self.arrow(p, nat);
        let np = self.not(l, p);
        let et = self.arrow(np, nat);
        let d = self.intro(l, p, beta, r);
        let x = self.dite(l, p, d, t, e);
        self.typed(&[(pp, prop), (pb, b), (pr, rt), (pt, tt), (pe, et)], nat, x)?;
        // (P : Prop) (β : Bool) ⊢ Reflects β P : Prop
        let (pp, p) = self.hole();
        let (pb, beta) = self.hole();
        let x = self.reflects(l, beta, p);
        self.typed(&[(pp, prop), (pb, b)], prop, x)?;
        let mut i = 0;
        while i < 2 {
            let v = i == 1;
            let lit = self.bool_lit(v)?;
            // (P : Prop) (r : Reflects v P) (t) (e) ⊢ dite P (intro P v r) t e ≡ (if v then t else e) r : Nat
            let (pp, p) = self.hole();
            let (pr, r) = self.hole();
            let (pt, t) = self.hole();
            let (pe, e) = self.hole();
            let rt = self.reflects(l, lit, p);
            let tt = self.arrow(p, nat);
            let np = self.not(l, p);
            let et = self.arrow(np, nat);
            let d = self.intro(l, p, lit, r);
            let lhs = self.dite(l, p, d, t, e);
            let rhs = self.app(if v { t } else { e }, &[r]);
            self.holds(&[(pp, prop), (pr, rt), (pt, tt), (pe, et)], nat, lhs, rhs)?;
            // (P : Prop) ⊢ Reflects v P ≡ (if v then P else ¬P) : Prop
            let (pp, p) = self.hole();
            let lhs = self.reflects(l, lit, p);
            let rhs = if v { p } else { self.not(l, p) };
            self.holds(&[(pp, prop)], prop, lhs, rhs)?;
            i += 1;
        }
        Some(())
    }

    /// `decide` of `p x y` by instance `d x y` is `Decidable.intro` of `op x y`, for `(x y : α)`: `≤` by `Nat.decLe`
    /// and `Nat.ble`, or `=` by `instDecidableEqNat` and `Nat.beq`. The variables are `y` then `x`.
    fn decides(&mut self, l: Logic, rel: Relation, d: Name, op: Name) -> Option<()> {
        let nat = self.nat();
        let prop = self.prop();
        let (py, y) = self.hole();
        let (px, x) = self.hole();
        let e = self.relation(rel, y, x);
        self.typed(&[(py, nat), (px, nat)], prop, e)?;
        let (py, y) = self.hole();
        let (px, x) = self.hole();
        let prop_yx = self.relation(rel, y, x);
        let dyx = self.app2(d, y, x);
        let b = self.app2(op, y, x);
        let r = self.reflects_decide(l, prop_yx, dyx);
        let rhs = self.intro(l, prop_yx, b, r);
        let ty = self.decidable(l, prop_yx);
        self.holds(&[(py, nat), (px, nat)], ty, dyx, rhs)?;
        let (py, y) = self.hole();
        let (px, x) = self.hole();
        let prop_yx = self.relation(rel, y, x);
        let dyx = self.app2(d, y, x);
        let b = self.app2(op, y, x);
        let r = self.reflects_decide(l, prop_yx, dyx);
        let ty = self.reflects(l, b, prop_yx);
        self.typed(&[(py, nat), (px, nat)], ty, r)
    }

    fn relation(&mut self, rel: Relation, a: Expr, b: Expr) -> Expr {
        match rel {
            Relation::Le(f) => self.le(f, a, b),
            Relation::Eq(x) => self.eq_nat(x, a, b),
        }
    }

    /// `x = y` at `α`.
    fn eq(&mut self, eq: Name, alpha: Expr, x: Expr, y: Expr) -> Expr {
        let f = self.c1(eq, 1);
        self.app(f, &[alpha, x, y])
    }

    /// `instDecidableEqBool β γ` is `Decidable.intro` of `β == γ`, for each pair of literals.
    fn decides_bool(&mut self, l: Logic, eq: Name, dec_eq_bool: Name) -> Option<()> {
        let prop = self.prop();
        let b = self.bool_type()?;
        let b = self.c(b);
        let mut i = 0;
        while i < 4 {
            let (u, v) = (i >= 2, i % 2 == 1);
            let (lu, lv, lw) = (self.bool_lit(u)?, self.bool_lit(v)?, self.bool_lit(u == v)?);
            let p = self.eq(eq, b, lu, lv);
            self.typed(&[], prop, p)?;
            let d = self.app2(dec_eq_bool, lu, lv);
            let r = self.reflects_decide(l, p, d);
            let rhs = self.intro(l, p, lw, r);
            let ty = self.decidable(l, p);
            self.holds(&[], ty, d, rhs)?;
            let ty = self.reflects(l, lw, p);
            self.typed(&[], ty, r)?;
            i += 1;
        }
        let mut i = 0;
        while i < 2 {
            let lit = self.bool_lit(i == 1)?;
            self.typed(&[], b, lit)?;
            i += 1;
        }
        Some(())
    }

    // ------------------------------------------------------------ fuel recursion

    fn fuel(&self, c: &Closure) -> Option<Fuel> {
        Some(Fuel {
            le: c.get("Nat.le")?,
            dec_le: c.get("Nat.decLe")?,
            sub: c.get("Nat.sub")?,
            lt_succ_self: c.get("Nat.lt_succ_self")?,
            lemma: c.get("Nat.div_rec_fuel_lemma")?,
        })
    }
    fn le(&mut self, f: Fuel, a: Expr, b: Expr) -> Expr {
        self.app2(f.le, a, b)
    }
    /// `a < b` as `succ a ≤ b`.
    fn lt(&mut self, f: Fuel, a: Expr, b: Expr) -> Expr {
        let sa = self.succ(a);
        self.le(f, sa, b)
    }
    fn lt_succ_self(&mut self, f: Fuel, x: Expr) -> Expr {
        let c = self.c(f.lt_succ_self);
        self.app(c, &[x])
    }
    fn fuel_lemma(&mut self, f: Fuel, args: [Expr; 6]) -> Expr {
        let c = self.c(f.lemma);
        self.app(c, &args)
    }

    /// The schemas of `<`, `Nat.lt_succ_self` and `Nat.div_rec_fuel_lemma` every fuel recursion uses.
    fn fuel_schemas(&mut self, f: Fuel) -> Option<()> {
        let nat = self.nat();
        let prop = self.prop();
        // (x fuel : Nat) ⊢ succ x ≤ fuel : Prop
        let (px, x) = self.hole();
        let (pf, fuel) = self.hole();
        let e = self.lt(f, x, fuel);
        self.typed(&[(px, nat), (pf, nat)], prop, e)?;
        // (x : Nat) ⊢ Nat.lt_succ_self x : succ x ≤ succ x
        let (px, x) = self.hole();
        let e = self.lt_succ_self(f, x);
        let sx = self.succ(x);
        let ty = self.le(f, sx, sx);
        self.typed(&[(px, nat)], ty, e)?;
        // (y) (hy : 1 ≤ y) (fuel) (x) (h : succ x ≤ succ fuel) (hle : y ≤ x) ⊢
        //   Nat.div_rec_fuel_lemma x y fuel hy hle h : succ (x - y) ≤ fuel
        let (py, y) = self.hole();
        let (phy, hy) = self.hole();
        let (pf, fuel) = self.hole();
        let (px, x) = self.hole();
        let (ph, h) = self.hole();
        let (phle, hle) = self.hole();
        let one = self.lit(1);
        let hy_ty = self.le(f, one, y);
        let sf = self.succ(fuel);
        let h_ty = self.lt(f, x, sf);
        let hle_ty = self.le(f, y, x);
        let e = self.fuel_lemma(f, [x, y, fuel, hy, hle, h]);
        let xy = self.app2(f.sub, x, y);
        let ty = self.lt(f, xy, fuel);
        self.typed(&[(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty), (phle, hle_ty)], ty, e)
    }

    /// `≤` is decided by `Nat.decLe`, whose boolean is `Nat.ble`.
    fn decides_le(&mut self, l: Logic, f: Fuel, c: &Closure) -> Option<()> {
        let ble = c.get("Nat.ble")?;
        self.decides(l, Relation::Le(f), f.dec_le, ble)?;
        self.dite_schemas(l)
    }

    fn go(&mut self, r: Recursion, args: [Expr; 5]) -> Expr {
        let c = self.c(r.go);
        self.app(c, &args)
    }
    fn step(&mut self, r: Recursion, e: Expr) -> Expr {
        if r.division { self.succ(e) } else { e }
    }
    fn base_case(&mut self, r: Recursion, x: Expr) -> Expr {
        if r.division { self.zero() } else { x }
    }

    /// `fun p : 1 ≤ y => go y p (succ x) x (Nat.lt_succ_self x)`, the entry's call.
    fn on_positive(&mut self, f: Fuel, r: Recursion, x: Expr, y: Expr) -> Expr {
        let one = self.lit(1);
        let (pp, p) = self.hole();
        let dom = self.le(f, one, y);
        let sx = self.succ(x);
        let lt = self.lt_succ_self(f, x);
        let body = self.go(r, [y, p, sx, x, lt]);
        self.lam(pp, dom, body)
    }
    /// `fun _ : ¬(1 ≤ y) => base x`, the entry's base case.
    fn on_zero(&mut self, f: Fuel, l: Logic, r: Recursion, x: Expr, y: Expr) -> Expr {
        let one = self.lit(1);
        let dom = self.le(f, one, y);
        let dom = self.not(l, dom);
        let body = self.base_case(r, x);
        self.konst(dom, body)
    }
    /// `fun p : y ≤ x => step (go y hy fuel (x - y) (lemma x y fuel hy p h))`, a step's recursive call.
    fn on_fits(&mut self, f: Fuel, r: Recursion, args: [Expr; 5]) -> Expr {
        let [y, hy, fuel, x, h] = args;
        let (pp, p) = self.hole();
        let dom = self.le(f, y, x);
        let xy = self.app2(f.sub, x, y);
        let lemma = self.fuel_lemma(f, [x, y, fuel, hy, p, h]);
        let call = self.go(r, [y, hy, fuel, xy, lemma]);
        let body = self.step(r, call);
        self.lam(pp, dom, body)
    }
    /// `fun _ : ¬(y ≤ x) => base x`, a step's base case.
    fn on_short(&mut self, f: Fuel, l: Logic, r: Recursion, y: Expr, x: Expr) -> Expr {
        let dom = self.le(f, y, x);
        let dom = self.not(l, dom);
        let body = self.base_case(r, x);
        self.konst(dom, body)
    }
    /// The context `(y : Nat) (hy : 1 ≤ y) (fuel : Nat) (x : Nat) (h : succ x ≤ succ fuel)` of a step, and its
    /// variables.
    fn fuel_context(&mut self, f: Fuel) -> ([(u32, Expr); 5], [Expr; 5]) {
        let nat = self.nat();
        let one = self.lit(1);
        let (py, y) = self.hole();
        let (phy, hy) = self.hole();
        let (pf, fuel) = self.hole();
        let (px, x) = self.hole();
        let (ph, h) = self.hole();
        let hy_ty = self.le(f, one, y);
        let sf = self.succ(fuel);
        let h_ty = self.lt(f, x, sf);
        ([(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)], [y, hy, fuel, x, h])
    }

    /// The entry tests `1 ≤ y` and starts `go` with fuel `succ x`.
    fn fuel_entry_schemas(&mut self, f: Fuel, l: Logic, r: Recursion) -> Option<()> {
        let nat = self.nat();
        let one = self.lit(1);
        // (x y) ⊢ entry x y ≡ dite (1 ≤ y) (Nat.decLe 1 y) (onPositive x y) (onZero x y) : Nat
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let lhs = self.app2(r.entry, x, y);
        let p = self.le(f, one, y);
        let d = self.app2(f.dec_le, one, y);
        let t = self.on_positive(f, r, x, y);
        let e = self.on_zero(f, l, r, x, y);
        let rhs = self.dite(l, p, d, t, e);
        self.holds(&[(px, nat), (py, nat)], nat, lhs, rhs)?;
        // (x y) ⊢ onPositive x y : 1 ≤ y → Nat, onZero x y : ¬(1 ≤ y) → Nat
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let t = self.on_positive(f, r, x, y);
        let p = self.le(f, one, y);
        let ty = self.arrow(p, nat);
        self.typed(&[(px, nat), (py, nat)], ty, t)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let e = self.on_zero(f, l, r, x, y);
        let p = self.le(f, one, y);
        let np = self.not(l, p);
        let ty = self.arrow(np, nat);
        self.typed(&[(px, nat), (py, nat)], ty, e)?;
        Some(())
    }

    /// The entry's branches applied to a proof.
    fn fuel_entry_branch_schemas(&mut self, f: Fuel, l: Logic, r: Recursion) -> Option<()> {
        let nat = self.nat();
        let one = self.lit(1);
        // (x y) (p : 1 ≤ y) ⊢ onPositive x y p ≡ go y p (succ x) x (Nat.lt_succ_self x) : Nat
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let (pp, p) = self.hole();
        let t = self.on_positive(f, r, x, y);
        let lhs = self.app(t, &[p]);
        let sx = self.succ(x);
        let lt = self.lt_succ_self(f, x);
        let rhs = self.go(r, [y, p, sx, x, lt]);
        let p_ty = self.le(f, one, y);
        self.holds(&[(px, nat), (py, nat), (pp, p_ty)], nat, lhs, rhs)?;
        // (x y) (p : ¬(1 ≤ y)) ⊢ onZero x y p ≡ base x : Nat
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let (pp, p) = self.hole();
        let e = self.on_zero(f, l, r, x, y);
        let lhs = self.app(e, &[p]);
        let rhs = self.base_case(r, x);
        let p_ty = self.le(f, one, y);
        let p_ty = self.not(l, p_ty);
        self.holds(&[(px, nat), (py, nat), (pp, p_ty)], nat, lhs, rhs)?;
        Some(())
    }

    /// A step tests `y ≤ x` and recurs on `x - y`.
    fn fuel_step_schemas(&mut self, f: Fuel, l: Logic, r: Recursion) -> Option<()> {
        let nat = self.nat();
        // ⊢ go y hy (succ fuel) x h ≡ dite (y ≤ x) (Nat.decLe y x) (onFits …) (onShort y x) : Nat
        let (ctx, [y, hy, fuel, x, h]) = self.fuel_context(f);
        let sf = self.succ(fuel);
        let lhs = self.go(r, [y, hy, sf, x, h]);
        let p = self.le(f, y, x);
        let d = self.app2(f.dec_le, y, x);
        let t = self.on_fits(f, r, [y, hy, fuel, x, h]);
        let e = self.on_short(f, l, r, y, x);
        let rhs = self.dite(l, p, d, t, e);
        self.holds(&ctx, nat, lhs, rhs)?;
        // ⊢ onFits … : y ≤ x → Nat
        let (ctx, args) = self.fuel_context(f);
        let t = self.on_fits(f, r, args);
        let p = self.le(f, args[0], args[3]);
        let ty = self.arrow(p, nat);
        self.typed(&ctx, ty, t)?;
        // (y x) ⊢ onShort y x : ¬(y ≤ x) → Nat
        let (py, y) = self.hole();
        let (px, x) = self.hole();
        let e = self.on_short(f, l, r, y, x);
        let p = self.le(f, y, x);
        let np = self.not(l, p);
        let ty = self.arrow(np, nat);
        self.typed(&[(py, nat), (px, nat)], ty, e)?;
        Some(())
    }

    /// A step's branches applied to a proof, and the congruence of `go` and of the step.
    fn fuel_step_branch_schemas(&mut self, f: Fuel, l: Logic, r: Recursion) -> Option<()> {
        let nat = self.nat();
        let one = self.lit(1);
        // … (p : y ≤ x) ⊢ onFits … p ≡ step (go y hy fuel (x - y) (lemma x y fuel hy p h)) : Nat
        let (ctx, [y, hy, fuel, x, h]) = self.fuel_context(f);
        let (pp, p) = self.hole();
        let t = self.on_fits(f, r, [y, hy, fuel, x, h]);
        let lhs = self.app(t, &[p]);
        let xy = self.app2(f.sub, x, y);
        let lemma = self.fuel_lemma(f, [x, y, fuel, hy, p, h]);
        let call = self.go(r, [y, hy, fuel, xy, lemma]);
        let rhs = self.step(r, call);
        let p_ty = self.le(f, y, x);
        let ctx = [ctx[0], ctx[1], ctx[2], ctx[3], ctx[4], (pp, p_ty)];
        self.holds(&ctx, nat, lhs, rhs)?;
        // (y x) (p : ¬(y ≤ x)) ⊢ onShort y x p ≡ base x : Nat
        let (py, y) = self.hole();
        let (px, x) = self.hole();
        let (pp, p) = self.hole();
        let e = self.on_short(f, l, r, y, x);
        let lhs = self.app(e, &[p]);
        let rhs = self.base_case(r, x);
        let p_ty = self.le(f, y, x);
        let p_ty = self.not(l, p_ty);
        self.holds(&[(py, nat), (px, nat), (pp, p_ty)], nat, lhs, rhs)?;
        // (y) (hy : 1 ≤ y) (fuel) (x) (h : succ x ≤ fuel) ⊢ go y hy fuel x h : Nat
        let (py, y) = self.hole();
        let (phy, hy) = self.hole();
        let (pf, fuel) = self.hole();
        let (px, x) = self.hole();
        let (ph, h) = self.hole();
        let hy_ty = self.le(f, one, y);
        let h_ty = self.lt(f, x, fuel);
        let e = self.go(r, [y, hy, fuel, x, h]);
        self.typed(&[(py, nat), (phy, hy_ty), (pf, nat), (px, nat), (ph, h_ty)], nat, e)?;
        // (r : Nat) ⊢ step r : Nat
        let (pr, rr) = self.hole();
        let e = self.step(r, rr);
        self.typed(&[(pr, nat)], nat, e)?;
        Some(())
    }

    /// The schemas of a fuel recursion: its entry `entry x y` tests `1 ≤ y` and starts `go` with fuel `succ x`;
    /// each step tests `y ≤ x` and recurs on `x - y`.
    fn fuel_recursion(&mut self, c: &Closure, r: Recursion) -> Option<()> {
        let f = self.fuel(c)?;
        let l = self.logic(c)?;
        self.fuel_schemas(f)?;
        self.decides_le(l, f, c)?;
        self.fuel_entry_schemas(f, l, r)?;
        self.fuel_entry_branch_schemas(f, l, r)?;
        self.fuel_step_schemas(f, l, r)?;
        self.fuel_step_branch_schemas(f, l, r)
    }

    /// `fun _ : y ≤ x => modCore x y`.
    fn mod_fits(&mut self, f: Fuel, core: Name, x: Expr, y: Expr) -> Expr {
        let dom = self.le(f, y, x);
        let body = self.app2(core, x, y);
        self.konst(dom, body)
    }
    /// `fun _ : ¬(y ≤ x) => x`.
    fn mod_short(&mut self, f: Fuel, l: Logic, x: Expr, y: Expr) -> Expr {
        let dom = self.le(f, y, x);
        let dom = self.not(l, dom);
        self.konst(dom, x)
    }
    /// `if h : y ≤ x then modCore x y else x`.
    fn mod_branch(&mut self, f: Fuel, l: Logic, core: Name, x: Expr, y: Expr) -> Expr {
        let p = self.le(f, y, x);
        let d = self.app2(f.dec_le, y, x);
        let t = self.mod_fits(f, core, x, y);
        let e = self.mod_short(f, l, x, y);
        self.dite(l, p, d, t, e)
    }

    /// `0 % y ≡ 0`, and `succ n % y` tests `y ≤ succ n`.
    fn mod_unfold_schemas(&mut self, f: Fuel, l: Logic, core: Name, op: Name) -> Option<()> {
        let nat = self.nat();
        // (y) ⊢ 0 % y ≡ 0 : Nat
        let (py, y) = self.hole();
        let zero = self.zero();
        let lhs = self.app2(op, zero, y);
        self.holds(&[(py, nat)], nat, lhs, zero)?;
        // (n y) ⊢ succ n % y ≡ if y ≤ succ n then modCore (succ n) y else succ n : Nat
        let (pn, n) = self.hole();
        let (py, y) = self.hole();
        let sn = self.succ(n);
        let lhs = self.app2(op, sn, y);
        let rhs = self.mod_branch(f, l, core, sn, y);
        self.holds(&[(pn, nat), (py, nat)], nat, lhs, rhs)?;
        // (x y) ⊢ if y ≤ x then modCore x y else x : Nat
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let e = self.mod_branch(f, l, core, x, y);
        self.typed(&[(px, nat), (py, nat)], nat, e)?;
        Some(())
    }

    /// `Nat.mod`'s branches, and applied to a proof.
    fn mod_branch_schemas(&mut self, f: Fuel, l: Logic, core: Name) -> Option<()> {
        let nat = self.nat();
        // (x y) ⊢ modFits x y : y ≤ x → Nat, modShort x y : ¬(y ≤ x) → Nat
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let t = self.mod_fits(f, core, x, y);
        let p = self.le(f, y, x);
        let ty = self.arrow(p, nat);
        self.typed(&[(px, nat), (py, nat)], ty, t)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let e = self.mod_short(f, l, x, y);
        let p = self.le(f, y, x);
        let np = self.not(l, p);
        let ty = self.arrow(np, nat);
        self.typed(&[(px, nat), (py, nat)], ty, e)?;
        // (x y) (p : y ≤ x) ⊢ modFits x y p ≡ modCore x y; (p : ¬(y ≤ x)) ⊢ modShort x y p ≡ x
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let (pp, p) = self.hole();
        let t = self.mod_fits(f, core, x, y);
        let lhs = self.app(t, &[p]);
        let rhs = self.app2(core, x, y);
        let p_ty = self.le(f, y, x);
        self.holds(&[(px, nat), (py, nat), (pp, p_ty)], nat, lhs, rhs)?;
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let (pp, p) = self.hole();
        let e = self.mod_short(f, l, x, y);
        let lhs = self.app(e, &[p]);
        let p_ty = self.le(f, y, x);
        let p_ty = self.not(l, p_ty);
        self.holds(&[(px, nat), (py, nat), (pp, p_ty)], nat, lhs, x)?;
        Some(())
    }

    /// `Nat.mod`: `0 % y ≡ 0`, `succ n % y` tests `y ≤ succ n` for `Nat.modCore`, whose fuel recursion is checked.
    fn modulo(&mut self, op: Name, c: &Closure) -> Option<()> {
        let core = c.get("Nat.modCore")?;
        let recursion = Recursion { go: c.get("Nat.modCore.go")?, entry: core, division: false };
        self.fuel_recursion(c, recursion)?;
        let f = self.fuel(c)?;
        let l = self.logic(c)?;
        let nat = self.nat();
        self.congruence(op, nat)?;
        self.mod_unfold_schemas(f, l, core, op)?;
        self.mod_branch_schemas(f, l, core)
    }

    // ------------------------------------------------------------ well-founded recursion

    fn fix(&self, c: &Closure) -> Option<Fix> {
        Some(Fix {
            sigma: c.get("PSigma")?,
            mk: c.get("PSigma.mk")?,
            cases: c.get("PSigma.casesOn")?,
            go: c.get("WellFounded.Nat.fix.go")?,
            eager: c.get("WellFounded.Nat.eager")?,
            descent: c.get("WellFounded.Nat.fix._proof_1")?,
            eq: c.get("Eq")?,
            dec_eq_nat: c.get("instDecidableEqNat")?,
            dec_eq_bool: c.get("instDecidableEqBool")?,
            beq: c.get("Nat.beq")?,
        })
    }
    /// `fun _ : Nat => Nat`.
    fn family(&mut self) -> Expr {
        let nat = self.nat();
        self.konst(nat, nat)
    }
    /// `(_ : Nat) ×' Nat`.
    fn sig(&mut self, x: Fix) -> Expr {
        let s = self.c1(x.sigma, 2);
        let nat = self.nat();
        let fam = self.family();
        self.app(s, &[nat, fam])
    }
    fn pair(&mut self, x: Fix, m: Expr, n: Expr) -> Expr {
        let mk = self.c1(x.mk, 2);
        let nat = self.nat();
        let fam = self.family();
        self.app(mk, &[nat, fam, m, n])
    }
    /// `fun s => PSigma.casesOn s fun m _ => m`.
    fn measure(&mut self, x: Fix) -> Expr {
        let nat = self.nat();
        let sig = self.sig(x);
        let cases = self.c1(x.cases, 3);
        let fam = self.family();
        let motive = self.konst(sig, nat);
        let (ps, s) = self.hole();
        let (pm, m) = self.hole();
        let second = self.konst(nat, m);
        let first = self.lam(pm, nat, second);
        let body = self.app(cases, &[nat, fam, motive, s, first]);
        self.lam(ps, sig, body)
    }
    fn mu(&mut self, x: Fix, s: Expr) -> Expr {
        let m = self.measure(x);
        self.app(m, &[s])
    }
    /// `(y : sig) → μ y < μ s → Nat`.
    fn rec_ty(&mut self, x: Fix, f: Fuel, s: Expr) -> Expr {
        let nat = self.nat();
        let sig = self.sig(x);
        let (py, y) = self.hole();
        let my = self.mu(x, y);
        let ms = self.mu(x, s);
        let lt = self.lt(f, my, ms);
        let body = self.arrow(lt, nat);
        self.pi(py, sig, body)
    }
    /// `(s : sig) → ((y : sig) → μ y < μ s → Nat) → Nat`.
    fn fun_ty(&mut self, x: Fix, f: Fuel) -> Expr {
        let nat = self.nat();
        let sig = self.sig(x);
        let (ps, s) = self.hole();
        let rt = self.rec_ty(x, f, s);
        let body = self.arrow(rt, nat);
        self.pi(ps, sig, body)
    }
    fn fix_go(&mut self, x: Fix, g: Expr, fuel: Expr, s: Expr, h: Expr) -> Expr {
        let go = self.c1(x.go, 2);
        let sig = self.sig(x);
        let nat = self.nat();
        let motive = self.konst(sig, nat);
        let measure = self.measure(x);
        self.app(go, &[sig, motive, measure, g, fuel, s, h])
    }
    /// `WellFounded.Nat.fix._proof_1 sig μ k s hs y hy : μ y < k`.
    fn descent(&mut self, x: Fix, args: [Expr; 5]) -> Expr {
        let d = self.c1(x.descent, 1);
        let sig = self.sig(x);
        let measure = self.measure(x);
        let [k, s, hs, y, hy] = args;
        self.app(d, &[sig, measure, k, s, hs, y, hy])
    }
    /// `fun y hy => go G k y (descent k s hs y hy)`.
    fn recursion(&mut self, x: Fix, f: Fuel, g: Expr, k: Expr, s: Expr, hs: Expr) -> Expr {
        let sig = self.sig(x);
        let (py, y) = self.hole();
        let (phy, hy) = self.hole();
        let my = self.mu(x, y);
        let ms = self.mu(x, s);
        let hy_ty = self.lt(f, my, ms);
        let proof = self.descent(x, [k, s, hs, y, hy]);
        let body = self.fix_go(x, g, k, y, proof);
        let inner = self.lam(phy, hy_ty, body);
        self.lam(py, sig, inner)
    }
    fn eager(&mut self, x: Fix, e: Expr) -> Expr {
        let c = self.c(x.eager);
        self.app(c, &[e])
    }
    /// `if _ : t = true then a else b` at `Nat`.
    fn if_true(&mut self, l: Logic, x: Fix, t: Expr, a: Expr, b: Expr) -> Option<Expr> {
        let bt = self.bool_type()?;
        let bt = self.c(bt);
        let yes_ = self.bool_lit(true)?;
        let p = self.eq(x.eq, bt, t, yes_);
        let d = self.app2(x.dec_eq_bool, t, yes_);
        Some(self.cdite(l, p, d, a, b))
    }
    /// `m = n` at `Nat`.
    fn eq_nat(&mut self, x: Fix, m: Expr, n: Expr) -> Expr {
        let nat = self.nat();
        self.eq(x.eq, nat, m, n)
    }
    /// `m < eager (succ m)`, the hypothesis of `fix`'s first call.
    fn start(&mut self, x: Fix, f: Fuel, m: Expr) -> Expr {
        let sm = self.succ(m);
        let e = self.eager(x, sm);
        self.lt(f, m, e)
    }
    /// `fun m n (R : recTy ⟨m, n⟩) => G ⟨m, n⟩ R`.
    fn step_lam(&mut self, x: Fix, f: Fuel, g: Expr) -> Expr {
        let nat = self.nat();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pr, r) = self.hole();
        let mn = self.pair(x, m, n);
        let rt = self.rec_ty(x, f, mn);
        let body = self.app(g, &[mn, r]);
        let body = self.lam(pr, rt, body);
        let body = self.lam(pn, nat, body);
        self.lam(pm, nat, body)
    }
    /// `(m n : Nat) → recTy ⟨m, n⟩ → Nat`.
    fn step_ty(&mut self, x: Fix, f: Fuel) -> Expr {
        let nat = self.nat();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let mn = self.pair(x, m, n);
        let rt = self.rec_ty(x, f, mn);
        let body = self.arrow(rt, nat);
        let body = self.pi(pn, nat, body);
        self.pi(pm, nat, body)
    }
    /// `(m n : Nat) → m < eager (succ m) → Nat`.
    fn fuel_ty(&mut self, x: Fix, f: Fuel) -> Expr {
        let nat = self.nat();
        let (pm, m) = self.hole();
        let (pn, _) = self.hole();
        let st = self.start(x, f, m);
        let body = self.arrow(st, nat);
        let body = self.pi(pn, nat, body);
        self.pi(pm, nat, body)
    }
    /// `fun m n _ => op m n`.
    fn op_lam(&mut self, x: Fix, f: Fuel, op: Name) -> Expr {
        let nat = self.nat();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let st = self.start(x, f, m);
        let body = self.app2(op, m, n);
        let body = self.konst(st, body);
        let body = self.lam(pn, nat, body);
        self.lam(pm, nat, body)
    }
    /// `fun m n π => go G (eager (succ m)) ⟨m, n⟩ π`.
    fn go_lam(&mut self, x: Fix, f: Fuel, g: Expr) -> Expr {
        let nat = self.nat();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pp, p) = self.hole();
        let st = self.start(x, f, m);
        let sm = self.succ(m);
        let fuel = self.eager(x, sm);
        let mn = self.pair(x, m, n);
        let body = self.fix_go(x, g, fuel, mn, p);
        let body = self.lam(pp, st, body);
        let body = self.lam(pn, nat, body);
        self.lam(pm, nat, body)
    }

    /// The context `(G : funTy) (k : Nat) (s : sig) (hs : μ s < succ k)` of a `fix.go` step, and its variables.
    fn fix_context(&mut self, x: Fix, f: Fuel) -> ([(u32, Expr); 4], [Expr; 4]) {
        let nat = self.nat();
        let sig = self.sig(x);
        let fun_ty = self.fun_ty(x, f);
        let (pg, g) = self.hole();
        let (pk, k) = self.hole();
        let (ps, s) = self.hole();
        let (phs, hs) = self.hole();
        let ms = self.mu(x, s);
        let sk = self.succ(k);
        let hs_ty = self.lt(f, ms, sk);
        ([(pg, fun_ty), (pk, nat), (ps, sig), (phs, hs_ty)], [g, k, s, hs])
    }

    /// `fix.go` unfolds one step, its recursive calls and their proofs, and `go`'s congruence.
    fn fix_recursion_schemas(&mut self, f: Fuel, x: Fix) -> Option<()> {
        let nat = self.nat();
        let sig = self.sig(x);
        let fun_ty = self.fun_ty(x, f);
        // ⊢ go G (succ k) s hs ≡ G s (recursion G k s hs) : Nat
        let (ctx, [g, k, s, hs]) = self.fix_context(x, f);
        let sk = self.succ(k);
        let lhs = self.fix_go(x, g, sk, s, hs);
        let rec = self.recursion(x, f, g, k, s, hs);
        let rhs = self.app(g, &[s, rec]);
        self.holds(&ctx, nat, lhs, rhs)?;
        // ⊢ recursion G k s hs : recTy s
        let (ctx, [g, k, s, hs]) = self.fix_context(x, f);
        let rec = self.recursion(x, f, g, k, s, hs);
        let ty = self.rec_ty(x, f, s);
        self.typed(&ctx, ty, rec)?;
        // (y : sig) (hy : μ y < μ s) ⊢ recursion G k s hs y hy ≡ go G k y (descent k s hs y hy) : Nat
        let (ctx, [g, k, s, hs]) = self.fix_context(x, f);
        let (py, y) = self.hole();
        let (phy, hy) = self.hole();
        let my = self.mu(x, y);
        let ms = self.mu(x, s);
        let hy_ty = self.lt(f, my, ms);
        let rec = self.recursion(x, f, g, k, s, hs);
        let lhs = self.app(rec, &[y, hy]);
        let proof = self.descent(x, [k, s, hs, y, hy]);
        let rhs = self.fix_go(x, g, k, y, proof);
        let ctx = [ctx[0], ctx[1], ctx[2], ctx[3], (py, sig), (phy, hy_ty)];
        self.holds(&ctx, nat, lhs, rhs)?;
        // (k s hs y hy) ⊢ descent k s hs y hy : μ y < k
        let (ctx, [_, k, s, hs]) = self.fix_context(x, f);
        let (py, y) = self.hole();
        let (phy, hy) = self.hole();
        let my = self.mu(x, y);
        let ms = self.mu(x, s);
        let hy_ty = self.lt(f, my, ms);
        let proof = self.descent(x, [k, s, hs, y, hy]);
        let ty = self.lt(f, my, k);
        self.typed(&[ctx[1], ctx[2], ctx[3], (py, sig), (phy, hy_ty)], ty, proof)?;
        // (G k s) (h : μ s < k) ⊢ go G k s h : Nat
        let (pg, g) = self.hole();
        let (pk, k) = self.hole();
        let (ps, s) = self.hole();
        let (ph, h) = self.hole();
        let ms = self.mu(x, s);
        let h_ty = self.lt(f, ms, k);
        let e = self.fix_go(x, g, k, s, h);
        self.typed(&[(pg, fun_ty), (pk, nat), (ps, sig), (ph, h_ty)], nat, e)?;
        Some(())
    }

    /// Pairs, the measure's `<` and `WellFounded.Nat.eager`.
    fn fix_measure_schemas(&mut self, l: Logic, f: Fuel, x: Fix) -> Option<()> {
        let nat = self.nat();
        let prop = self.prop();
        let sig = self.sig(x);
        // (m n) ⊢ ⟨m, n⟩ : sig
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let e = self.pair(x, m, n);
        self.typed(&[(pm, nat), (pn, nat)], sig, e)?;
        // (s k) ⊢ μ s < k : Prop
        let (ps, s) = self.hole();
        let (pk, k) = self.hole();
        let ms = self.mu(x, s);
        let e = self.lt(f, ms, k);
        self.typed(&[(ps, sig), (pk, nat)], prop, e)?;
        // (m n k) ⊢ μ ⟨m, n⟩ < k ≡ m < k : Prop
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pk, k) = self.hole();
        let mn = self.pair(x, m, n);
        let mmn = self.mu(x, mn);
        let lhs = self.lt(f, mmn, k);
        let rhs = self.lt(f, m, k);
        self.holds(&[(pm, nat), (pn, nat), (pk, nat)], prop, lhs, rhs)?;
        // (x) ⊢ eager x ≡ if _ : beq x x = true then x else x : Nat
        let (pv, v) = self.hole();
        let lhs = self.eager(x, v);
        let vv = self.app2(x.beq, v, v);
        let rhs = self.if_true(l, x, vv, v, v)?;
        self.holds(&[(pv, nat)], nat, lhs, rhs)?;
        // (x) ⊢ eager x : Nat
        let (pv, v) = self.hole();
        let e = self.eager(x, v);
        self.typed(&[(pv, nat)], nat, e)?;
        Some(())
    }

    /// `dite` with constant branches, `¬`, `=` and `instDecidableEqBool`.
    fn fix_logic_schemas(&mut self, l: Logic, x: Fix) -> Option<()> {
        let nat = self.nat();
        let prop = self.prop();
        let b = self.bool_type()?;
        let b = self.c(b);
        // (P : Prop) (d : Decidable P) (a b : Nat) ⊢ dite P d (fun _ => a) (fun _ => b) : Nat
        let (pp, p) = self.hole();
        let (pd, d) = self.hole();
        let (pa, a) = self.hole();
        let (pb, bb) = self.hole();
        let dp = self.decidable(l, p);
        let e = self.cdite(l, p, d, a, bb);
        self.typed(&[(pp, prop), (pd, dp), (pa, nat), (pb, nat)], nat, e)?;
        // (P) (a) ⊢ fun _ : P => a : P → Nat
        let (pp, p) = self.hole();
        let (pa, a) = self.hole();
        let e = self.konst(p, a);
        let ty = self.arrow(p, nat);
        self.typed(&[(pp, prop), (pa, nat)], ty, e)?;
        // (P) (a) (h : P) ⊢ (fun _ : P => a) h ≡ a : Nat
        let (pp, p) = self.hole();
        let (pa, a) = self.hole();
        let (ph, h) = self.hole();
        let k = self.konst(p, a);
        let lhs = self.app(k, &[h]);
        self.holds(&[(pp, prop), (pa, nat), (ph, p)], nat, lhs, a)?;
        // (P) ⊢ ¬P : Prop
        let (pp, p) = self.hole();
        let e = self.not(l, p);
        self.typed(&[(pp, prop)], prop, e)?;
        // (a b : Nat) ⊢ a = b : Prop; (β γ : Bool) ⊢ β = γ : Prop
        let (pa, a) = self.hole();
        let (pb, bb) = self.hole();
        let e = self.eq_nat(x, a, bb);
        self.typed(&[(pa, nat), (pb, nat)], prop, e)?;
        let (pa, a) = self.hole();
        let (pb, bb) = self.hole();
        let e = self.eq(x.eq, b, a, bb);
        self.typed(&[(pa, b), (pb, b)], prop, e)?;
        // (β γ : Bool) ⊢ instDecidableEqBool β γ : Decidable (β = γ)
        let (pa, a) = self.hole();
        let (pb, bb) = self.hole();
        let e = self.app2(x.dec_eq_bool, a, bb);
        let p = self.eq(x.eq, b, a, bb);
        let ty = self.decidable(l, p);
        self.typed(&[(pa, b), (pb, b)], ty, e)?;
        // ⊢ true : Bool
        let yes_ = self.bool_lit(true)?;
        self.typed(&[], b, yes_)?;
        Some(())
    }

    /// The step and fuel functions `fix` is applied to.
    fn fix_step_schemas(&mut self, f: Fuel, x: Fix) -> Option<()> {
        let nat = self.nat();
        let fun_ty = self.fun_ty(x, f);
        // (G) (m n) (R : recTy ⟨m, n⟩) ⊢ stepLam G m n R ≡ G ⟨m, n⟩ R : Nat
        let (pg, g) = self.hole();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pr, r) = self.hole();
        let mn = self.pair(x, m, n);
        let rt = self.rec_ty(x, f, mn);
        let sl = self.step_lam(x, f, g);
        let lhs = self.app(sl, &[m, n, r]);
        let rhs = self.app(g, &[mn, r]);
        self.holds(&[(pg, fun_ty), (pm, nat), (pn, nat), (pr, rt)], nat, lhs, rhs)?;
        // (h : stepTy) (m n) (R) ⊢ h m n R : Nat
        let step_ty = self.step_ty(x, f);
        let (ph, h) = self.hole();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pr, r) = self.hole();
        let mn = self.pair(x, m, n);
        let rt = self.rec_ty(x, f, mn);
        let e = self.app(h, &[m, n, r]);
        self.typed(&[(ph, step_ty), (pm, nat), (pn, nat), (pr, rt)], nat, e)?;
        // (G) (m n) (π : m < eager (succ m)) ⊢ goLam G m n π ≡ go G (eager (succ m)) ⟨m, n⟩ π : Nat
        let (pg, g) = self.hole();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pp, p) = self.hole();
        let st = self.start(x, f, m);
        let gl = self.go_lam(x, f, g);
        let lhs = self.app(gl, &[m, n, p]);
        let sm = self.succ(m);
        let fuel = self.eager(x, sm);
        let mn = self.pair(x, m, n);
        let rhs = self.fix_go(x, g, fuel, mn, p);
        self.holds(&[(pg, fun_ty), (pm, nat), (pn, nat), (pp, st)], nat, lhs, rhs)?;
        // (h : fuelTy) (m n π) ⊢ h m n π : Nat
        let fuel_ty = self.fuel_ty(x, f);
        let (ph, h) = self.hole();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pp, p) = self.hole();
        let st = self.start(x, f, m);
        let e = self.app(h, &[m, n, p]);
        self.typed(&[(ph, fuel_ty), (pm, nat), (pn, nat), (pp, st)], nat, e)?;
        Some(())
    }

    /// The schemas of `WellFounded.Nat.fix.go` over `(_ : Nat) ×' Nat` measured by the first component.
    fn fix_schemas(&mut self, l: Logic, f: Fuel, x: Fix) -> Option<()> {
        self.fix_recursion_schemas(f, x)?;
        self.fix_measure_schemas(l, f, x)?;
        self.fix_logic_schemas(l, x)?;
        self.fix_step_schemas(f, x)
    }

    /// Operation `op` unfolds to `WellFounded.Nat.fix` of the functional `g`, whose step is `body`.
    fn unfolds_to_fix(&mut self, x: Fix, f: Fuel, op: Name, g: Expr, body: Expr) -> Option<()> {
        let nat = self.nat();
        let fun_ty = self.fun_ty(x, f);
        self.typed(&[], fun_ty, g)?;
        let fuel_ty = self.fuel_ty(x, f);
        let lhs = self.op_lam(x, f, op);
        let rhs = self.go_lam(x, f, g);
        self.holds(&[], fuel_ty, lhs, rhs)?;
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pp, p) = self.hole();
        let st = self.start(x, f, m);
        let ol = self.op_lam(x, f, op);
        let lhs = self.app(ol, &[m, n, p]);
        let rhs = self.app2(op, m, n);
        self.holds(&[(pm, nat), (pn, nat), (pp, st)], nat, lhs, rhs)?;
        let step_ty = self.step_ty(x, f);
        let lhs = self.step_lam(x, f, g);
        self.holds(&[], step_ty, lhs, body)
    }

    /// The schemas a `WellFounded.Nat.fix` operation shares: fuel, `fix`, and deciding `=` on `Nat` and `Bool`.
    fn fix_common(&mut self, c: &Closure) -> Option<(Logic, Fuel, Fix)> {
        let l = self.logic(c)?;
        let f = self.fuel(c)?;
        let x = self.fix(c)?;
        self.fuel_schemas(f)?;
        self.fix_schemas(l, f, x)?;
        let beq = x.beq;
        let eq = x.eq;
        self.decides(l, Relation::Eq(x), x.dec_eq_nat, beq)?;
        self.dite_schemas(l)?;
        self.decides_bool(l, eq, x.dec_eq_bool)?;
        Some((l, f, x))
    }

    /// The variables `(m n : Nat) (R : recTy ⟨m, n⟩)` of a `fix` step, and their context.
    fn step_context(&mut self, x: Fix, f: Fuel) -> ([(u32, Expr); 3], [Expr; 3]) {
        let nat = self.nat();
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (pr, r) = self.hole();
        let mn = self.pair(x, m, n);
        let rt = self.rec_ty(x, f, mn);
        ([(pm, nat), (pn, nat), (pr, rt)], [m, n, r])
    }
    /// `fun m n (R : recTy ⟨m, n⟩) => body m n R`, for the placeholders `vars` of `body`.
    fn step_abstraction(&mut self, vars: [(u32, Expr); 3], body: Expr) -> Expr {
        let [(pm, nat), (pn, _), (pr, rt)] = vars;
        let e = self.lam(pr, rt, body);
        let e = self.lam(pn, nat, e);
        self.lam(pm, nat, e)
    }

    /// `R ⟨n % m, m⟩ (proof m n h)`, `Nat.gcd`'s recursive call.
    fn euclid_call(&mut self, e: Euclid, m: Expr, n: Expr, r: Expr, h: Expr) -> Expr {
        let nm = self.app2(e.modulo, n, m);
        let next = self.pair(e.x, nm, m);
        let pc = self.c(e.proof);
        let lemma = self.app(pc, &[m, n, h]);
        self.app(r, &[next, lemma])
    }
    /// `fun h : ¬(m = 0) => R ⟨n % m, m⟩ (proof m n h)`.
    fn euclid_on_false(&mut self, e: Euclid, m: Expr, n: Expr, r: Expr) -> Expr {
        let zero = self.lit(0);
        let (ph, h) = self.hole();
        let m0 = self.eq_nat(e.x, m, zero);
        let dom = self.not(e.l, m0);
        let body = self.euclid_call(e, m, n, r, h);
        self.lam(ph, dom, body)
    }
    /// `if h : m = 0 then n else R ⟨n % m, m⟩ (proof m n h)`.
    fn euclid_body(&mut self, e: Euclid, m: Expr, n: Expr, r: Expr) -> Expr {
        let zero = self.lit(0);
        let m0 = self.eq_nat(e.x, m, zero);
        let d = self.app2(e.x.dec_eq_nat, m, zero);
        let t = self.konst(m0, n);
        let f = self.euclid_on_false(e, m, n, r);
        self.dite(e.l, m0, d, t, f)
    }
    fn euclid_lam(&mut self, e: Euclid) -> Expr {
        let (vars, [m, n, r]) = self.step_context(e.x, e.f);
        let body = self.euclid_body(e, m, n, r);
        self.step_abstraction(vars, body)
    }

    /// `Nat.gcd`'s step: its branches and its recursive call's proof.
    fn euclid_schemas(&mut self, e: Euclid) -> Option<()> {
        let (l, f, x) = (e.l, e.f, e.x);
        let nat = self.nat();
        let zero = self.lit(0);
        // (m n R) ⊢ body m n R ≡ if h : m = 0 then n else … : Nat
        let (ctx, [m, n, r]) = self.step_context(x, f);
        let body = self.euclid_lam(e);
        let lhs = self.app(body, &[m, n, r]);
        let rhs = self.euclid_body(e, m, n, r);
        self.holds(&ctx, nat, lhs, rhs)?;
        // (m n R) ⊢ onFalse m n R : ¬(m = 0) → Nat
        let (ctx, [m, n, r]) = self.step_context(x, f);
        let on_false = self.euclid_on_false(e, m, n, r);
        let m0 = self.eq_nat(x, m, zero);
        let nm0 = self.not(l, m0);
        let ty = self.arrow(nm0, nat);
        self.typed(&ctx, ty, on_false)?;
        // (m n R) (h : ¬(m = 0)) ⊢ onFalse m n R h ≡ R ⟨n % m, m⟩ (proof m n h) : Nat
        let (ctx, [m, n, r]) = self.step_context(x, f);
        let (ph, h) = self.hole();
        let on_false = self.euclid_on_false(e, m, n, r);
        let lhs = self.app(on_false, &[h]);
        let rhs = self.euclid_call(e, m, n, r, h);
        let m0 = self.eq_nat(x, m, zero);
        let nm0 = self.not(l, m0);
        self.holds(&[ctx[0], ctx[1], ctx[2], (ph, nm0)], nat, lhs, rhs)?;
        // (m n) (h : ¬(m = 0)) ⊢ proof m n h : μ ⟨n % m, m⟩ < μ ⟨m, n⟩
        let (pm, m) = self.hole();
        let (pn, n) = self.hole();
        let (ph, h) = self.hole();
        let m0 = self.eq_nat(x, m, zero);
        let nm0 = self.not(l, m0);
        let pc = self.c(e.proof);
        let lemma = self.app(pc, &[m, n, h]);
        let nm = self.app2(e.modulo, n, m);
        let next = self.pair(x, nm, m);
        let mn = self.pair(x, m, n);
        let a = self.mu(x, next);
        let b = self.mu(x, mn);
        let ty = self.lt(f, a, b);
        self.typed(&[(pm, nat), (pn, nat), (ph, nm0)], ty, lemma)?;
        Some(())
    }

    /// `Nat.gcd m n`: `if h : m = 0 then n else R ⟨n % m, m⟩ (proof m n h)`.
    fn gcd(&mut self, op: Name, env: &Environment, c: &Closure) -> Option<()> {
        let (l, f, x) = self.fix_common(c)?;
        let unary = c.get("Nat.gcd._unary")?;
        let e = Euclid { l, f, x, modulo: c.get("Nat.mod")?, proof: c.get("Nat.gcd._unary._proof_1")? };
        let (_, g) = fix_functional(&self.en.t, env, unary, false)?;
        let body = self.euclid_lam(e);
        self.unfolds_to_fix(x, f, op, g, body)?;
        self.euclid_schemas(e)
    }

    /// `decide (e % 2 = 1)`.
    fn odd(&mut self, b: Bits, e: Expr) -> Expr {
        let (one, two) = (self.lit(1), self.lit(2));
        let em = self.app2(b.modulo, e, two);
        let p = self.eq_nat(b.x, em, one);
        let d = self.app2(b.x.dec_eq_nat, em, one);
        self.app2(b.decide, p, d)
    }
    /// `if _ : g (odd n) (odd m) = true then r + r + 1 else r + r`, for `r = R ⟨n / 2, m / 2⟩ (proof …)`, where the
    /// recursion lemma takes `[n, m, h]` (`proof_takes_m`) or `[n, h]` (`!proof_takes_m`).
    fn bits_step(&mut self, b: Bits, g: Expr, [n, m, r, h]: [Expr; 4]) -> Option<Expr> {
        let (one, two) = (self.lit(1), self.lit(2));
        let n2 = self.app2(b.div, n, two);
        let m2 = self.app2(b.div, m, two);
        let next = self.pair(b.x, n2, m2);
        let pc = self.c(b.proof);
        let lemma = if b.proof_takes_m {
            self.app(pc, &[n, m, h])
        } else {
            self.app(pc, &[n, h])
        };
        let call = self.app(r, &[next, lemma]);
        let on = self.odd(b, n);
        let om = self.odd(b, m);
        let t = self.app(g, &[on, om]);
        let twice = self.app2(b.add, call, call);
        let odd_case = self.app2(b.add, twice, one);
        self.if_true(b.l, b.x, t, odd_case, twice)
    }
    /// `if _ : m = 0 then (if _ : g true false = true then n else 0) else bitsStep …`.
    fn bits_right(&mut self, b: Bits, g: Expr, [n, m, r, h]: [Expr; 4]) -> Option<Expr> {
        let zero = self.lit(0);
        let (yes_, no) = (self.bool_lit(true)?, self.bool_lit(false)?);
        let m0 = self.eq_nat(b.x, m, zero);
        let d = self.app2(b.x.dec_eq_nat, m, zero);
        let t = self.app(g, &[yes_, no]);
        let a = self.if_true(b.l, b.x, t, n, zero)?;
        let e = self.bits_step(b, g, [n, m, r, h])?;
        Some(self.cdite(b.l, m0, d, a, e))
    }
    /// `fun h : ¬(n = 0) => bitsRight n m R h`.
    fn bits_on_false(&mut self, b: Bits, g: Expr, [n, m, r]: [Expr; 3]) -> Option<Expr> {
        let zero = self.lit(0);
        let (ph, h) = self.hole();
        let n0 = self.eq_nat(b.x, n, zero);
        let dom = self.not(b.l, n0);
        let body = self.bits_right(b, g, [n, m, r, h])?;
        Some(self.lam(ph, dom, body))
    }
    /// `if h : n = 0 then (if _ : g false true = true then m else 0) else bitsRight n m R h`.
    fn bits_body(&mut self, b: Bits, g: Expr, [n, m, r]: [Expr; 3]) -> Option<Expr> {
        let zero = self.lit(0);
        let (yes_, no) = (self.bool_lit(true)?, self.bool_lit(false)?);
        let n0 = self.eq_nat(b.x, n, zero);
        let d = self.app2(b.x.dec_eq_nat, n, zero);
        let t = self.app(g, &[no, yes_]);
        let left = self.if_true(b.l, b.x, t, m, zero)?;
        let t = self.konst(n0, left);
        let e = self.bits_on_false(b, g, [n, m, r])?;
        Some(self.dite(b.l, n0, d, t, e))
    }
    fn bits_lam(&mut self, b: Bits, g: Expr) -> Option<Expr> {
        let (vars, args) = self.step_context(b.x, b.f);
        let body = self.bits_body(b, g, args)?;
        Some(self.step_abstraction(vars, body))
    }
    /// The context `(g : Bool → Bool → Bool) (n m : Nat) (R : recTy ⟨n, m⟩)` and its variables.
    fn bits_context(&mut self, b: Bits) -> Option<([(u32, Expr); 4], Expr, [Expr; 3])> {
        let arrow2 = self.bool_arrow2()?;
        let (pg, g) = self.hole();
        let (vars, args) = self.step_context(b.x, b.f);
        Some(([(pg, arrow2), vars[0], vars[1], vars[2]], g, args))
    }
    /// `Bool → Bool → Bool`.
    fn bool_arrow2(&mut self) -> Option<Expr> {
        let b = self.bool_type()?;
        let b = self.c(b);
        let bb = self.arrow(b, b);
        Some(self.arrow(b, bb))
    }

    /// `Nat.bitwise`'s step: its branches and its recursive call's proof.
    fn bits_schemas(&mut self, b: Bits) -> Option<()> {
        let (l, f, x) = (b.l, b.f, b.x);
        let nat = self.nat();
        let (zero, two) = (self.lit(0), self.lit(2));
        // (g n m R) ⊢ body g n m R ≡ if h : n = 0 then … : Nat
        let (ctx, g, [n, m, r]) = self.bits_context(b)?;
        let body = self.bits_lam(b, g)?;
        let lhs = self.app(body, &[n, m, r]);
        let rhs = self.bits_body(b, g, [n, m, r])?;
        self.holds(&ctx, nat, lhs, rhs)?;
        // (g n m R) ⊢ onFalse g n m R : ¬(n = 0) → Nat
        let (ctx, g, [n, m, r]) = self.bits_context(b)?;
        let on_false = self.bits_on_false(b, g, [n, m, r])?;
        let n0 = self.eq_nat(x, n, zero);
        let nn0 = self.not(l, n0);
        let ty = self.arrow(nn0, nat);
        self.typed(&ctx, ty, on_false)?;
        // (g n m R) (h : ¬(n = 0)) ⊢ onFalse g n m R h ≡ bitsRight g n m R h : Nat
        let (ctx, g, [n, m, r]) = self.bits_context(b)?;
        let (ph, h) = self.hole();
        let on_false = self.bits_on_false(b, g, [n, m, r])?;
        let lhs = self.app(on_false, &[h]);
        let rhs = self.bits_right(b, g, [n, m, r, h])?;
        let n0 = self.eq_nat(x, n, zero);
        let nn0 = self.not(l, n0);
        self.holds(&[ctx[0], ctx[1], ctx[2], ctx[3], (ph, nn0)], nat, lhs, rhs)?;
        // (n m) (h : ¬(n = 0)) ⊢ proof … : μ ⟨n / 2, m / 2⟩ < μ ⟨n, m⟩, applied to `[n, m, h]` or `[n, h]`
        let (pn, n) = self.hole();
        let (pm, m) = self.hole();
        let (ph, h) = self.hole();
        let n0 = self.eq_nat(x, n, zero);
        let nn0 = self.not(l, n0);
        let pc = self.c(b.proof);
        let lemma = if b.proof_takes_m {
            self.app(pc, &[n, m, h])
        } else {
            self.app(pc, &[n, h])
        };
        let n2 = self.app2(b.div, n, two);
        let m2 = self.app2(b.div, m, two);
        let next = self.pair(x, n2, m2);
        let nm = self.pair(x, n, m);
        let lo = self.mu(x, next);
        let hi = self.mu(x, nm);
        let ty = self.lt(f, lo, hi);
        self.typed(&[(pn, nat), (pm, nat), (ph, nn0)], ty, lemma)?;
        Some(())
    }

    /// The boolean function `function` of the operation, with truth table `values`, and the decisions and additions the step makes.
    fn bits_function_schemas(&mut self, b: Bits, function: Expr, values: [bool; 4]) -> Option<()> {
        let x = b.x;
        let nat = self.nat();
        let boolean = self.bool_type()?;
        let boolean = self.c(boolean);
        let arrow2 = self.bool_arrow2()?;
        // (g) (β γ : Bool) ⊢ g β γ : Bool
        let (pg, g) = self.hole();
        let (pu, u) = self.hole();
        let (pv, v) = self.hole();
        let e = self.app(g, &[u, v]);
        self.typed(&[(pg, arrow2), (pu, boolean), (pv, boolean)], boolean, e)?;
        // (a c : Nat) ⊢ decide (a = c) : Bool
        let (pa, a) = self.hole();
        let (pc, cc) = self.hole();
        let p = self.eq_nat(x, a, cc);
        let d = self.app2(x.dec_eq_nat, a, cc);
        let e = self.app2(b.decide, p, d);
        self.typed(&[(pa, nat), (pc, nat)], boolean, e)?;
        // (y z) ⊢ decide (y = z) ≡ beq y z : Bool
        let (py, y) = self.hole();
        let (pz, z) = self.hole();
        let p = self.eq_nat(x, y, z);
        let d = self.app2(x.dec_eq_nat, y, z);
        let lhs = self.app2(b.decide, p, d);
        let rhs = self.app2(x.beq, y, z);
        self.holds(&[(py, nat), (pz, nat)], boolean, lhs, rhs)?;
        self.congruence(b.add, nat)?;
        // ⊢ f : Bool → Bool → Bool, and f's truth table
        self.typed(&[], arrow2, function)?;
        let mut i = 0;
        while i < 4 {
            let (u, v) = (self.bool_lit(i >= 2)?, self.bool_lit(i % 2 == 1)?);
            let w = self.bool_lit(values[i])?;
            let lhs = self.app(function, &[u, v]);
            self.holds(&[], boolean, lhs, w)?;
            i += 1;
        }
        Some(())
    }

    /// `Nat.bitwise f n m`: zero tests on each side, then `r + r` or `r + r + 1` for `r` the result on `⟨n / 2, m / 2⟩`,
    /// by whether `f` holds of the low bits; `f` is the operation's boolean function, with truth table `values`.
    fn bitwise(&mut self, op: Name, env: &Environment, c: &Closure, values: [bool; 4]) -> Option<()> {
        let (l, f, x) = self.fix_common(c)?;
        let bitwise = c.get("Nat.bitwise")?;
        let unary = c.get("Nat.bitwise._unary")?;
        let (proof, proof_takes_m) = match c.get("Nat.bitwise_rec_lemma") {
            Some(p) => (p, false),
            None => (c.get("Nat.bitwise._unary._proof_1")?, true),
        };
        let b = Bits {
            l,
            f,
            x,
            modulo: c.get("Nat.mod")?,
            div: c.get("Nat.div")?,
            add: c.get("Nat.add")?,
            decide: c.get("Decidable.decide")?,
            proof,
            proof_takes_m,
        };
        let (domain, functional) = fix_functional(&self.en.t, env, unary, true)?;
        let functional = self.en.t.node(Node::Lam(domain?, functional));
        let function = bitwise_function(&self.en.t, env, op, bitwise)?;
        let g = self.app(functional, &[function]);
        let body = self.bits_lam(b, function)?;
        self.unfolds_to_fix(x, f, op, g, body)?;
        self.bits_schemas(b)?;
        self.bits_function_schemas(b, function, values)
    }
}

/// The functional `G` of `WellFounded.Nat.fix α motive μ G`, the value of `unary`; for `Nat.bitwise._unary`, whose
/// value abstracts the boolean function first (`over_function`), `G` under that binder and the binder's domain.
fn fix_functional(t: &Terms, env: &Environment, unary: Name, over_function: bool) -> Option<(Option<Expr>, Expr)> {
    let Kind::Definition { value, .. } = env.decls().get(&unary)?.kind else {
        return None;
    };
    let mut domain = None;
    let mut body = value;
    if over_function {
        let crate::term::NodeView::Lam(d, b) = t.view_node(value) else {
            return None;
        };
        domain = Some(d);
        body = b;
    }
    let (_, args) = t.spine(body);
    if args.len() != 4 {
        return None;
    }
    Some((domain, args[3]))
}

/// The boolean function `f` of a bitwise operation whose value is `bitwise f`.
fn bitwise_function(t: &Terms, env: &Environment, op: Name, bitwise: Name) -> Option<Expr> {
    let Kind::Definition { value, .. } = env.decls().get(&op)?.kind else {
        return None;
    };
    let crate::term::NodeView::App(head, f) = t.view_node(value) else {
        return None;
    };
    match t.view_node(head) {
        crate::term::NodeView::Const(c, _) if c == bitwise => Some(f),
        _ => None,
    }
}

#[cfg(test)]
include!("../tests/unit/native.rs");
