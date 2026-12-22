//! Native implementations of `Lean.Meta.Grind`'s builtin simprocs (`SimpUtil.lean`, `ForallProp.lean`,
//! `ForallAnd.lean`, `MatchDiscrOnly.lean`, `Util.lean`, and `Arith/Simproc.lean`), matching stock Lean's
//! exact branches, proof terms, and options.

use super::Elab;
use super::simp::{SRes, SimpCtx, Step};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{BI, E, Expr};
use crate::info::Red;
use crate::level::{Level, LevelStore};
use crate::meta::{R, Transparency as T};
use crate::name::Name;
use num_bigint::{BigInt, BigUint};
use smallvec::SmallVec;

/// Which `Lean.Meta.Grind` builtin simproc a `LeanSimproc` entry corresponds to, when handled natively
/// in exact discrimination-tree order instead of crossing the Lean callback boundary.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GrindSimproc {
    UnfoldReducible,
    ReducePreMatchCond,
    ReduceSimpMatchDiscrsOnly,
    PushNot,
    SimpEq,
    SimpOr,
    SimpDIte,
    ReduceCtorEqCheap,
    SimpForall,
    SimpExists,
    NormNatOfNatInst,
    NormIntOfNatInst,
    NormInst(GrindArithInst),
}

/// Which arithmetic instance normalizer in `Lean.Meta.Grind.Arith`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GrindArithInst {
    NatAdd,
    NatMul,
    NatSub,
    NatDiv,
    NatMod,
    NatPow,
    IntNeg,
    IntAdd,
    IntMul,
    IntSub,
    IntDiv,
    IntMod,
    IntPow,
    NatCast,
}

/// Classify a simproc's structured `Name` into a natively-implemented `Lean.Meta.Grind` simproc.
/// Matches exact hierarchical components (`Lean.Meta.Grind.<leaf>` or `Lean.Meta.Grind.Arith.<leaf>`)
/// so single-component escaped names like `«Lean.Meta.Grind.simpEq»` never collide.
pub fn classify_grind_simproc(names: &crate::name::Names, name: Name) -> Option<GrindSimproc> {
    use GrindArithInst as A;
    use GrindSimproc as G;
    let leaf = names.last_str(name)?;
    let p1 = names.prefix(name);
    let s1 = names.last_str(p1)?;
    if s1 == "Grind" {
        let p2 = names.prefix(p1);
        if names.last_str(p2) != Some("Meta") { return None; }
        let p3 = names.prefix(p2);
        if names.last_str(p3) != Some("Lean") || names.prefix(p3) != Name::ANON { return None; }
        return match leaf {
            "unfoldReducibleSimproc" => Some(G::UnfoldReducible),
            "reducePreMatchCond" => Some(G::ReducePreMatchCond),
            "reduceSimpMatchDiscrsOnly" => Some(G::ReduceSimpMatchDiscrsOnly),
            "pushNot" => Some(G::PushNot),
            "simpEq" => Some(G::SimpEq),
            "simpOr" => Some(G::SimpOr),
            "simpDIte" => Some(G::SimpDIte),
            "reduceCtorEqCheap" => Some(G::ReduceCtorEqCheap),
            "simpForall" => Some(G::SimpForall),
            "simpExists" => Some(G::SimpExists),
            _ => None,
        };
    }
    if s1 == "Arith" {
        let p2 = names.prefix(p1);
        if names.last_str(p2) != Some("Grind") { return None; }
        let p3 = names.prefix(p2);
        if names.last_str(p3) != Some("Meta") { return None; }
        let p4 = names.prefix(p3);
        if names.last_str(p4) != Some("Lean") || names.prefix(p4) != Name::ANON { return None; }
        return match leaf {
            "normNatOfNatInst" => Some(G::NormNatOfNatInst),
            "normIntOfNatInst" => Some(G::NormIntOfNatInst),
            "normNatAddInst" => Some(G::NormInst(A::NatAdd)),
            "normNatMulInst" => Some(G::NormInst(A::NatMul)),
            "normNatSubInst" => Some(G::NormInst(A::NatSub)),
            "normNatDivInst" => Some(G::NormInst(A::NatDiv)),
            "normNatModInst" => Some(G::NormInst(A::NatMod)),
            "normNatPowInst" => Some(G::NormInst(A::NatPow)),
            "normIntNegInst" => Some(G::NormInst(A::IntNeg)),
            "normIntAddInst" => Some(G::NormInst(A::IntAdd)),
            "normIntMulInst" => Some(G::NormInst(A::IntMul)),
            "normIntSubInst" => Some(G::NormInst(A::IntSub)),
            "normIntDivInst" => Some(G::NormInst(A::IntDiv)),
            "normIntModInst" => Some(G::NormInst(A::IntMod)),
            "normIntPowInst" => Some(G::NormInst(A::IntPow)),
            "normNatCastInst" => Some(G::NormInst(A::NatCast)),
            _ => None,
        };
    }
    None
}

/// Strip outer `Expr.mdata` wrappers (`Expr.consumeMData`).
#[inline]
fn consume_mdata(st: &crate::env::Store, mut e: Expr) -> Expr {
    while let E::MData(_, inner) = st.get(e) {
        e = inner;
    }
    e
}

impl<C: Core> Elab<C> {
    /// Unwind an application spine while running `cleanupAnnotations` (stripping `mdata`, `outParam`,
    /// `semiOutParam`, `optParam`, and `autoParam`) at every step, matching Lean's `let_expr`/`match_expr`
    /// (`MatchExpr.lean:178`). Returns `(head_expr, const_name, args)` when the head is a constant.
    fn match_const_app(&mut self, e: Expr) -> Option<(Expr, Name, SmallVec<[Expr; 8]>)> {
        let mut cur = self.cleanup_annotations(e);
        let mut rev_args: SmallVec<[Expr; 8]> = SmallVec::new();
        while let E::App(f, a) = self.m.st_ref().get(cur) {
            rev_args.push(a);
            cur = self.cleanup_annotations(f);
        }
        let E::Const(name, _) = self.m.st_ref().get(cur) else { return None };
        rev_args.reverse();
        Some((cur, name, rev_args))
    }
    /// Fast syntactic check for `Lean.Meta.Grind.unfoldReducibleSimproc`: whether `e`'s head is a
    /// reducible constant that is neither a grind gadget nor a projection function.
    /// Runs before entering `caller_zeta` so non-candidates take a few instructions.
    #[inline]
    pub(super) fn is_unfold_reducible_app(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        let f = st.app_fn(e);
        let E::Const(c, _) = st.get(f) else { return false };
        if self.m.info().red(c) != Red::Reducible {
            return false;
        }
        if self.m.info().projections.contains_key(&c) {
            return false;
        }
        !self.is_grind_gadget(c)
    }

    #[inline]
    fn is_grind_gadget(&self, c: Name) -> bool {
        let names = &self.m.st_ref().names;
        let Some(leaf) = names.last_str(c) else { return false };
        if !matches!(leaf, "EqMatch" | "MatchCond" | "nestedDecidable") {
            return false;
        }
        let p1 = names.prefix(c);
        if names.last_str(p1) != Some("Grind") {
            return false;
        }
        let p2 = names.prefix(p1);
        names.last_str(p2) == Some("Lean") && names.prefix(p2) == Name::ANON
    }

    /// Execute a natively-implemented `Lean.Meta.Grind` simproc on `e`.
    pub(super) fn run_grind_simproc(&mut self, ctx: &mut SimpCtx, which: GrindSimproc, e: Expr) -> R<Step> {
        use GrindSimproc as G;
        match which {
            G::UnfoldReducible => self.grind_unfold_reducible(e),
            G::ReducePreMatchCond => Ok(self.grind_reduce_pre_match_cond(e)),
            G::ReduceSimpMatchDiscrsOnly => self.grind_reduce_simp_match_discrs_only(ctx, e),
            G::PushNot => self.grind_push_not(e),
            G::SimpEq => self.grind_simp_eq(e),
            G::SimpOr => Ok(self.grind_simp_or(e)),
            G::SimpDIte => Ok(self.grind_simp_dite(e)),
            G::ReduceCtorEqCheap => self.grind_reduce_ctor_eq_cheap(e),
            G::SimpForall => self.grind_simp_forall(e),
            G::SimpExists => self.grind_simp_exists(e),
            G::NormNatOfNatInst => self.grind_norm_nat_of_nat_inst(e),
            G::NormIntOfNatInst => self.grind_norm_int_of_nat_inst(e),
            G::NormInst(inst) => self.grind_norm_inst(inst, e),
        }
    }

    /// `Lean.Meta.Grind.unfoldReducibleSimproc`: `Sym.unfoldReducibleStep e`.
    fn grind_unfold_reducible(&mut self, e: Expr) -> R<Step> {
        if !self.is_unfold_reducible_app(e) {
            return Ok(Step::Continue(None));
        }
        let Some(v) = self.m.unfold_definition(e)? else {
            return Ok(Step::Continue(None));
        };
        Ok(Step::Visit(SRes::same(v)))
    }

    /// `Lean.Meta.Grind.reducePreMatchCond`.
    fn grind_reduce_pre_match_cond(&mut self, e: Expr) -> Step {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Step::Continue(None);
        };
        if args.len() == 1 && c == self.m.n("Lean.Grind.PreMatchCond") {
            Step::Done(SRes::same(e))
        } else {
            Step::Continue(None)
        }
    }

    /// `Lean.Meta.Grind.reduceSimpMatchDiscrsOnly`.
    fn grind_reduce_simp_match_discrs_only(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        if args.len() != 2 || c != self.m.n("Lean.Grind.simpMatchDiscrsOnly") {
            return Ok(Step::Continue(None));
        }
        let m = args[1];
        let (mf, margs_len) = {
            let st = self.m.st_ref();
            (st.app_fn(m), st.app_nargs(m))
        };
        let Some(decl_name) = self.m.st_ref().const_name(mf) else {
            return Ok(Step::Done(SRes::same(e)));
        };
        let Some(mi) = self.m.info().matchers.get(&decl_name).map(|m| m.to_owned()) else {
            return Ok(Step::Done(SRes::same(e)));
        };
        let arity = mi.num_params as usize + 1 + mi.num_discrs as usize + mi.alt_num_params.len();
        if margs_len < arity {
            return Ok(Step::Done(SRes::same(e)));
        }
        if let Some(r) = self.simp_match_discrs(ctx, &mi, m)? {
            let ty = self.m.infer(r.expr)?;
            let u = self.m.get_level(ty)?;
            let marked = self.mk_const_app("Lean.Grind.simpMatchDiscrsOnly", &[u], &[ty, r.expr]);
            return Ok(Step::Done(SRes { expr: marked, proof: r.proof, cache: r.cache }));
        }
        Ok(Step::Done(SRes::same(e)))
    }

    fn const_levels_vec(&self, f: Expr) -> SmallVec<[Level; 4]> {
        match self.m.st_ref().get(f) {
            E::Const(_, us) => SmallVec::from_slice(self.m.st_ref().lv.list_get(us)),
            _ => unreachable!("const_levels_vec on non-Const"),
        }
    }

    fn mk_not_expr(&mut self, p: Expr) -> Expr {
        let not_n = self.m.k().not;
        let not_c = self.m.st().cnst(not_n, &[]);
        self.m.st().app(not_c, p)
    }

    fn mk_grind_and_expr(&mut self, a: Expr, b: Expr) -> Expr {
        let and_n = self.m.k().and;
        let and_c = self.m.st().cnst(and_n, &[]);
        self.m.st().apps(and_c, &[a, b])
    }

    fn mk_or_expr(&mut self, a: Expr, b: Expr) -> Expr {
        let or_n = self.m.k().or;
        let or_c = self.m.st().cnst(or_n, &[]);
        self.m.st().apps(or_c, &[a, b])
    }

    fn mk_nat_add_expr(&mut self, a: Expr, b: Expr) -> Expr {
        let nat_n = self.m.k().nat;
        let nat = self.m.st().cnst(nat_n, &[]);
        let inst = self.mk_grind_arith_inst(GrindArithInst::NatAdd);
        let z = LevelStore::ZERO;
        self.mk_const_app("HAdd.hAdd", &[z, z, z], &[nat, nat, nat, inst, a, b])
    }

    fn mk_nat_le_expr(&mut self, a: Expr, b: Expr) -> Expr {
        let nat_n = self.m.k().nat;
        let nat = self.m.st().cnst(nat_n, &[]);
        let inst = self.mk_const_app("instLENat", &[], &[]);
        self.mk_const_app("LE.le", &[LevelStore::ZERO], &[nat, inst, a, b])
    }

    fn mk_int_add_expr(&mut self, a: Expr, b: Expr) -> Expr {
        let int_n = self.m.k().int;
        let int = self.m.st().cnst(int_n, &[]);
        let inst = self.mk_grind_arith_inst(GrindArithInst::IntAdd);
        let z = LevelStore::ZERO;
        self.mk_const_app("HAdd.hAdd", &[z, z, z], &[int, int, int, inst, a, b])
    }

    fn mk_int_le_expr(&mut self, a: Expr, b: Expr) -> Expr {
        let int_n = self.m.k().int;
        let int = self.m.st().cnst(int_n, &[]);
        let inst = self.mk_const_app("Int.instLEInt", &[], &[]);
        self.mk_const_app("LE.le", &[LevelStore::ZERO], &[int, inst, a, b])
    }

    fn mk_grind_arith_inst(&mut self, inst: GrindArithInst) -> Expr {
        use GrindArithInst as A;
        let z = LevelStore::ZERO;
        let nat_n = self.m.k().nat;
        let int_n = self.m.k().int;
        match inst {
            A::NatAdd => {
                let n = self.m.st().cnst(nat_n, &[]);
                let i = self.mk_const_app("instAddNat", &[], &[]);
                self.mk_const_app("instHAdd", &[z], &[n, i])
            }
            A::NatSub => {
                let n = self.m.st().cnst(nat_n, &[]);
                let i = self.mk_const_app("instSubNat", &[], &[]);
                self.mk_const_app("instHSub", &[z], &[n, i])
            }
            A::NatMul => {
                let n = self.m.st().cnst(nat_n, &[]);
                let i = self.mk_const_app("instMulNat", &[], &[]);
                self.mk_const_app("instHMul", &[z], &[n, i])
            }
            A::NatDiv => {
                let n = self.m.st().cnst(nat_n, &[]);
                let i = self.mk_const_app("Nat.instDiv", &[], &[]);
                self.mk_const_app("instHDiv", &[z], &[n, i])
            }
            // Matches Lean's `Grind/Arith/Simproc.lean`: `normNatModInst := normInst 3 Nat.mkInstMod`.
            A::NatMod => self.mk_const_app("Nat.instMod", &[], &[]),
            A::NatPow => {
                let n = self.m.st().cnst(nat_n, &[]);
                let np = self.mk_const_app("instNatPowNat", &[], &[]);
                let p = self.mk_const_app("instPowNat", &[z], &[n, np]);
                self.mk_const_app("instHPow", &[z, z], &[n, n, p])
            }
            A::IntNeg => self.mk_const_app("Int.instNegInt", &[], &[]),
            A::IntAdd => {
                let i_ty = self.m.st().cnst(int_n, &[]);
                let i = self.mk_const_app("Int.instAdd", &[], &[]);
                self.mk_const_app("instHAdd", &[z], &[i_ty, i])
            }
            A::IntSub => {
                let i_ty = self.m.st().cnst(int_n, &[]);
                let i = self.mk_const_app("Int.instSub", &[], &[]);
                self.mk_const_app("instHSub", &[z], &[i_ty, i])
            }
            A::IntMul => {
                let i_ty = self.m.st().cnst(int_n, &[]);
                let i = self.mk_const_app("Int.instMul", &[], &[]);
                self.mk_const_app("instHMul", &[z], &[i_ty, i])
            }
            A::IntDiv => {
                let i_ty = self.m.st().cnst(int_n, &[]);
                let i = self.mk_const_app("Int.instDiv", &[], &[]);
                self.mk_const_app("instHDiv", &[z], &[i_ty, i])
            }
            // Matches Lean's `Grind/Arith/Simproc.lean`: `normIntModInst := normInst 3 Int.mkInstMod`.
            A::IntMod => self.mk_const_app("Int.instMod", &[], &[]),
            A::IntPow => {
                let i_ty = self.m.st().cnst(int_n, &[]);
                let n = self.m.st().cnst(nat_n, &[]);
                let ip = self.mk_const_app("Int.instNatPow", &[], &[]);
                let p = self.mk_const_app("instPowNat", &[z], &[i_ty, ip]);
                self.mk_const_app("instHPow", &[z, z], &[i_ty, n, p])
            }
            A::NatCast => self.mk_const_app("instNatCastInt", &[], &[]),
        }
    }

    /// `Lean.Meta.Grind.pushNot`.
    fn grind_push_not(&mut self, e: Expr) -> R<Step> {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        if args.len() != 1 || c != self.m.k().not {
            return Ok(Step::Continue(None));
        }
        let p = args[0];
        if let Some((pf, pc, pargs)) = self.match_const_app(p) {
            let k = self.m.k().clone();
            if pc == k.true_ && pargs.is_empty() {
                let expr = self.m.st().cnst(k.false_, &[]);
                let proof = self.mk_const_app("Lean.Grind.not_true", &[], &[]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if pc == k.false_ && pargs.is_empty() {
                let expr = self.m.st().cnst(k.true_, &[]);
                let proof = self.mk_const_app("Lean.Grind.not_false", &[], &[]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if pc == k.and && pargs.len() == 2 {
                let (q, r) = (pargs[0], pargs[1]);
                let nq = self.mk_not_expr(q);
                let nr = self.mk_not_expr(r);
                let expr = self.mk_or_expr(nq, nr);
                let proof = self.mk_const_app("Lean.Grind.not_and", &[], &[q, r]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if pc == k.or && pargs.len() == 2 {
                let (q, r) = (pargs[0], pargs[1]);
                let nq = self.mk_not_expr(q);
                let nr = self.mk_not_expr(r);
                let expr = self.mk_grind_and_expr(nq, nr);
                let proof = self.mk_const_app("Lean.Grind.not_or", &[], &[q, r]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if pc == k.not && pargs.len() == 1 {
                let q = pargs[0];
                let proof = self.mk_const_app("Lean.Grind.not_not", &[], &[q]);
                return Ok(Step::Visit(SRes::new(q, Some(proof))));
            }
            if pc == k.eq && pargs.len() == 3 {
                let (alpha, a, b) = (pargs[0], pargs[1], pargs[2]);
                // Lean's `Expr.isProp`: syntactic `Sort 0`.
                if matches!(self.m.st_ref().get(alpha), E::Sort(l) if l == LevelStore::ZERO) {
                    let nb = self.mk_not_expr(b);
                    let expr = self.m.st().apps(pf, &[alpha, a, nb]);
                    let proof = self.mk_const_app("Lean.Grind.not_eq_prop", &[], &[a, b]);
                    return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                }
                if let Some((_, bc, bargs)) = self.match_const_app(b) && bargs.is_empty() {
                    if bc == k.bool_true {
                        let fls = self.m.st().cnst(k.bool_false, &[]);
                        let expr = self.m.st().apps(pf, &[alpha, a, fls]);
                        let proof = self.mk_const_app("Bool.not_eq_true", &[], &[a]);
                        return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                    }
                    if bc == k.bool_false {
                        let tru = self.m.st().cnst(k.bool_true, &[]);
                        let expr = self.m.st().apps(pf, &[alpha, a, tru]);
                        let proof = self.mk_const_app("Bool.not_eq_false", &[], &[a]);
                        return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                    }
                }
                return Ok(Step::Continue(None));
            }
            if pc == k.ite && pargs.len() == 5 {
                let (alpha, cond, inst, a, b) = (pargs[0], pargs[1], pargs[2], pargs[3], pargs[4]);
                let na = self.mk_not_expr(a);
                let nb = self.mk_not_expr(b);
                let expr = self.m.st().apps(pf, &[alpha, cond, inst, na, nb]);
                let proof = self.mk_const_app("Lean.Grind.not_ite", &[], &[cond, inst, a, b]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if pc == k.exists && pargs.len() == 2 {
                let (alpha, pred) = (pargs[0], pargs[1]);
                let b0 = self.m.st().bvar(0);
                let p_b0 = self.m.st().app(pred, b0);
                let body = self.mk_not_expr(p_b0);
                let a_name = self.m.n("a");
                let expr = self.m.st().pi(a_name, BI::Default, alpha, body);
                let u = self.m.get_level(alpha)?;
                let proof = self.mk_const_app("Lean.Grind.not_exists", &[u], &[alpha, pred]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if pc == k.le_le && pargs.len() == 4 {
                let (alpha, a, b) = (pargs[0], pargs[2], pargs[3]);
                if let Some((_, ac, aargs)) = self.match_const_app(alpha) && aargs.is_empty() {
                    if ac == k.int {
                        let one = self.int_lit_expr(BigInt::from(1));
                        let b1 = self.mk_int_add_expr(b, one);
                        let expr = self.mk_int_le_expr(b1, a);
                        let proof = self.mk_const_app("Int.not_le_eq", &[], &[a, b]);
                        return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                    }
                    if ac == k.nat {
                        let one = self.nat_expr(BigUint::from(1u32));
                        let b1 = self.mk_nat_add_expr(b, one);
                        let expr = self.mk_nat_le_expr(b1, a);
                        let proof = self.mk_const_app("Nat.not_le_eq", &[], &[a, b]);
                        return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                    }
                }
                return Ok(Step::Continue(None));
            }
        }
        if let E::Pi(n, bi, alpha, b) = self.m.st_ref().get(p) {
            if self.m.st_ref().ex.closed(b) && self.m.is_prop(alpha)? {
                let nb = self.mk_not_expr(b);
                let expr = self.mk_grind_and_expr(alpha, nb);
                let proof = self.mk_const_app("Lean.Grind.not_implies", &[], &[alpha, b]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            let p_lam = self.m.st().lam(n, bi, alpha, b);
            let nb = self.mk_not_expr(b);
            let not_p = self.m.st().lam(n, bi, alpha, nb);
            let u = self.m.get_level(alpha)?;
            let expr = self.mk_const_app("Exists", &[u], &[alpha, not_p]);
            let proof = self.mk_const_app("Lean.Grind.not_forall", &[u], &[alpha, p_lam]);
            return Ok(Step::Visit(SRes::new(expr, Some(proof))));
        }
        Ok(Step::Continue(None))
    }

    fn is_bool_eq_target(&self, c: Name) -> bool {
        let names = &self.m.st_ref().names;
        match names.last_str(c) {
            Some("decide") => {
                let p = names.prefix(c);
                names.last_str(p) == Some("Decidable") && names.prefix(p) == Name::ANON
            }
            Some("and" | "or" | "not") => {
                let p = names.prefix(c);
                names.last_str(p) == Some("Bool") && names.prefix(p) == Name::ANON
            }
            Some("beq") => {
                let p = names.prefix(c);
                names.last_str(p) == Some("BEq") && names.prefix(p) == Name::ANON
            }
            _ => false,
        }
    }

    /// `Lean.Meta.Grind.simpEq`.
    fn grind_simp_eq(&mut self, e: Expr) -> R<Step> {
        let Some((f, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        let k = self.m.k().clone();
        if args.len() != 3 || c != k.eq {
            return Ok(Step::Continue(None));
        }
        let (alpha, lhs, rhs) = (args[0], args[1], args[2]);
        if let Some((_, ac, aargs)) = self.match_const_app(alpha) && aargs.is_empty() && ac == k.bool {
            let Some(rhs_name) = self.m.st_ref().const_name(self.m.st_ref().app_fn(rhs)) else {
                return Ok(Step::Continue(None));
            };
            if rhs_name == k.bool_true || rhs_name == k.bool_false {
                return Ok(Step::Continue(None));
            }
            let Some(lhs_name) = self.m.st_ref().const_name(self.m.st_ref().app_fn(lhs)) else {
                return Ok(Step::Continue(None));
            };
            if lhs_name == k.bool_true || lhs_name == k.bool_false {
                let expr = self.m.st().apps(f, &[alpha, rhs, lhs]);
                let proof = self.mk_const_app("Lean.Grind.flip_bool_eq", &[], &[lhs, rhs]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if self.is_bool_eq_target(lhs_name) || self.is_bool_eq_target(rhs_name) {
                let tr = self.m.st().cnst(k.bool_true, &[]);
                let a = self.m.st().apps(f, &[alpha, lhs, tr]);
                let b = self.m.st().apps(f, &[alpha, rhs, tr]);
                let prop = self.m.st().prop();
                let one = self.m.st().lv.one();
                let expr = self.mk_const_app("Eq", &[one], &[prop, a, b]);
                let proof = self.mk_const_app("Lean.Grind.bool_eq_to_prop", &[], &[lhs, rhs]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            return Ok(Step::Continue(None));
        }
        if self.m.st_ref().expr_equal(lhs, rhs, false) {
            let us = self.const_levels_vec(f);
            let tru = self.m.st().cnst(k.true_, &[]);
            let proof = self.mk_const_app("eq_self", &us, &[alpha, lhs]);
            return Ok(Step::Done(SRes::new(tru, Some(proof))));
        }
        let tru = self.m.st().cnst(k.true_, &[]);
        if self.m.st_ref().expr_equal(rhs, tru, false) {
            let proof = self.mk_const_app("Lean.Grind.eq_true_eq", &[], &[lhs]);
            return Ok(Step::Done(SRes::new(lhs, Some(proof))));
        }
        let fls = self.m.st().cnst(k.false_, &[]);
        if self.m.st_ref().expr_equal(rhs, fls, false) {
            let expr = self.mk_not_expr(lhs);
            let proof = self.mk_const_app("Lean.Grind.eq_false_eq", &[], &[lhs]);
            return Ok(Step::Visit(SRes::new(expr, Some(proof))));
        }
        Ok(Step::Continue(None))
    }

    /// `Lean.Meta.Grind.simpOr`.
    fn grind_simp_or(&mut self, e: Expr) -> Step {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Step::Continue(None);
        };
        let k = self.m.k().clone();
        if args.len() != 2 || c != k.or {
            return Step::Continue(None);
        }
        let (p, q) = (args[0], args[1]);
        if let Some((_, pc, pargs)) = self.match_const_app(p) {
            if pc == k.true_ && pargs.is_empty() {
                let proof = self.mk_const_app("true_or", &[], &[q]);
                return Step::Visit(SRes::new(p, Some(proof)));
            }
            if pc == k.false_ && pargs.is_empty() {
                let proof = self.mk_const_app("false_or", &[], &[q]);
                return Step::Visit(SRes::new(q, Some(proof)));
            }
            if pc == k.or && pargs.len() == 2 {
                let (p1, p2) = (pargs[0], pargs[1]);
                let inner = self.mk_or_expr(p2, q);
                let expr = self.mk_or_expr(p1, inner);
                let proof = self.mk_const_app("Lean.Grind.or_assoc", &[], &[p1, p2, q]);
                return Step::Visit(SRes::new(expr, Some(proof)));
            }
        }
        if let Some((_, qc, qargs)) = self.match_const_app(q) {
            if qc == k.or && qargs.len() == 2 {
                let (q1, r) = (qargs[0], qargs[1]);
                if matches!(self.m.st_ref().get(p), E::Pi(..)) {
                    return Step::Continue(None);
                }
                if matches!(self.m.st_ref().get(q1), E::Pi(..)) {
                    let inner = self.mk_or_expr(p, r);
                    let expr = self.mk_or_expr(q1, inner);
                    let proof = self.mk_const_app("Lean.Grind.or_swap12", &[], &[p, q1, r]);
                    return Step::Visit(SRes::new(expr, Some(proof)));
                }
                if matches!(self.m.st_ref().get(r), E::Pi(..)) {
                    let inner = self.mk_or_expr(q1, p);
                    let expr = self.mk_or_expr(r, inner);
                    let proof = self.mk_const_app("Lean.Grind.or_swap13", &[], &[p, q1, r]);
                    return Step::Visit(SRes::new(expr, Some(proof)));
                }
                return Step::Continue(None);
            }
            if qc == k.true_ && qargs.is_empty() {
                let proof = self.mk_const_app("or_true", &[], &[p]);
                return Step::Visit(SRes::new(q, Some(proof)));
            }
            if qc == k.false_ && qargs.is_empty() {
                let proof = self.mk_const_app("or_false", &[], &[p]);
                return Step::Visit(SRes::new(p, Some(proof)));
            }
        }
        Step::Continue(None)
    }

    /// `Lean.Meta.Grind.simpDIte`.
    fn grind_simp_dite(&mut self, e: Expr) -> Step {
        let Some((f, c, args)) = self.match_const_app(e) else {
            return Step::Continue(None);
        };
        if args.len() != 5 || c != self.m.k().dite {
            return Step::Continue(None);
        }
        let (alpha, cond, inst, a, b) = (args[0], args[1], args[2], args[3], args[4]);
        let E::Lam(_, _, _, a_body) = self.m.st_ref().get(a) else {
            return Step::Continue(None);
        };
        if !self.m.st_ref().ex.closed(a_body) {
            return Step::Continue(None);
        }
        let E::Lam(_, _, _, b_body) = self.m.st_ref().get(b) else {
            return Step::Continue(None);
        };
        if !self.m.st_ref().ex.closed(b_body) {
            return Step::Continue(None);
        }
        let us = self.const_levels_vec(f);
        let expr = self.mk_const_app("ite", &us, &[alpha, cond, inst, a_body, b_body]);
        let proof = self.mk_const_app("dite_eq_ite", &us, &[cond, alpha, a_body, b_body, inst]);
        Step::Visit(SRes::new(expr, Some(proof)))
    }

    /// `Lean.Meta.getOfNatValue? e typeDeclName`: matches `OfNat.ofNat type n _` where `whnfD type`
    /// is headed by `typeDeclName` and `n.consumeMData` is a raw nat literal.
    fn get_of_nat_value(&mut self, e: Expr, type_decl: Name) -> R<Option<(BigUint, Expr)>> {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(None);
        };
        if args.len() != 3 || c != self.m.k().of_nat {
            return Ok(None);
        }
        let ty = self.m.with_transparency(T::Default, |m| m.whnf(args[0]))?;
        let tf = self.m.st_ref().app_fn(ty);
        if self.m.st_ref().const_name(tf) != Some(type_decl) {
            return Ok(None);
        }
        let lit = consume_mdata(self.m.st_ref(), args[1]);
        let val = match self.m.st_ref().get(lit) {
            E::Nat(k) => BigUint::from(k),
            E::BigNat(i) => self.m.st_ref().ex.bignats[i as usize].clone(),
            _ => return Ok(None),
        };
        Ok(Some((val, ty)))
    }

    /// `Lean.Meta.getNatValue? e`.
    fn get_nat_value(&mut self, e: Expr) -> R<Option<BigUint>> {
        let e = consume_mdata(self.m.st_ref(), e);
        match self.m.st_ref().get(e) {
            E::Nat(k) => return Ok(Some(BigUint::from(k))),
            E::BigNat(i) => return Ok(Some(self.m.st_ref().ex.bignats[i as usize].clone())),
            _ => {}
        }
        let nat = self.m.k().nat;
        Ok(self.get_of_nat_value(e, nat)?.map(|(n, _)| n))
    }

    /// `Lean.Meta.getIntValue? e`.
    fn get_int_value(&mut self, e: Expr) -> R<Option<BigInt>> {
        let int = self.m.k().int;
        if let Some((n, _)) = self.get_of_nat_value(e, int)? {
            return Ok(Some(BigInt::from(n)));
        }
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(None);
        };
        if args.len() == 3 && c == self.m.k().neg_neg {
            if let Some((n, _)) = self.get_of_nat_value(args[2], int)? {
                return Ok(Some(-BigInt::from(n)));
            }
        }
        Ok(None)
    }

    /// `Lean.Meta.isConstructorApp?` (including `litToCtor` for `Nat`, `Int`, and `Fin` literals).
    fn is_constructor_app_lit(&mut self, e: Expr) -> R<Option<Name>> {
        let e = self.m.instantiate_mvars(e);
        if let Some(n) = self.get_nat_value(e)? {
            let ctor = if n == BigUint::from(0u32) { self.m.k().nat_zero } else { self.m.k().nat_succ };
            return Ok(self.m.find(ctor).is_some_and(|i| matches!(i.kind, Kind::Ctor { .. })).then_some(ctor));
        }
        if let Some(n) = self.get_int_value(e)? {
            let ctor = if n < BigInt::from(0) { self.m.k().int_neg_succ } else { self.m.k().int_of_nat };
            return Ok(self.m.find(ctor).is_some_and(|i| matches!(i.kind, Kind::Ctor { .. })).then_some(ctor));
        }
        let fin = self.m.n("Fin");
        if let Some((_, ty)) = self.get_of_nat_value(e, fin)? {
            if let E::App(_, bound) = self.m.st_ref().get(ty) {
                let bound = self.m.with_transparency(T::Default, |m| m.whnf(bound))?;
                if let Some(m) = self.get_nat_value(bound)? && m > BigUint::from(0u32) {
                    let ctor = self.m.n("Fin.mk");
                    return Ok(self.m.find(ctor).is_some_and(|i| matches!(i.kind, Kind::Ctor { .. })).then_some(ctor));
                }
            }
        }
        let (f, nargs) = {
            let st = self.m.st_ref();
            (st.app_fn(e), st.app_nargs(e))
        };
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let Some(Kind::Ctor { nparams, nfields, .. }) = self.m.find(c).map(|i| &i.kind) else { return Ok(None) };
        Ok((nargs as u32 == *nparams + *nfields).then_some(c))
    }

    /// `Lean.Meta.Grind.reduceCtorEqCheap`.
    fn grind_reduce_ctor_eq_cheap(&mut self, e: Expr) -> R<Step> {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        if args.len() != 3 || c != self.m.k().eq {
            return Ok(Step::Continue(None));
        }
        let Some(c1) = self.is_constructor_app_lit(args[1])? else {
            return Ok(Step::Continue(None));
        };
        let Some(c2) = self.is_constructor_app_lit(args[2])? else {
            return Ok(Step::Continue(None));
        };
        if c1 == c2 {
            return Ok(Step::Continue(None));
        }
        let fls = self.mk_const_app("False", &[], &[]);
        let saved = self.m.lctx();
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, e, None, BI::Default, false);
        let old = self.m.transparency();
        self.m.set_transparency(T::Default);
        let lam = self.mk_no_confusion(fls, h).and_then(|val| self.m.mk_lambda(&[h], val));
        self.m.set_transparency(old);
        self.m.set_lctx(saved);
        let proof = self.mk_const_app("eq_false'", &[], &[e, lam?]);
        self.m.draw_lean_fresh(2);
        Ok(Step::Done(SRes::new(fls, Some(proof))))
    }

    fn is_forall_or_not(&mut self, e: Expr) -> Option<(Name, Expr, Expr)> {
        match self.m.st_ref().get(e) {
            E::Pi(n, _, d, b) => Some((n, d, b)),
            E::App(f, a) if matches!(self.m.st_ref().get(f), E::Const(c, _) if c == self.m.k().not) => {
                let an = self.m.n("a");
                let false_n = self.m.k().false_;
                let fls = self.m.st().cnst(false_n, &[]);
                Some((an, a, fls))
            }
            _ => None,
        }
    }

    /// `Lean.Meta.Grind.forallImpAnd?`.
    fn forall_imp_and(&mut self, e: Expr) -> R<Option<(Expr, Expr, Expr)>> {
        if !self.is_forall_imp_and_candidate(e) {
            return Ok(None);
        }
        let Some((lhs, rhs, Some(h), true)) = self.forall_imp_and_go(e)? else {
            return Ok(None);
        };
        Ok(Some((lhs, rhs, h)))
    }

    fn is_forall_imp_and_candidate(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        if !matches!(st.get(e), E::Pi(..)) {
            return false;
        }
        let mut cur = e;
        let mut has_dep = false;
        while let E::Pi(_, _, _, b) = st.get(cur) {
            if !has_dep && st.has_loose_bvar(b, 0) {
                has_dep = true;
            }
            cur = b;
        }
        if !has_dep {
            return false;
        }
        let E::App(bf, _) = st.get(cur) else { return false };
        let E::App(bff, _) = st.get(bf) else { return false };
        matches!(st.get(bff), E::Const(c, _) if c == self.m.k().and)
    }

    fn forall_imp_and_go(&mut self, t: Expr) -> R<Option<(Expr, Expr, Option<Expr>, bool)>> {
        if let Some((_, c, args)) = self.match_const_app(t) && c == self.m.k().and && args.len() == 2 {
            return Ok(Some((args[0], args[1], None, false)));
        }
        let E::Pi(n, bi, p, rest) = self.m.st_ref().get(t) else {
            return Ok(None);
        };
        let u = self.m.get_level(p)?;
        if !self.m.st_ref().ex.closed(rest) {
            let saved = self.m.lctx();
            let x = self.m.push_local(n, p, None, bi, false);
            let rest_x = self.m.st().instantiate_rev(rest, &[x]);
            let r = (|| -> R<Option<(Expr, Expr, Option<Expr>, bool)>> {
                let Some((a, b, h_opt, _)) = self.forall_imp_and_go(rest_x)? else {
                    return Ok(None);
                };
                let lhs = self.m.mk_forall(&[x], a)?;
                let rhs = self.m.mk_forall(&[x], b)?;
                let lam_a = self.m.mk_lambda(&[x], a)?;
                let lam_b = self.m.mk_lambda(&[x], b)?;
                let h_and = self.mk_const_app("Lean.Grind.forall_and", &[u], &[p, lam_a, lam_b]);
                let Some(h) = h_opt else {
                    return Ok(Some((lhs, rhs, Some(h_and), true)));
                };
                let and_ab = self.mk_grind_and_expr(a, b);
                let lam_rest = self.m.mk_lambda(&[x], rest_x)?;
                let lam_and = self.m.mk_lambda(&[x], and_ab)?;
                let lam_h = self.m.mk_lambda(&[x], h)?;
                let h_congr = self.mk_const_app("forall_congr", &[u], &[p, lam_rest, lam_and, lam_h]);
                let mid = self.m.mk_forall(&[x], and_ab)?;
                let rhs_and = self.mk_grind_and_expr(lhs, rhs);
                let prop = self.m.st().prop();
                let one = self.m.st().lv.one();
                let h_trans = self.mk_const_app("Eq.trans", &[one], &[prop, t, mid, rhs_and, h_congr, h_and]);
                Ok(Some((lhs, rhs, Some(h_trans), true)))
            })();
            self.m.set_lctx(saved);
            r
        } else {
            let Some((a, b, h_opt, dep)) = self.forall_imp_and_go(rest)? else {
                return Ok(None);
            };
            let lhs = self.m.st().pi(n, bi, p, a);
            let rhs = self.m.st().pi(n, bi, p, b);
            let lam_a = self.m.st().lam(n, bi, p, a);
            let lam_b = self.m.st().lam(n, bi, p, b);
            let h_and = self.mk_const_app("Lean.Grind.forall_and", &[u], &[p, lam_a, lam_b]);
            let Some(h) = h_opt else {
                return Ok(Some((lhs, rhs, Some(h_and), dep)));
            };
            let and_ab = self.mk_grind_and_expr(a, b);
            let h_congr = self.mk_const_app("implies_congr_right", &[u, LevelStore::ZERO], &[p, rest, and_ab, h]);
            let mid = self.m.st().pi(n, bi, p, and_ab);
            let rhs_and = self.mk_grind_and_expr(lhs, rhs);
            let prop = self.m.st().prop();
            let one = self.m.st().lv.one();
            let h_trans = self.mk_const_app("Eq.trans", &[one], &[prop, t, mid, rhs_and, h_congr, h_and]);
            Ok(Some((lhs, rhs, Some(h_trans), dep)))
        }
    }

    /// `Lean.Meta.Grind.simpForall`.
    fn grind_simp_forall(&mut self, e: Expr) -> R<Step> {
        let E::Pi(var_name, info, d, b) = self.m.st_ref().get(e) else {
            return Ok(Step::Continue(None));
        };
        let k = self.m.k().clone();
        if self.m.st_ref().ex.closed(b) {
            let d_const = self.match_const_app(d).filter(|(_, _, a)| a.is_empty()).map(|(_, c, _)| c);
            if d_const == Some(k.true_) {
                if self.m.is_prop(b)? {
                    let proof = self.mk_const_app("Lean.Grind.true_imp_eq", &[], &[b]);
                    return Ok(Step::Done(SRes::new(b, Some(proof))));
                }
            } else if d_const == Some(k.false_) {
                if self.m.is_prop(b)? {
                    let tru = self.m.st().cnst(k.true_, &[]);
                    let proof = self.mk_const_app("Lean.Grind.false_imp_eq", &[], &[b]);
                    return Ok(Step::Done(SRes::new(tru, Some(proof))));
                }
            } else {
                let b_const = self.match_const_app(b).filter(|(_, _, a)| a.is_empty()).map(|(_, c, _)| c);
                if b_const == Some(k.true_) {
                    let u = self.m.get_level(d)?;
                    let tru = self.m.st().cnst(k.true_, &[]);
                    let proof = self.mk_const_app("implies_true", &[u], &[d]);
                    return Ok(Step::Done(SRes::new(tru, Some(proof))));
                } else if b_const == Some(k.false_) {
                    if self.m.is_prop(d)? {
                        let expr = self.mk_not_expr(d);
                        let proof = self.mk_const_app("Lean.Grind.imp_false_eq", &[], &[d]);
                        return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                    }
                } else if self.m.is_prop(d)? && self.m.is_def_eq(d, b)? {
                    let tru = self.m.st().cnst(k.true_, &[]);
                    let proof = self.mk_const_app("Lean.Grind.imp_self_eq", &[], &[d]);
                    return Ok(Step::Done(SRes::new(tru, Some(proof))));
                }
            }
        } else if let Some((_, dc, dargs)) = self.match_const_app(d) && dargs.is_empty() {
            if dc == k.true_ {
                let intro = self.mk_const_app("True.intro", &[], &[]);
                let p_true = self.m.st().instantiate_rev(b, &[intro]);
                if self.m.is_prop(p_true)? {
                    let p = self.m.st().lam(var_name, info, d, b);
                    let proof = self.mk_const_app("Lean.Grind.forall_true", &[], &[p]);
                    return Ok(Step::Done(SRes::new(p_true, Some(proof))));
                }
            } else if dc == k.false_ {
                let p = self.m.st().lam(var_name, info, d, b);
                let p_ty = self.m.infer(p)?;
                let prop = self.m.st().prop();
                let expected = self.m.st().pi(var_name, info, d, prop);
                if self.m.is_def_eq(p_ty, expected)? {
                    let tru = self.m.st().cnst(k.true_, &[]);
                    let proof = self.mk_const_app("forall_false", &[], &[p]);
                    return Ok(Step::Done(SRes::new(tru, Some(proof))));
                }
            }
        }
        // `forall_forall_or` and `forall_or_forall`
        if self.m.st_ref().app_nargs(b) == 2 {
            let (bf, right) = match self.m.st_ref().get(b) {
                E::App(bf, r) => (bf, r),
                _ => unreachable!("app_nargs == 2"),
            };
            let (bff, left) = match self.m.st_ref().get(bf) {
                E::App(bff, l) => (bff, l),
                _ => unreachable!("app_nargs == 2"),
            };
            let E::Const(bc, _) = self.m.st_ref().get(bff) else {
                return Ok(Step::Continue(None));
            };
            if bc == k.or {
                let alpha = d;
                if let Some((b_name, beta_raw, q_raw)) = self.is_forall_or_not(left) {
                    let p_raw = right;
                    let p = self.m.st().lam(var_name, info, alpha, p_raw);
                    let q_inner = self.m.st().lam(b_name, BI::Default, beta_raw, q_raw);
                    let q = self.m.st().lam(var_name, info, alpha, q_inner);
                    let beta = self.m.st().lam(var_name, info, alpha, beta_raw);
                    let u = self.m.get_level(alpha)?;
                    let saved = self.m.lctx();
                    let a = self.m.push_local(var_name, alpha, None, BI::Default, false);
                    let beta_a = self.m.st().instantiate_rev(beta_raw, &[a]);
                    let v = self.m.get_level(beta_a);
                    self.m.set_lctx(saved);
                    let v = v?;
                    let p_lifted = self.m.st().lift_loose(p_raw, 0, 1);
                    let body = self.mk_or_expr(q_raw, p_lifted);
                    let inner_pi = self.m.st().pi(b_name, BI::Default, beta_raw, body);
                    let expr = self.m.st().pi(var_name, info, alpha, inner_pi);
                    let proof = self.mk_const_app("Lean.Grind.forall_forall_or", &[u, v], &[alpha, beta, p, q]);
                    return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                }
                if let Some((b_name, beta_raw, q_raw)) = self.is_forall_or_not(right) {
                    let p_raw = left;
                    let p = self.m.st().lam(var_name, info, alpha, p_raw);
                    let q_inner = self.m.st().lam(b_name, BI::Default, beta_raw, q_raw);
                    let q = self.m.st().lam(var_name, info, alpha, q_inner);
                    let beta = self.m.st().lam(var_name, info, alpha, beta_raw);
                    let u = self.m.get_level(alpha)?;
                    let saved = self.m.lctx();
                    let a = self.m.push_local(var_name, alpha, None, BI::Default, false);
                    let beta_a = self.m.st().instantiate_rev(beta_raw, &[a]);
                    let v = self.m.get_level(beta_a);
                    self.m.set_lctx(saved);
                    let v = v?;
                    let p_lifted = self.m.st().lift_loose(p_raw, 0, 1);
                    let body = self.mk_or_expr(p_lifted, q_raw);
                    let inner_pi = self.m.st().pi(b_name, BI::Default, beta_raw, body);
                    let expr = self.m.st().pi(var_name, info, alpha, inner_pi);
                    let proof = self.mk_const_app("Lean.Grind.forall_or_forall", &[u, v], &[alpha, beta, p, q]);
                    return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                }
            }
        }
        if let Some((lhs, rhs, h)) = self.forall_imp_and(e)? {
            let expr = self.mk_grind_and_expr(lhs, rhs);
            return Ok(Step::Visit(SRes::new(expr, Some(h))));
        }
        Ok(Step::Continue(None))
    }

    /// `Lean.Meta.Grind.simpExists`.
    fn grind_simp_exists(&mut self, e: Expr) -> R<Step> {
        let Some((ex, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        let k = self.m.k().clone();
        if args.len() != 2 || c != k.exists {
            return Ok(Step::Continue(None));
        }
        let (alpha, fn_e) = (args[0], args[1]);
        let E::Lam(x, _, _, b) = self.m.st_ref().get(fn_e) else {
            return Ok(Step::Continue(None));
        };
        if self.m.st_ref().app_nargs(b) == 2 {
            let (bf, q_raw) = match self.m.st_ref().get(b) {
                E::App(bf, q) => (bf, q),
                _ => unreachable!("app_nargs == 2"),
            };
            let (bff, p_raw) = match self.m.st_ref().get(bf) {
                E::App(bff, p) => (bff, p),
                _ => unreachable!("app_nargs == 2"),
            };
            let E::Const(bc, _) = self.m.st_ref().get(bff) else {
                return Ok(Step::Continue(None));
            };
            if bc == k.or {
                let p = self.m.st().lam(x, BI::Default, alpha, p_raw);
                let q = self.m.st().lam(x, BI::Default, alpha, q_raw);
                let us = self.const_levels_vec(ex);
                let ex_p = self.m.st().apps(ex, &[alpha, p]);
                let ex_q = self.m.st().apps(ex, &[alpha, q]);
                let expr = self.mk_or_expr(ex_p, ex_q);
                let proof = self.mk_const_app("Lean.Grind.exists_or", &us, &[alpha, p, q]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            if bc == k.and {
                if self.m.st_ref().ex.closed(p_raw) {
                    let p = self.m.st().lam(x, BI::Default, alpha, q_raw);
                    let ex_p = self.m.st().apps(ex, &[alpha, p]);
                    let expr = self.mk_grind_and_expr(p_raw, ex_p);
                    let us = self.const_levels_vec(ex);
                    let proof = self.mk_const_app("Lean.Grind.exists_and_left", &us, &[alpha, p, p_raw]);
                    return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                }
                if self.m.st_ref().ex.closed(q_raw) {
                    let p = self.m.st().lam(x, BI::Default, alpha, p_raw);
                    let ex_p = self.m.st().apps(ex, &[alpha, p]);
                    let expr = self.mk_grind_and_expr(ex_p, q_raw);
                    let us = self.const_levels_vec(ex);
                    let proof = self.mk_const_app("Lean.Grind.exists_and_right", &us, &[alpha, p, q_raw]);
                    return Ok(Step::Visit(SRes::new(expr, Some(proof))));
                }
            }
        }
        if self.m.st_ref().ex.closed(b) {
            if self.m.is_prop(alpha)? {
                let expr = self.mk_grind_and_expr(alpha, b);
                let proof = self.mk_const_app("Lean.Grind.exists_prop", &[], &[alpha, b]);
                return Ok(Step::Visit(SRes::new(expr, Some(proof))));
            }
            let us = self.const_levels_vec(ex);
            let nonempty = self.mk_const_app("Nonempty", &us, &[alpha]);
            let saved = self.m.save();
            // Match `Sym.synthInstanceMeta?`: catch only `isDefEqStuck`, propagating budget and other errors.
            let inst = match self.m.synth_instance(nonempty) {
                Ok(r) => r,
                Err(ex) => {
                    self.m.restore(saved);
                    match ex.into_caught() {
                        Ok(crate::meta::Caught::Stuck) => None,
                        Ok(caught) => return Err(caught.raise()),
                        Err(runtime) => return Err(runtime.raise()),
                    }
                }
            };
            if let Some(inst) = inst {
                let proof = self.mk_const_app("Lean.Grind.exists_const", &us, &[alpha, inst, b]);
                return Ok(Step::Visit(SRes::new(b, Some(proof))));
            }
        }
        Ok(Step::Continue(None))
    }

    /// `Lean.Meta.Grind.Arith.normNatOfNatInst`.
    fn grind_norm_nat_of_nat_inst(&mut self, e: Expr) -> R<Step> {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        let k = self.m.k().clone();
        if args.len() != 3 || c != k.of_nat {
            return Ok(Step::Continue(None));
        }
        let (alpha, n, inst) = (args[0], args[1], args[2]);
        let is_norm = {
            let st = self.m.st_ref();
            st.is_const_of(alpha, k.nat)
                && matches!(st.get(n), E::Nat(_) | E::BigNat(_))
                && matches!(st.get(inst), E::App(f, a) if a == n && st.is_const_of(f, k.inst_of_nat_nat))
        };
        if is_norm {
            return Ok(Step::Done(SRes::same(e)));
        }
        let Some(val) = self.get_nat_value(e)? else {
            return Ok(Step::Continue(None));
        };
        Ok(Step::Done(SRes::same(self.nat_expr(val))))
    }

    /// `Lean.Meta.Grind.Arith.normIntOfNatInst`.
    fn grind_norm_int_of_nat_inst(&mut self, e: Expr) -> R<Step> {
        let Some((_, c, args)) = self.match_const_app(e) else {
            return Ok(Step::Continue(None));
        };
        let k = self.m.k().clone();
        if args.len() != 3 || c != k.of_nat {
            return Ok(Step::Continue(None));
        }
        let (alpha, n, inst) = (args[0], args[1], args[2]);
        let is_norm = {
            let st = self.m.st_ref();
            st.is_const_of(alpha, k.int)
                && matches!(st.get(n), E::Nat(_) | E::BigNat(_))
                && matches!(st.get(inst), E::App(f, a) if a == n && st.is_const_of(f, k.inst_of_nat))
        };
        if is_norm {
            return Ok(Step::Done(SRes::same(e)));
        }
        let Some(val) = self.get_int_value(e)? else {
            return Ok(Step::Continue(None));
        };
        Ok(Step::Done(SRes::same(self.int_lit_expr(val))))
    }

    /// `Lean.Meta.Grind.Arith.normInst`.
    fn grind_norm_inst(&mut self, kind: GrindArithInst, e: Expr) -> R<Step> {
        let inst_pos: usize = match kind {
            GrindArithInst::IntNeg | GrindArithInst::NatCast => 1,
            _ => 3,
        };
        let (f, mut args) = {
            let (f, args) = self.m.st_ref().app_args(e);
            if inst_pos >= args.len() {
                return Ok(Step::Continue(None));
            }
            (f, args)
        };
        let inst_curr = args[inst_pos];
        let inst = self.mk_grind_arith_inst(kind);
        if self.m.st_ref().expr_equal(inst, inst_curr, false) {
            return Ok(Step::Continue(None));
        }
        if !self.m.with_transparency(T::Instances, |m| m.is_def_eq(inst, inst_curr))? {
            return Ok(Step::Continue(None));
        }
        args[inst_pos] = inst;
        let out = self.m.st().apps(f, &args);
        Ok(Step::Visit(SRes::same(out)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    fn test_elab() -> Elab<Meta> {
        let mut st = Store::empty();
        let one = st.lv.one();
        let prop = st.prop();
        let type0 = st.sort(one);
        let u_name = st.names.of("u");
        let u = st.lv.param(u_name);
        let sort_u = st.sort(u);
        let b0 = st.bvar(0);
        let b1 = st.bvar(1);
        let arrow = |st: &mut Store, a: Expr, b: Expr| st.pi(Name::ANON, BI::Default, a, b);

        let prop_to_prop = arrow(&mut st, prop, prop);
        let prop_bin = {
            let r = arrow(&mut st, prop, prop);
            arrow(&mut st, prop, r)
        };
        let eq_ty = {
            let r = arrow(&mut st, b1, prop);
            let r = arrow(&mut st, b0, r);
            st.pi(Name::ANON, BI::Implicit, sort_u, r)
        };
        let exists_ty = {
            let pred = arrow(&mut st, b0, prop);
            let r = arrow(&mut st, pred, prop);
            st.pi(Name::ANON, BI::Implicit, sort_u, r)
        };

        let ax = |st: &mut Store, name: &str, lparams: Vec<Name>, ty: Expr| Const {
            name: st.names.of(name),
            lparams,
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
        };
        let bool_n = st.names.of("Bool");
        let bool_e = st.cnst(bool_n, &[]);
        let mut decls = vec![
            ax(&mut st, "True", vec![], prop),
            ax(&mut st, "False", vec![], prop),
            ax(&mut st, "Not", vec![], prop_to_prop),
            ax(&mut st, "And", vec![], prop_bin),
            ax(&mut st, "Or", vec![], prop_bin),
            ax(&mut st, "Bool", vec![], type0),
            ax(&mut st, "Bool.true", vec![], bool_e),
            ax(&mut st, "Bool.false", vec![], bool_e),
            ax(&mut st, "Nat", vec![], type0),
            ax(&mut st, "Int", vec![], type0),
            ax(&mut st, "Eq", vec![u_name], eq_ty),
            ax(&mut st, "Exists", vec![u_name], exists_ty),
        ];
        // A reducible definition `myId (x : Nat) : Nat := x` for unfoldReducibleSimproc.
        let nat_n = st.names.of("Nat");
        let nat_e = st.cnst(nat_n, &[]);
        let my_id_n = st.names.of("myId");
        let my_id_ty = arrow(&mut st, nat_e, nat_e);
        let x_n = st.names.of("x");
        let my_id_val = st.lam(x_n, BI::Default, nat_e, b0);
        decls.push(Const {
            name: my_id_n,
            lparams: vec![],
            ty: my_id_ty,
            kind: Kind::Def { value: my_id_val, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
            unsafe_: false,
        });
        let mut el = Elab::new(Meta::new(st, Env::new(decls), Default::default()));
        el.m.info.red.insert(my_id_n, Red::Reducible);
        el
    }

    #[test]
    fn classify_all_grind_simprocs() {
        let mut names = crate::name::Names::new();
        let builtin_names = [
            "Lean.Meta.Grind.unfoldReducibleSimproc",
            "Lean.Meta.Grind.reducePreMatchCond",
            "Lean.Meta.Grind.reduceSimpMatchDiscrsOnly",
            "Lean.Meta.Grind.pushNot",
            "Lean.Meta.Grind.simpEq",
            "Lean.Meta.Grind.simpOr",
            "Lean.Meta.Grind.simpDIte",
            "Lean.Meta.Grind.reduceCtorEqCheap",
            "Lean.Meta.Grind.simpForall",
            "Lean.Meta.Grind.simpExists",
            "Lean.Meta.Grind.Arith.normNatOfNatInst",
            "Lean.Meta.Grind.Arith.normIntOfNatInst",
            "Lean.Meta.Grind.Arith.normNatAddInst",
            "Lean.Meta.Grind.Arith.normNatMulInst",
            "Lean.Meta.Grind.Arith.normNatSubInst",
            "Lean.Meta.Grind.Arith.normNatDivInst",
            "Lean.Meta.Grind.Arith.normNatModInst",
            "Lean.Meta.Grind.Arith.normNatPowInst",
            "Lean.Meta.Grind.Arith.normIntNegInst",
            "Lean.Meta.Grind.Arith.normIntAddInst",
            "Lean.Meta.Grind.Arith.normIntMulInst",
            "Lean.Meta.Grind.Arith.normIntSubInst",
            "Lean.Meta.Grind.Arith.normIntDivInst",
            "Lean.Meta.Grind.Arith.normIntModInst",
            "Lean.Meta.Grind.Arith.normIntPowInst",
            "Lean.Meta.Grind.Arith.normNatCastInst",
        ];
        for n in builtin_names {
            let structured = names.of(n);
            assert!(classify_grind_simproc(&names, structured).is_some(), "expected classification for {n}");
            // Single-component escaped name `«Lean.Meta.Grind.simpEq»` must NOT collide.
            let escaped = names.str(Name::ANON, n);
            assert!(classify_grind_simproc(&names, escaped).is_none(), "single-component {n} must not collide");
        }
        let non_grind = names.of("Nat.reduceAdd");
        let expand_div = names.of("Lean.Meta.Grind.Arith.expandDiv");
        assert!(classify_grind_simproc(&names, non_grind).is_none());
        assert!(classify_grind_simproc(&names, expand_div).is_none());
    }

    #[test]
    fn push_not_and_simp_or_and_eq_match_stock() {
        let mut el = test_elab();
        let prop = el.m.st().prop();
        let pn = el.m.n("p");
        let qn = el.m.n("q");
        let p = el.m.push_local(pn, prop, None, BI::Default, false);
        let q = el.m.push_local(qn, prop, None, BI::Default, false);
        let true_n = el.m.k().true_;
        let tru = el.m.st().cnst(true_n, &[]);
        let false_n = el.m.k().false_;
        let fls = el.m.st().cnst(false_n, &[]);

        // `¬ ¬ p` -> `p`
        let not_p = el.mk_not_expr(p);
        let not_not_p = el.mk_not_expr(not_p);
        match el.grind_push_not(not_not_p).unwrap() {
            Step::Visit(r) => assert_eq!(r.expr, p),
            _ => panic!("expected Visit for ¬ ¬ p"),
        }

        // `¬ (p ∧ q)` -> `¬ p ∨ ¬ q`
        let p_and_q = el.mk_grind_and_expr(p, q);
        let not_and = el.mk_not_expr(p_and_q);
        let expected_or = {
            let np = el.mk_not_expr(p);
            let nq = el.mk_not_expr(q);
            el.mk_or_expr(np, nq)
        };
        match el.grind_push_not(not_and).unwrap() {
            Step::Visit(r) => assert_eq!(r.expr, expected_or),
            _ => panic!("expected Visit for ¬ (p ∧ q)"),
        }

        // `p = p` -> `True`
        let one = el.m.st().lv.one();
        let eq_pp = el.mk_const_app("Eq", &[one], &[prop, p, p]);
        match el.grind_simp_eq(eq_pp).unwrap() {
            Step::Done(r) => assert_eq!(r.expr, tru),
            _ => panic!("expected Done(True) for p = p"),
        }

        // `p = False` -> `¬ p`
        let eq_p_false = el.mk_const_app("Eq", &[one], &[prop, p, fls]);
        match el.grind_simp_eq(eq_p_false).unwrap() {
            Step::Visit(r) => assert_eq!(r.expr, not_p),
            _ => panic!("expected Visit(¬ p) for p = False"),
        }

        // `False ∨ p` -> `p`
        let false_or_p = el.mk_or_expr(fls, p);
        match el.grind_simp_or(false_or_p) {
            Step::Visit(r) => assert_eq!(r.expr, p),
            _ => panic!("expected Visit(p) for False ∨ p"),
        }

        // Alpha-equivalent `lhs` and `rhs` (distinct binder names/infos): `simpEq` returns `True`.
        let an = el.m.n("a");
        let bn = el.m.n("b");
        let b0 = el.m.st().bvar(0);
        let lam_a = el.m.st().lam(an, BI::Default, prop, b0);
        let lam_b = el.m.st().lam(bn, BI::Implicit, prop, b0);
        assert_ne!(lam_a, lam_b);
        let fn_ty = el.m.st().pi(Name::ANON, BI::Default, prop, prop);
        let eq_alpha = el.mk_const_app("Eq", &[one], &[fn_ty, lam_a, lam_b]);
        match el.grind_simp_eq(eq_alpha).unwrap() {
            Step::Done(r) => assert_eq!(r.expr, tru),
            _ => panic!("expected Done(True) for alpha-equivalent Eq"),
        }

        // `Decidable.decide p = Decidable.decide q` on `Bool` -> `(decide p = true) = (decide q = true)`.
        let bool_n = el.m.k().bool;
        let bool_e = el.m.st().cnst(bool_n, &[]);
        let dec_p = el.mk_const_app("Decidable.decide", &[], &[p, p]);
        let dec_q = el.mk_const_app("Decidable.decide", &[], &[q, q]);
        let eq_dec = el.mk_const_app("Eq", &[one], &[bool_e, dec_p, dec_q]);
        match el.grind_simp_eq(eq_dec).unwrap() {
            Step::Visit(r) => {
                let btrue_n = el.m.k().bool_true;
                let btrue = el.m.st().cnst(btrue_n, &[]);
                let lhs_eq = el.mk_const_app("Eq", &[one], &[bool_e, dec_p, btrue]);
                let rhs_eq = el.mk_const_app("Eq", &[one], &[bool_e, dec_q, btrue]);
                let expected = el.mk_const_app("Eq", &[one], &[prop, lhs_eq, rhs_eq]);
                assert_eq!(r.expr, expected);
            }
            _ => panic!("expected Visit for Decidable.decide equality"),
        }

        // `match_expr` cleanup strips `outParam` and `optParam` annotations at every spine step.
        let out_p_and_q = el.mk_const_app("outParam", &[], &[p_and_q]);
        let not_out_and = el.mk_not_expr(out_p_and_q);
        match el.grind_push_not(not_out_and).unwrap() {
            Step::Visit(r) => assert_eq!(r.expr, expected_or),
            _ => panic!("expected Visit for ¬ (outParam (p ∧ q))"),
        }
        let opt_fls = el.mk_const_app("optParam", &[], &[fls, fls]);
        let opt_or_p = el.mk_or_expr(opt_fls, p);
        match el.grind_simp_or(opt_or_p) {
            Step::Visit(r) => assert_eq!(r.expr, p),
            _ => panic!("expected Visit(p) for optParam False _ ∨ p"),
        }
    }

    #[test]
    fn simp_forall_and_exists_edge_cases() {
        let mut el = test_elab();
        let prop = el.m.st().prop();
        let pn = el.m.n("p");
        let qn = el.m.n("q");
        let fn_n = el.m.n("f");
        let p = el.m.push_local(pn, prop, None, BI::Default, false);
        let q = el.m.push_local(qn, prop, None, BI::Default, false);
        let bin_ty = {
            let r = el.m.st().pi(Name::ANON, BI::Default, prop, prop);
            el.m.st().pi(Name::ANON, BI::Default, prop, r)
        };
        let f = el.m.push_local(fn_n, bin_ty, None, BI::Default, false);
        let true_n = el.m.k().true_;
        let tru = el.m.st().cnst(true_n, &[]);

        // `p → True` -> `True` (must not get swallowed by d-const check!)
        let p_imp_true = el.m.st().pi(Name::ANON, BI::Default, p, tru);
        match el.grind_simp_forall(p_imp_true).unwrap() {
            Step::Done(r) => assert_eq!(r.expr, tru),
            _ => panic!("expected Done(True) for p → True"),
        }

        // `∃ _ : p, f p q` where `f` is an fvar (2-arg app with non-const head):
        // stock Lean's `ForallProp.lean:264` returns `.continue` without applying `exists_prop`.
        let fpq = el.m.st().apps(f, &[p, q]);
        let lam_fpq = el.m.st().lam(Name::ANON, BI::Default, p, fpq);
        let ex_fpq = el.mk_const_app("Exists", &[LevelStore::ZERO], &[p, lam_fpq]);
        assert!(matches!(el.grind_simp_exists(ex_fpq).unwrap(), Step::Continue(None)));

        // `∃ _ : p, q` -> `p ∧ q`
        let lam_q = el.m.st().lam(Name::ANON, BI::Default, p, q);
        let ex_pq = el.mk_const_app("Exists", &[LevelStore::ZERO], &[p, lam_q]);
        let p_and_q = el.mk_grind_and_expr(p, q);
        match el.grind_simp_exists(ex_pq).unwrap() {
            Step::Visit(r) => assert_eq!(r.expr, p_and_q),
            _ => panic!("expected Visit(p ∧ q) for ∃ _ : p, q"),
        }

        // `unfoldReducibleSimproc` unfolds `myId 7` to `7`.
        let seven = el.m.st().nat_lit(7);
        let my_id_7 = el.mk_const_app("myId", &[], &[seven]);
        assert!(el.is_unfold_reducible_app(my_id_7));
        assert!(!el.is_unfold_reducible_app(seven));
        match el.grind_unfold_reducible(my_id_7).unwrap() {
            Step::Visit(r) => assert_eq!(r.expr, seven),
            _ => panic!("expected Visit(7) for myId 7"),
        }

        // `simpExists` propagates typeclass synthesis budget errors (does not swallow non-stuck errors).
        let nonempty_n = el.m.n("Nonempty");
        let u_name = el.m.n("u");
        let u_lv = el.m.st().lv.param(u_name);
        let sort_u = el.m.st().sort(u_lv);
        let nonempty_ty = el.m.st().pi(Name::ANON, BI::Default, sort_u, prop);
        el.m.env.push(Const {
            name: nonempty_n,
            lparams: vec![u_name],
            ty: nonempty_ty,
            kind: Kind::Axiom,
            unsafe_: false,
        });
        let box_n = el.m.n("TestBox");
        let one = el.m.st().lv.one();
        let type0 = el.m.st().sort(one);
        let box_ty = el.m.st().pi(Name::ANON, BI::Default, type0, type0);
        el.m.env.push(Const {
            name: box_n,
            lparams: vec![],
            ty: box_ty,
            kind: Kind::Axiom,
            unsafe_: false,
        });
        el.m.info.classes.insert(nonempty_n, crate::info::ClassInfo::default());
        let nat_n = el.m.k().nat;
        let nat_e = el.m.st().cnst(nat_n, &[]);
        let b0 = el.m.st().bvar(0);
        let box_b0 = el.mk_const_app("TestBox", &[], &[b0]);
        let nonempty_box_b0 = el.mk_const_app("Nonempty", &[one], &[box_b0]);
        let b1 = el.m.st().bvar(1);
        let nonempty_b1 = el.mk_const_app("Nonempty", &[one], &[b1]);
        // Growing local instance `∀ (α : Type), [Nonempty (TestBox α)] → Nonempty α` exhausts `synth_max_heartbeats = 1`.
        let step_body = el.m.st().pi(Name::ANON, BI::Inst, nonempty_box_b0, nonempty_b1);
        let step_ty = el.m.st().pi(Name::ANON, BI::Default, type0, step_body);
        let step_n = el.m.n("instGrow");
        let _ = el.m.push_local(step_n, step_ty, None, BI::Inst, false);
        el.m.opts.max_heartbeats = 0;
        el.m.opts.synth_max_heartbeats = 1;
        el.m.begin_heartbeats();
        let lam_nat_p = el.m.st().lam(Name::ANON, BI::Default, nat_e, p);
        let ex_nat_p = el.mk_const_app("Exists", &[one], &[nat_e, lam_nat_p]);
        let Err(err) = el.grind_simp_exists(ex_nat_p) else {
            panic!("non-stuck synth budget error must propagate");
        };
        assert!(!err.is_runtime(), "synth budget error is converted to ordinary error and must still propagate");
    }
}
