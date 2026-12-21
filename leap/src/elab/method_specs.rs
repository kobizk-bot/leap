//! Lean's `@[method_specs]` (`Lean.Meta.MethodSpecs`): an instance whose methods are separate functions taking the
//! instance's arguments gets, on demand, the theorems `inst.op_spec` (from `opImpl.eq_def`) and `inst.op_spec_N` (from
//! `opImpl.eq_N`) phrased in terms of the class's operation, and the simprocs `reduceBEq` and `reduceOrd` rewrite
//! `a == b` and `compare a b` of constructor applications by them. The attribute's data is recorded via
//! `Record::MethodSpecs` and stored in `Info::method_specs` so imported and restored instances keep it across modules.

use super::simp::{LocalProof, LocalThm, SRes, SimpCfg, SimpCtx, Step};
use super::{Elab, err, R};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::info::MethodSpecsAttr;
use crate::meta::{Ex, msg_data::MsgData};
use crate::name::Name;
use crate::syntax::Syntax;

/// `MethodSpecsInfo`: the class, whether the specs are private, each field's implementation function and the
/// theorems `∀ xs, opImpl xs = Cls.op … (inst xs)` over the instance's universe parameters.
struct MethodSpecsInfo {
    class: Name,
    private_specs: bool,
    field_impls: Vec<(Name, Name)>,
    thms: Vec<(Name, Vec<Name>, Expr)>,
}

/// The simprocs declared by `builtin_simproc_decl` without being default simprocs that leap-elab implements: a simp
/// argument names them (`isBuiltinSimproc`).
pub(super) const BUILTIN_SIMPROC_DECLS: [&str; 3] = ["reduceBEq", "reduceOrd", "reduceCtorIdx"];

impl<C: Core> Elab<C> {
    /// The `method_specs` attribute on `inst` (`registerParametricAttribute` + `getParam`): global/local-module
    /// checks, preflight check, and persistent `Record::MethodSpecs` registration.
    pub(super) fn method_specs_attr(&mut self, inst: Name, attr: &Syntax) -> R<()> {
        super::instances::AttrKind::of(&attr.arg(0)).require_global("method_specs")?;
        if self.m.module_of(inst).is_some() {
            return self.throw_msg(crate::md![
                "Cannot add attribute `[method_specs]` to declaration `",
                MsgData::ConstName(inst), "` because it is in an imported module",
            ]);
        }
        // The attribute runs getMethodSpecsInfo in a fresh Meta context.
        let info = self.in_empty_lctx(|me| me.method_specs_info(inst))?;
        self.m.info_mut().method_specs.insert(inst, MethodSpecsAttr { class: info.class, private_specs: info.private_specs });
        self.pend_entry(crate::record::Record::MethodSpecs {
            name: inst,
            class: info.class,
            private_specs: info.private_specs,
        });
        Ok(())
    }

    /// Lean's `getMethodSpecsInfo`.
    fn method_specs_info(&mut self, inst: Name) -> R<MethodSpecsInfo> {
        let Some(c @ crate::env::Const { kind: Kind::Def { value, .. }, .. }) = self.m.find(inst).cloned() else {
            return self.throw_msg(crate::md!["`", MsgData::ConstName(inst), "` is not a definition"]);
        };
        let Some(class) = self.m.is_class(c.ty)? else {
            return self.throw_msg(crate::md![
                "expected `", MsgData::ConstName(inst), "` to be a type class instance, but its type",
                MsgData::InlineExpr(c.ty), "does not look like a class.",
            ]);
        };
        let saved = self.m.lctx();
        let r = (|| {
            let arity = self.m.forall_telescope_reducing(c.ty)?.0.len();
            self.m.set_lctx(saved.clone());
            let Some(fields) = self.m.info().structures.get(&class).map(|s| s.fields_vec()) else {
                return self.throw_msg(crate::md!["`", MsgData::ConstName(class), "` is not a structure"]);
            };
            let mut xs = Vec::new();
            let mut body = value;
            while let E::Lam(n, bi, d, b) = self.m.st_ref().get(body) {
                let d = self.m.st().instantiate_rev(d, &xs);
                xs.push(self.m.push_local(n, d, None, bi, false));
                body = b;
            }
            let body = self.m.st().instantiate_rev(body, &xs);
            let params: Vec<_> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
            let inst_e = self.m.st().cnst(inst, &params);
            let inst_e = self.m.st().apps(inst_e, &xs);
            let cls_app = self.instantiate_forall(c.ty, &xs)?;
            if xs.len() != arity || self.m.is_constructor_app(body).is_none() {
                return self.throw_msg(crate::md!["the definition of `", MsgData::ConstName(inst), "` does not have the expected shape"]);
            }
            let (cf, cargs) = self.m.st_ref().app_args(cls_app);
            let cls_us = match self.m.st_ref().get(cf) {
                E::Const(_, us) => us,
                _ => return err("method_specs: the instance's type is not a class application"),
            };
            let args = self.m.st_ref().app_args(body).1;
            let args = args[args.len().saturating_sub(fields.len())..].to_vec();
            let mut info = MethodSpecsInfo { class, private_specs: false, field_impls: Vec::new(), thms: Vec::new() };
            for (field, arg) in fields.iter().zip(args) {
                if self.m.is_proof(arg)? {
                    continue;
                }
                let arg = self.expr_eta(arg);
                let (f, ys) = self.m.st_ref().app_args(arg);
                let E::Const(impl_name, us) = self.m.st_ref().get(f) else {
                    return self.throw_msg(crate::md![
                        "field `", MsgData::Name(field.name), "` of the instance is not an application of a constant",
                    ]);
                };
                let levels = self.m.st_ref().lv.list_get(us);
                if levels != params.as_slice() {
                    let levels = MsgData::LevelList(levels.to_vec());
                    return self.throw_msg(crate::md![
                        "function `", f, "` is called with universe parameters", MsgData::indent_d(levels),
                        "\nwhich differs from the instances' universe parameters",
                        MsgData::indent_d(MsgData::LevelList(params)),
                    ]);
                }
                if ys.as_slice() != xs.as_slice() {
                    return self.throw_msg(crate::md!["function `", f, "` does not take its arguments in the same order as the instance"]);
                }
                if !self.has_exposed_body(impl_name) {
                    info.private_specs = true;
                }
                let us = self.m.st_ref().lv.list_get(cls_us).to_vec();
                let proj = self.m.st().cnst(field.proj_fn, &us);
                let proj = self.m.st().apps(proj, &cargs);
                let rhs = self.m.st().app(proj, inst_e);
                let eq = self.mk_eq(arg, rhs)?;
                let thm = self.m.mk_forall(&xs, eq)?;
                let s = self.m.save();
                // `getMethodSpecsInfo` runs at default transparency, in a realization too.
                let ok = self.m.with_transparency(crate::meta::Transparency::Default, |m| m.is_def_eq(arg, rhs)).unwrap_or(false);
                self.m.restore(s);
                if !ok {
                    return self.throw_msg(crate::md!["internal error: equation `", eq, "` does not hold definitionally"]);
                }
                info.field_impls.push((field.name, impl_name));
                info.thms.push((impl_name, c.lparams.clone(), thm));
            }
            Ok(info)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `Expr.eta`: `fun x => f x` is `f` when `x` does not occur in `f`, under nested lambdas.
    pub(super) fn expr_eta(&mut self, e: Expr) -> Expr {
        let E::Lam(n, bi, d, b) = self.m.st_ref().get(e) else { return e };
        let b2 = self.expr_eta(b);
        if let E::App(f, a) = self.m.st_ref().get(b2)
            && self.m.st_ref().get(a) == E::BVar(0)
            && !self.m.st_ref().has_loose_bvar(f, 0)
        {
            return self.m.st().lower_loose(f, 1, 1);
        }
        if b2 == b { e } else { self.m.st().lam(n, bi, d, b2) }
    }

    /// `mkSpecTheoremName`.
    fn spec_theorem_name(&mut self, inst: Name, private_specs: bool, suffix: &str) -> Name {
        let n = self.m.st().names.str(inst, suffix);
        if private_specs { self.mk_private_name(n) } else { n }
    }

    /// `isSpecThmNameFor`: the instance whose spec theorem `n` names.
    pub(super) fn spec_theorem_instance(&mut self, n: Name) -> Option<Name> {
        let s = self.m.st_ref().names.last_str(n)?.to_string();
        let p = self.m.st_ref().names.prefix(n);
        let user = self.private_to_user(p);
        for p in [p, user] {
            if self.m.find(p).is_none() { continue; }
            let Some(&data) = self.m.info().method_specs.get(&p) else { continue };
            let fields = self.m.info().structures.get(&data.class).map(|i| i.field_names.to_vec()).unwrap_or_default();
            for f in fields {
                let f = self.m.st_ref().names.display(f).to_string();
                let spec = format!("{f}_spec");
                let like = s == spec || s.strip_prefix(&format!("{spec}_")).is_some_and(|k| super::lean_meta::reserved::is_lean_nat(k.as_bytes()));
                if like && self.spec_theorem_name(p, data.private_specs, &s) == n {
                    return Some(p);
                }
            }
        }
        None
    }

    /// Lean's `genSpecs`: the spec theorems of every method of `inst`, realized under the first one's name.
    pub(super) fn gen_specs(&mut self, inst: Name) -> R<()> {
        let info = self.method_specs_info(inst)?;
        let Some(&(first, _)) = info.field_impls.first() else { return Ok(()) };
        let first = self.m.st_ref().names.display(first).to_string();
        let key = self.spec_theorem_name(inst, info.private_specs, &format!("{first}_spec"));
        if self.m.find(key).is_some() {
            if !self.contains_on_branch(key) {
                self.replay_found_realization(key);
            }
            return Ok(());
        }
        self.realize_const(inst, key, |me| {
            let info = me.method_specs_info(inst)?;
            let exporting = me.exporting();
            if info.private_specs {
                me.set_exporting(false);
            }
            let r = me.gen_specs_core(inst, &info);
            me.set_exporting(exporting);
            r
        })
    }

    fn gen_specs_core(&mut self, inst: Name, info: &MethodSpecsInfo) -> R<()> {
        let set = self.m.n("method_specs_simp");
        let mut ctx = SimpCtx::new(vec![set], SimpCfg::default());
        for (impl_name, lparams, ty) in &info.thms {
            self.add_dsimp_thm(&mut ctx, *impl_name, lparams, *ty)?;
        }
        for &(field, impl_name) in &info.field_impls {
            let field = self.m.st_ref().names.display(field).to_string();
            let Some(unfold) = self.unfold_eqn_for(impl_name, true)? else {
                return self.throw_msg(crate::md!["failed to generate unfolding theorem for ", MsgData::ConstName(impl_name)]);
            };
            let name = self.spec_theorem_name(inst, info.private_specs, &format!("{field}_spec"));
            self.rewrite_spec_thm(&mut ctx, inst, unfold, name)?;
            if let Some(eqns) = self.eqns_for(impl_name)? {
                for (i, eqn) in eqns.into_iter().enumerate() {
                    let name = self.spec_theorem_name(inst, info.private_specs, &format!("{field}_spec_{}", i + 1));
                    self.rewrite_spec_thm(&mut ctx, inst, eqn, name)?;
                }
            }
        }
        Ok(())
    }

    /// `mkDSimpTheorem (.other impl) lparams ty`: the definitional equation `ty` as a rfl theorem of `ctx`, its proof
    /// `Eq.refl` under its binders.
    fn add_dsimp_thm(&mut self, ctx: &mut SimpCtx, impl_name: Name, lparams: &[Name], ty: Expr) -> R<()> {
        let saved = self.m.lctx();
        let r = (|| {
            let (xs, body) = self.m.forall_telescope(ty);
            let (_, args) = self.m.st_ref().app_args(body);
            let refl = self.mk_eq_refl(args[1])?;
            let pf = self.m.mk_lambda(&xs, refl)?;
            Ok(self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[ty, pf]))
        })();
        self.m.set_lctx(saved);
        let proof = r?;
        let Some((keys, perm)) = self.thm_keys(proof, ctx.cfg, ctx.index_zeta_set.clone(), true)? else {
            return err("method_specs: not an equation");
        };
        let ps: Vec<_> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let ps = self.m.st().lv.list(&ps);
        let prio = super::simp::DEFAULT_PRIO;
        let thm = LocalThm { proof: LocalProof::Term(proof, ps), post: true, perm, rfl: true, backward_rfl: false, origin: crate::elab::simp_stats::Origin::decl(impl_name), keys, prio };
        self.apply_simp_entry(ctx, super::simp_args::SimpEntry::Thm(thm));
        Ok(())
    }

    /// Lean's `rewriteThm`: `dest : T'` by `Eq.mp` from `eqn : T`, `T'` what simp makes of `T`.
    fn rewrite_spec_thm(&mut self, ctx: &mut SimpCtx, inst: Name, eqn: Name, dest: Name) -> R<()> {
        let Some(c) = self.m.find(eqn).cloned() else { return Err(Ex::error(self.unknown_constant(eqn))) };
        let r = self.simp_main(ctx, c.ty)?;
        let proof = self.get_proof(r)?;
        let params: Vec<_> = c.lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let thm = self.m.st().cnst(eqn, &params);
        let value = self.mk_const_app("Eq.mp", &[crate::level::LevelStore::ZERO], &[c.ty, r.expr, proof, thm]);
        let value = self.m.instantiate_mvars(value);
        let ty = self.m.instantiate_mvars(r.expr);
        let kind = super::decl::AuxKind::Thm;
        // A realization of `inst`'s reserved name: exported as `realizeConst` gives it (a private spec theorem is
        // found through the realizations, as it is).
        let spec = crate::env::Const { name: dest, lparams: c.lparams.clone(), ty, kind: crate::env::Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false };
        let exported = self.realized_export(inst, &spec, false);
        let d = super::decl::AuxDecl { name: dest, lparams: c.lparams.clone(), ty, value, kind, exported, unsafe_: false, partial: false, check_limit: None, kernel_replacement: None, all: crate::env::Block::Alone };
        self.add_aux_decl(d, None, None)?;
        Ok(())
    }

    /// `getMethodSpecTheorems inst op`: `inst.op_spec_N` for each `N`, realized, `None` when `inst` has no
    /// `@[method_specs]`.
    fn method_spec_theorems(&mut self, inst: Name, op: &str) -> R<Option<Vec<Name>>> {
        if self.m.find(inst).is_none() { return Ok(None); }
        let Some(&data) = self.m.info().method_specs.get(&inst) else { return Ok(None) };
        let n = self.spec_theorem_name(inst, data.private_specs, &format!("{op}_spec"));
        self.realize_reserved(n)?;
        let mut thms = Vec::new();
        loop {
            let n = self.spec_theorem_name(inst, data.private_specs, &format!("{op}_spec_{}", thms.len() + 1));
            if self.m.find(n).is_none() {
                break;
            }
            thms.push(n);
        }
        Ok(Some(thms))
    }

    /// `reduceBEq` and `reduceOrd`'s `reduceMethod op`: `Cls.op α inst a b` of constructor applications `a`, `b`
    /// rewritten by the first spec theorem of `inst`'s head that applies.
    pub(super) fn reduce_method(&mut self, ctx: &mut SimpCtx, e: Expr, op: &str) -> R<Option<Step>> {
        let args = self.m.st_ref().app_args(e).1;
        let (inst, lhs, rhs) = (args[1], args[2], args[3]);
        let Some(inst) = self.m.st_ref().head_const(inst) else { return Ok(None) };
        if self.m.is_constructor_app(lhs).is_none() || self.m.is_constructor_app(rhs).is_none() {
            return Ok(None);
        }
        let Some(thms) = self.method_spec_theorems(inst, op)? else { return Ok(None) };
        for thm in thms {
            if let Some(r) = self.try_spec_theorem(ctx, e, thm)? {
                return Ok(Some(Step::Visit(r)));
            }
        }
        Ok(None)
    }

    /// `mkSimpTheoremFromConst thm` tried on `e`.
    fn try_spec_theorem(&mut self, ctx: &mut SimpCtx, e: Expr, thm: Name) -> R<Option<SRes>> {
        let n = self.m.find(thm).map_or(0, |c| c.lparams.len());
        let us: Vec<_> = (0..n).map(|_| self.m.new_lmvar()).collect();
        let c = self.m.st().cnst(thm, &us);
        let Some((_, perm)) = self.thm_keys(c, ctx.cfg, ctx.index_zeta_set.clone(), false)? else { return Ok(None) };
        let label = super::simp::ThmLabel { origin: super::simp_stats::Origin::decl(thm), prio: 1000 };
        self.try_theorem_pub(ctx, e, LocalProof::Const(thm), perm, &label)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spec_theorem_instance_accepts_underscore_digits() {
        let mut st = crate::env::Store::empty();
        let cls = st.names.of("MyCls");
        let add_field = st.names.of("add");
        let inst = st.names.of("instMyCls");
        let ty = st.prop();
        let env = crate::env::Env::new(vec![crate::env::Const {
            name: inst,
            lparams: Vec::new(),
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
        }]);
        let mut elab = Elab::new(crate::meta::Meta::new(st, env, crate::info::Info::default()));
        elab.m.info_mut().structures.insert(cls, crate::info::StructInfo {
            field_names: vec![add_field],
            fields: Vec::new(),
            parents: Vec::new(),
            resolution_order: Vec::new(),
        });
        elab.m.info_mut().method_specs.insert(inst, MethodSpecsAttr { class: cls, private_specs: false });
        let importer = elab.m.st().names.of("Importer");
        elab.new_file(importer, true);
        for suffix in ["add_spec", "add_spec_1", "add_spec_1_2"] {
            let nm = elab.m.st().names.str(inst, suffix);
            assert_eq!(elab.spec_theorem_instance(nm), Some(inst), "expected Some for {suffix}");
        }
        for suffix in ["add_spec_", "add_spec__1", "add_spec_1_", "add_spec_1__2"] {
            let nm = elab.m.st().names.str(inst, suffix);
            assert_eq!(elab.spec_theorem_instance(nm), None, "expected None for {suffix}");
        }
    }
}
