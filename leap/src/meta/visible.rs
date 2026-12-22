//! Per-module environments: a declaration of module M sees the constants and entries of M and its import closure,
//! what a build of M sees.
use super::Meta;
use crate::info::ALWAYS;
use crate::env::{Const, Kind, LazyExpr, NestedRecursors, RecRule};
use crate::expr::Expr;
use crate::modules::{Exported, ModuleSet, Modules};
use crate::name::Name;

impl crate::info::SeesEntry for Meta {
    fn sees_entry(&self, module: u32, origin: Name) -> bool {
        self.visible_entry(module, origin)
    }
}

/// Deterministic ordering of two candidate copies of a constant: higher import rank wins, breaking equal-rank
/// ties between distinct modules by component-wise module name (`level::name_cmp_root`, zero allocations), and
/// within the same module by later declaration index.
fn cmp_copy_rank(names: &crate::name::Names, modules: &Modules, rank: &[u32], a: usize, b: usize) -> std::cmp::Ordering {
    let ra = rank.get(modules.of_const(a) as usize).map_or(0, |&r| r.wrapping_add(1));
    let rb = rank.get(modules.of_const(b) as usize).map_or(0, |&r| r.wrapping_add(1));
    ra.cmp(&rb).then_with(|| {
        let ma = modules.of_const(a);
        let mb = modules.of_const(b);
        if ma == mb {
            a.cmp(&b)
        } else {
            crate::level::name_cmp_root(names, modules.name(ma), modules.name(mb))
        }
    })
}

/// Among repeated copies of a constant, pick the visible one that stands in `visible`: whole beats axiom,
/// breaking ties by [`cmp_copy_rank`].
fn select_visible_copy(
    names: &crate::name::Names,
    modules: &Modules,
    visible: &ModuleSet,
    rank: &[u32],
    copies: &[u32],
) -> Option<usize> {
    let mut best: Option<(u8, usize)> = None;
    for &raw in copies {
        let i = raw as usize;
        let tier = match modules.seen_as(visible, i, || false) {
            Some(false) => 2u8,
            Some(true) => 1u8,
            None => continue,
        };
        if best.is_none_or(|(bt, bi)| {
            tier.cmp(&bt).then_with(|| cmp_copy_rank(names, modules, rank, i, bi)).is_gt()
        }) {
            best = Some((tier, i));
        }
    }
    best.map(|(_, i)| i)
}

/// Among repeated copies of a constant, pick the one visible in the public view (`base.public`,
/// `Environment.lean:importModulesCore`'s `publicTrees`): `AsIs` beats `Axiom`, breaking ties by
/// [`cmp_copy_rank`].
fn select_public_copy(
    names: &crate::name::Names,
    modules: &Modules,
    visible: Option<&ModuleSet>,
    rank: &[u32],
    copies: &[u32],
) -> Option<(usize, Exported)> {
    let mut best: Option<(u8, usize, Exported)> = None;
    for &raw in copies {
        let i = raw as usize;
        let form = modules.public_form(i, visible);
        let tier = match form {
            Exported::AsIs => 2u8,
            Exported::Axiom => 1u8,
            Exported::Absent => continue,
        };
        if best.is_none_or(|(bt, bi, _)| {
            tier.cmp(&bt).then_with(|| cmp_copy_rank(names, modules, rank, i, bi)).is_gt()
        }) {
            best = Some((tier, i, form));
        }
    }
    best.map(|(_, i, form)| (i, form))
}

impl Meta {
    /// Whether the current declaration sees entries module `m` added.
    #[inline]
    pub fn visible_module(&self, m: u32) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| v.contains(m))
    }
    /// Whether the current declaration sees an entry module `m` added on declaration `n`, which Lean exports only
    /// at the private level when `n` is private (the simp extension's `exportEntry?`).
    #[inline]
    pub fn visible_entry(&self, m: u32, n: Name) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| self.modules.as_ref().expect("modules").sees_entry(v, m, || self.st.names.is_private(n)))
    }
    /// Which constant named `n` the current declaration sees (with `--module-env`, as a build of its module does: maybe
    /// none, or its axiom form) and whether as its axiom form, without decoding it or noting the lookup as `find` does;
    /// a decision that needs the constant's kind reads it from its record.
    #[inline]
    pub(crate) fn seen_form<const KERNEL: bool>(&self, n: Name) -> Option<(usize, bool)> {
        if !KERNEL {
            return self.seen_form_with_kind::<false>(n).map(|(i, _, axiom)| (i, axiom));
        }
        self.seen_form_slow::<KERNEL>(n)
    }

    #[inline]
    pub(crate) fn seen_form_with_kind<const KERNEL: bool>(&self, n: Name) -> Option<(usize, u8, bool)> {
        if !KERNEL {
            let stamp = (
                self.env.revision(),
                self.env.len(),
                self.env.kernel_only_len(),
                self.modules.as_ref().map_or(0, |m| m.seen_stamp()),
                self.visible_constants.as_ref().map_or(0, |v| v.unique_id()),
                (self.exported_lookup as u8) | ((self.view as u8) << 1),
            );
            let mut epoch = self.seen_cache_gen.get();
            if self.seen_cache_stamp.get() != stamp {
                epoch = self.bump_seen_cache(stamp);
            }
            let idx = (n.0.wrapping_mul(0x9E37_79B9) >> 20) as usize;
            let slot = &self.seen_cache[idx];
            let word = slot.get();
            if (word as u32) == n.0 && ((word >> 56) as u8) == epoch {
                let payload = ((word >> 32) as u32) & 0x00FF_FFFF;
                return if payload == 0x00FF_FFFF {
                    None
                } else {
                    Some(((payload >> 4) as usize, ((payload >> 1) & 7) as u8, (payload & 1) != 0))
                };
            }
            return self.seen_form_miss(n, slot, epoch);
        }
        let (i, axiom) = self.seen_form_slow::<KERNEL>(n)?;
        let tag = if axiom { Kind::AXIOM } else { self.env.kind_tag(&self.st, i) };
        Some((i, tag, axiom))
    }

    #[cold]
    #[inline(never)]
    fn bump_seen_cache(&self, stamp: (usize, usize, usize, u64, u64, u8)) -> u8 {
        self.seen_cache_stamp.set(stamp);
        let mut epoch = self.seen_cache_gen.get().wrapping_add(1);
        if epoch == 0 {
            for slot in self.seen_cache.iter() {
                slot.set(0);
            }
            epoch = 1;
        }
        self.seen_cache_gen.set(epoch);
        epoch
    }

    #[inline(never)]
    fn seen_form_miss(&self, n: Name, slot: &std::cell::Cell<u64>, epoch: u8) -> Option<(usize, u8, bool)> {
        match self.seen_form_slow::<false>(n) {
            Some((i, axiom)) => {
                let tag = if axiom { Kind::AXIOM } else { self.env.kind_tag(&self.st, i) };
                if i < ((1 << 20) - 1) {
                    let payload = ((i as u32) << 4) | (((tag & 7) as u32) << 1) | (axiom as u32);
                    slot.set(u64::from(n.0) | (u64::from(payload) << 32) | (u64::from(epoch) << 56));
                }
                Some((i, tag, axiom))
            }
            None => {
                slot.set(u64::from(n.0) | (0x00FF_FFFFu64 << 32) | (u64::from(epoch) << 56));
                None
            }
        }
    }

    /// The constant slot and export form of `n` in the current module's public view (`base.public`).
    /// When multiple modules define `n` (`self.env.copies(n)`), `self.env.index_of(n)` may point to a
    /// privately imported copy that outranks a publicly imported one in the private view; the public
    /// view still resolves `n` from the publicly imported copies (`Environment.lean:importModulesCore`).
    pub(crate) fn public_slot_form(&self, n: Name) -> Option<(usize, Exported)> {
        let i = self.env.index_of(n)?;
        let Some(modules) = self.modules.as_ref() else {
            return Some((i, Exported::AsIs));
        };
        let view = self.visible_constants.as_ref();
        let Some(copies) = self.env.copies(n) else {
            let form = modules.public_form(i, view);
            return (form != Exported::Absent).then_some((i, form));
        };
        if modules.current == Some(modules.of_const(i)) {
            let form = modules.public_form(i, view);
            return (form != Exported::Absent).then_some((i, form));
        }
        select_public_copy(&self.st.names, modules, view, &self.import_rank, copies)
    }

    #[inline(never)]
    fn seen_form_slow<const KERNEL: bool>(&self, n: Name) -> Option<(usize, bool)> {
        let i = self.env.index_of(n)?;
        if self.is_kernel_only(i) {
            return KERNEL.then_some((i, false));
        }
        let modules = || self.modules.as_ref().expect("modules");
        if self.exported_lookup {
            return match self.public_slot_form(n)? {
                (j, Exported::AsIs) => Some((j, false)),
                (j, Exported::Axiom) => Some((j, true)),
                (_, Exported::Absent) => None,
            };
        }
        let axiom = match &self.visible_constants {
            None => false,
            Some(v) => modules().seen_as(v, i, || self.env.kind_tag(&self.st, i) == Kind::AXIOM)?,
        };
        // A definition in the native public scope: its axiom when its module exports it as one.
        if self.view == super::View::Public && !axiom
            && self.env.kind_tag(&self.st, i) == Kind::DEFINITION
            && let Some((j, Exported::Axiom)) = self.public_slot_form(n)
        {
            return Some((j, true));
        }
        Some((i, axiom))
    }
    /// The `i`-th constant, or its axiom form.
    #[inline]
    pub(crate) fn materialized(&self, i: usize, axiom: bool) -> &crate::env::Const {
        let c = self.env.at(&self.st, i);
        if !axiom { return c; }
        self.modules.as_ref().expect("modules").axiom_form(i, c).expect("an axiom export's constant")
    }

    /// Mark the installation of the asynchronous theorem `n` as one whose `commitConst` was never reached.
    pub(crate) fn abandon_commit(&mut self, n: crate::name::Name) {
        let i = self.env.index_of(n).expect("the abandoned theorem's installation");
        self.env.mark_commit_abandoned(i);
    }
    /// Whether installation `i` is an asynchronous theorem whose `commitConst` was never reached.
    pub(crate) fn is_commit_abandoned(&self, i: usize) -> bool {
        self.env.is_commit_abandoned(i)
    }
    /// The declaring module adds only `Declaration.getNames` to its elaboration environment. After import, its
    /// private module data brings the other kernel constants into the elaboration environment as well.
    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.env.is_kernel_only(i)
            && self.modules.as_ref().is_none_or(|modules| modules.current == Some(modules.of_const(i)))
    }
    /// The modules the current declaration sees (after `enter_module`), each with whether it sees the module's private
    /// part: Lean code run for it sees their entries at that level.
    pub fn module_view(&self) -> Vec<(Name, bool)> {
        self.modules.as_ref().expect("modules").view(self.visible.as_ref().expect("module_view before enter_module"))
    }
    /// [`Meta::module_view`] in the order of the current module's imports (`Modules::import_order`).
    pub fn module_import_order(&self) -> Vec<(Name, bool)> {
        let modules = self.modules.as_ref().expect("modules");
        modules.import_order(modules.current.expect("module_import_order before enter_module"), self.visible.as_ref().expect("module_import_order before enter_module"))
    }
    /// The well-founded-recursion equation information of function `n` (Lean's `WF.eqnInfoExt`), if it has some.
    pub fn wf_eqn_info(&self, n: Name) -> Option<&crate::env::WfEqnInfo> {
        self.env.wf_get(&self.st, n)
    }
    /// The structural-recursion equation information of function `n` (Lean's `Structural.eqnInfoExt`), if it has some.
    pub fn structural_eqn_info(&self, n: Name) -> Option<&crate::env::StructuralEqnInfo> {
        self.env.structural_get(&self.st, n)
    }
    /// Lean's `hasExposedBody`: whether `n` has its value in the current environment's public view.
    pub fn has_exposed_body(&self, n: Name) -> bool {
        if let Some(entry) = self.aux.entry(n) {
            self.find_aux(entry);
            return entry.get(self.is_export_module()).is_some_and(|c| c.has_value());
        }
        if self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| !ms.is_module(c))) {
            return self.find(n).is_some_and(|c| c.has_value());
        }
        if self.env.index_of(n).is_none() {
            return self.pending_nested(n, true).is_some_and(|c| c.has_value());
        }
        let Some((i, form)) = self.public_slot_form(n) else { return false };
        form == Exported::AsIs && self.env.at(&self.st, i).has_value()
    }
    /// Lean's `env.isExporting`, which only a `module` file's environment takes on (`setExporting`): its public scope
    /// sees the public environment.
    pub fn public_scope(&self) -> bool {
        self.exporting && self.is_export_module()
    }

    pub(super) fn is_export_module(&self) -> bool {
        self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| ms.is_module(c)))
    }
    /// Lean's `getDefaultInstances`: the default instances of `class` with their priorities, oldest first; in the
    /// public scope only those the public environment has, so that a privately imported one does not leak into it.
    pub fn default_instances(&self, class: Name) -> Vec<(Name, u32)> {
        let defs = self.info.default_instances_of(class);
        if self.public_scope() {
            defs.into_iter().filter(|&(n, _)| self.contains_public(n)).collect()
        } else {
            defs
        }
    }
    /// Lean's `contains` in the public environment: an axiom export exists even without an exposed body. A
    /// constant the current declaration added (not indexed until it ends) is public unless private, as `addDecl`
    /// exports it.
    pub fn contains_public(&self, n: Name) -> bool {
        if !self.contains(n) {
            return false;
        }
        if let Some(entry) = self.aux.entry(n) {
            return entry.get(self.is_export_module()).is_some();
        }
        if self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| !ms.is_module(c))) { return true; }
        if self.env.index_of(n).is_none() {
            return self.pending_nested(n, true).is_some();
        }
        self.public_slot_form(n).is_some()
    }
    /// Add a constant the elaboration of a command made (Lean's `addDecl`), for the rest of the run: its terms are
    /// persisted, `find` sees it at once, and with the snapshot's modules it is a constant of the current module,
    /// which importers not seeing that module's private part see as `export` says.
    /// Lean's `addDecl` of an inductive block (its types and constructors, `Kind::Induct`'s flags placeholders): the
    /// kernel checks it at once, and its types with the kernel's flags, its constructors and the kernel's recursors
    /// (their binders named as Lean's kernel names them) are added as `add_const` adds constants. Errs without a
    /// kernel, and with the kernel's error.
    /// The module's constants before the block are declared first, as Lean's `addDecl` has checked them at their
    /// commands.
    pub fn declare_inductive(&mut self, block: &[Const], nested: NestedRecursors) -> Result<(), String> {
        let mut names = rustc_hash::FxHashSet::default();
        for c in block {
            if !names.insert(c.name) || self.find(c.name).is_some() {
                return Err(format!("(kernel) constant has already been declared '{}'", self.st.names.display(c.name)));
            }
        }
        self.select_kernel_branch();
        let Some(kernel) = self.kernel.as_mut() else {
            self.kernel_missed = true;
            return Err("no kernel".into());
        };
        let before: Vec<Const> = self.kernel_pending.iter().filter_map(|&n| self.env.get(&self.st, n).cloned()).collect();
        kernel.check(&self.st, &self.env, &before.iter().collect::<Vec<_>>())?;
        // Raw inductive blocks take addDecl’s synchronous path and retain their kernel form in the export.
        let mut checked = kernel.inductive(&mut self.st, &self.env, block)?;
        self.name_inductive_recursors(&mut checked)?;
        for c in checked {
            let kernel_only = nested == NestedRecursors::Kernel && matches!(c.kind, Kind::Rec { .. })
                && !block.iter().any(|decl| matches!(decl.kind, Kind::Induct { .. })
                    && self.st.names.find_str(decl.name, "rec") == Some(c.name));
            let i = self.env.len();
            self.add_const(c, if kernel_only { Exported::Absent } else { Exported::AsIs });
            if kernel_only {
                self.env.mark_kernel_only(i);
            }
        }
        self.kernel_pending.clear();
        Ok(())
    }
    pub fn add_const(&mut self, c: Const, export: Exported) {
        self.add_const_inner(c, export, None, None);
    }
    /// Add a refused preliminary constant for elaboration while recording `held` as the kernel's replacement axiom.
    pub fn add_const_with_held(&mut self, c: Const, export: Exported, held: Const) {
        self.add_const_inner(c, export, Some(held), None);
    }
    pub(crate) fn add_theorem_signature(&mut self, c: Const, export: Exported, proof: crate::env::Proof) -> usize {
        let i = self.env.len();
        assert!(matches!(c.kind, Kind::Thm { value: LazyExpr::Pending(index), .. } if index == i));
        self.add_const_inner(c, export, None, Some(proof));
        i
    }

    pub(crate) fn finish_theorem(&mut self, i: usize) -> bool {
        let committed = self.env.complete_proof(&self.st, i);
        if committed && let Some(kernel) = &mut self.kernel {
            self.kernel_pending.push(self.env.name_at(i));
            kernel.published(&self.st, &self.env, i);
        }
        committed
    }

    fn add_const_inner(&mut self, c: Const, export: Exported, held: Option<Const>, proof: Option<crate::env::Proof>) {
        self.environment_generation += 1;
        let kind = match c.kind {
            Kind::Def { value, hints, all, partial } => {
                let value = self.st.persist(value).expect("the persistent segment is full");
                Kind::Def { value, hints, all, partial }
            }
            Kind::Thm { value, all } => {
                let value = if let Some(e) = value.get_ready() {
                    LazyExpr::ready(self.st.persist(e).expect("the persistent segment is full"))
                } else {
                    value
                };
                Kind::Thm { value, all }
            }
            Kind::Opaque { value, all } => {
                let value = self.st.persist(value).expect("the persistent segment is full");
                Kind::Opaque { value, all }
            }
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let rules = rules.into_iter().map(|r| RecRule { rhs: self.st.persist(r.rhs).expect("the persistent segment is full"), ..r }).collect();
                Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
            }
            k => k,
        };
        let ty = self.st.persist(c.ty).expect("the persistent segment is full");
        let c = Const { ty, kind, ..c };
        // A recursive function's provisional axiom lives in the declaration overlay. Publishing its
        // definition must replace that lookup too, while earlier checkpoints retain their axiom.
        if self.aux.entry(c.name).is_some() {
            self.aux.push(c.clone(), export);
        }
        let pending = proof.is_some();
        if !pending && self.kernel.is_some() {
            self.kernel_pending.push(c.name);
        }
        // A name a module outside this one's import closure also defines (Lean allows that): both constants kept. So
        // too a constant of an environment the Lean code the engine works for went back from, which other environments
        // still have (`branch_view`).
        let i = match self.env.index_of(c.name) {
            Some(_) if self.branch_hides(c.name) => self.env.push_repeated_with_proof(c.clone(), proof),
            Some(j) if !self.sees_const(j) => {
                self.env.push_repeated_with_proof(c.clone(), proof)
            }
            _ => self.env.push_with_proof(c.clone(), proof),
        };
        if self.environment_limit != usize::MAX { self.environment_limit = self.env.len(); }
        if let Some(modules) = &mut self.modules {
            let m = modules.current.expect("add_const outside a module");
            modules.push_const(m, i, &c, export);
        }
        self.branch_take_up(c.name);
        if !pending && let Some(kernel) = &mut self.kernel {
            match held {
                Some(mut axiom) => {
                    axiom.ty = self.st.persist(axiom.ty).expect("the persistent segment is full");
                    kernel.published_held(&self.st, &self.env, i, axiom);
                }
                None => kernel.published(&self.st, &self.env, i),
            }
        }
    }
    /// Register an artifact-backed constant lazily during `Zygote::install` (`restore_artifact`) without decoding its
    /// terms or constant record.
    pub(crate) fn add_lazy_const(&mut self, name: Name, source: (u32, u32), lparams: u32, export: Exported) {
        self.environment_generation += 1;
        let i = match self.env.index_of(name) {
            Some(_) if self.branch_hides(name) => self.env.push_repeated_lazy(name, source, lparams),
            Some(j) if !self.sees_const(j) => self.env.push_repeated_lazy(name, source, lparams),
            _ => self.env.push_lazy(name, source, lparams),
        };
        if self.environment_limit != usize::MAX { self.environment_limit = self.env.len(); }
        if let Some(modules) = &mut self.modules {
            let m = modules.current.expect("add_lazy_const outside a module");
            modules.push_lazy_const(m, i, export);
        }
        self.branch_take_up(name);
        if let Some(kernel) = &mut self.kernel {
            kernel.published(&self.st, &self.env, i);
        }
    }
    /// `c`, the module's checked constant of its name, in place of the installation the module's elaboration had
    /// (a refused declaration's preliminary constant): the modules after it see `c`.
    pub fn install_checked_const(&mut self, c: Const) {
        let old = self.env.index_of(c.name).expect("the module's constant of the name");
        let i = self.env.push_repeated(c.clone());
        self.env.unlist(c.name, |j| j != old);
        if let Some(modules) = &mut self.modules {
            modules.replace_const(old, i, &c);
        }
        self.environment_generation += 1;
    }
    /// Result of validating a stand-in module's adoption of an already-installed constant from its import closure.
    ///
    /// Separates duplicate realization identity (`Def`/`Opaque`/`Thm`), stock `subsumesInfo` (`(Axiom, Thm)` and
    /// `isPropCheap`-guarded `(Axiom, Axiom)`), and private/public view safety so an unchecked incoming proof/body is
    /// never serialized or installed and a private body is never exposed through a weaker export.
    /// Whether `a` (from `a_owner`) and `b` (from `b_owner`) agree by Lean's `Expr` equality (`subsumesInfo`:
    /// counting metadata and `let`'s `nonDep`, ignoring binder names and infos), falling back to `alpha_eq`
    /// (modulo metadata and `nonDep`) only when either side comes from a lossy binary reference export
    /// (`LeapExport/Basic.lean`'s `removeMData`).
    fn const_expr_eq(
        &self,
        a: Expr,
        a_owner: Option<u32>,
        b: Expr,
        b_owner: Option<u32>,
        lossy_extra: bool,
    ) -> bool {
        let lossy = lossy_extra
            || self.modules.as_ref().is_some_and(|ms| {
                a_owner.is_some_and(|m| ms.is_lossy(m)) || b_owner.is_some_and(|m| ms.is_lossy(m))
            });
        if lossy {
            alpha_eq(&self.st, a, b, &mut Default::default())
        } else {
            self.st.expr_eqv(a, b)
        }
    }

    /// Whether incoming type `a` (from `a_owner`, lossy if `lossy_extra` or `modules.is_lossy(a_owner)`) matches
    /// installed slot `i` (`k_ty`, owned by `of_const(i)`), comparing by Lean's `Expr` equality when both sides are
    /// lossless and also against every loaded lossless adopter's recorded exact type when `of_const(i)` is lossy.
    fn matches_slot_ty(
        &self,
        loaded: Option<&ModuleSet>,
        i: usize,
        k_ty: Expr,
        a: Expr,
        a_owner: Option<u32>,
        lossy_extra: bool,
    ) -> bool {
        let modules = self.modules.as_ref();
        let a_lossy = lossy_extra || modules.is_some_and(|ms| a_owner.is_some_and(|m| ms.is_lossy(m)));
        let owner_lossy = modules.is_some_and(|ms| ms.is_lossy(ms.of_const(i)));
        if a_lossy {
            return alpha_eq(&self.st, a, k_ty, &mut Default::default());
        }
        if !owner_lossy {
            return self.st.expr_eqv(a, k_ty);
        }
        if !alpha_eq(&self.st, a, k_ty, &mut Default::default()) {
            return false;
        }
        modules.is_none_or(|ms| ms.exact_adopter_tys(loaded, i).into_iter().all(|ety| self.st.expr_eqv(a, ety)))
    }

    pub(crate) fn check_stand_in_adoption(
        &self,
        m: u32,
        loaded: &ModuleSet,
        visible: &ModuleSet,
        c: &Const,
        export: Exported,
        replay: bool,
        lossy_incoming: bool,
    ) -> Result<Option<StandInAdoption>, String> {
        let Some(i) = self.loaded_copy_in(m, loaded, visible, c.name) else {
            return Ok(None);
        };
        let modules = self.modules.as_ref().expect("check_stand_in_adoption requires modules");
        let name = self.st.names.display(c.name);
        let owner = modules.of_const(i);
        if owner == m {
            return Err(format!("stand-in declares duplicate constant '{name}'"));
        }
        let k = self.env.at(&self.st, i);
        if c.name != k.name || c.lparams != k.lparams || !self.matches_slot_ty(Some(loaded), i, k.ty, c.ty, Some(m), lossy_incoming) {
            return Err(format!("stand-in adoption mismatch for '{name}': signature differs from imported declaration"));
        }
        let is_module = modules.is_module(m);
        let seen_in_m = modules.seen_as(visible, i, || matches!(k.kind, Kind::Axiom));
        let effective = match (&c.kind, &k.kind) {
            (
                Kind::Def { value: a, hints: h, all: x, partial: p },
                Kind::Def { value: b, hints: g, all: y, partial: q },
            ) => {
                if c.unsafe_ != k.unsafe_ || h != g || x != y || p != q || !self.const_expr_eq(*a, Some(m), *b, Some(owner), lossy_incoming) {
                    return Err(format!("stand-in adoption mismatch for '{name}': definition differs from imported declaration"));
                }
                export
            }
            (Kind::Opaque { value: a, all: x }, Kind::Opaque { value: b, all: y }) => {
                if c.unsafe_ != k.unsafe_ || x != y || !self.const_expr_eq(*a, Some(m), *b, Some(owner), lossy_incoming) {
                    return Err(format!("stand-in adoption mismatch for '{name}': opaque definition differs from imported declaration"));
                }
                export
            }
            (Kind::Thm { value: a, all: x }, Kind::Thm { value: b, all: y }) => {
                if c.unsafe_ != k.unsafe_ || x != y {
                    return Err(format!("stand-in adoption mismatch for '{name}': theorem block or safety differs from imported declaration"));
                }
                let already_exposed = seen_in_m == Some(false) || modules.exported_as_is_in(loaded, i);
                let needs_same_proof = replay || (is_module && export == Exported::AsIs && !already_exposed);
                if needs_same_proof {
                    let c_val = self.env.thm_value(&self.st, a).ok_or("unfinished theorem during stand-in adoption")?;
                    let k_val = self.env.thm_value(&self.st, b).ok_or("unfinished theorem during stand-in adoption")?;
                    if !self.const_expr_eq(c_val, Some(m), k_val, Some(owner), lossy_incoming) {
                        return Err(format!(
                            "stand-in adoption mismatch for '{name}': cannot {} unverified theorem proof",
                            if replay { "replay" } else { "expose" }
                        ));
                    }
                }
                export
            }
            // Stock `subsumesInfo` (`Lean/Environment.lean:2639`): directional — installed `Thm` subsumes incoming
            // `Axiom` (`k.all == [c.name] && !c.unsafe_`), never the reverse. Clamp export to at most `Exported::Axiom`
            // so a weaker `Axiom` export can never expose `k`'s theorem body in a `module` file.
            (Kind::Axiom, Kind::Thm { .. }) => {
                if c.unsafe_ || k.unsafe_ || k.all() != [c.name] {
                    return Err(format!("stand-in adoption mismatch for '{name}': imported theorem does not subsume axiom"));
                }
                let eff = match export {
                    Exported::Absent => Exported::Absent,
                    Exported::Axiom | Exported::AsIs => Exported::Axiom,
                };
                if replay && is_module && eff != export {
                    return Err(format!("stand-in adoption mismatch for '{name}': stale axiom export would expose theorem body"));
                }
                eff
            }
            // Stock `subsumesInfo` (`Lean/Environment.lean:2640-2647`): merge `(Axiom, Axiom)` only for `isPropCheap`
            // types, never general non-Prop axiom pairs.
            (Kind::Axiom, Kind::Axiom) => {
                if c.unsafe_ != k.unsafe_ || !self.is_prop_cheap_in(m, loaded, visible, k.ty) {
                    return Err(format!("stand-in adoption mismatch for '{name}': non-Prop or mismatched axiom pair cannot be merged"));
                }
                export
            }
            _ => {
                return Err(format!("stand-in adoption mismatch for '{name}': incompatible declaration kinds"));
            }
        };
        Ok(Some(StandInAdoption { index: i, installed: k.clone(), export: effective }))
    }

    /// Validate and adopt an already-installed constant from the current module's import closure for a stand-in
    /// (`replay == false` at conversion, `replay == true` at artifact restore). Returns `Ok(None)` when no loaded
    /// import declares `c.name`, `Ok(Some(adoption))` when adopted cleanly, or `Err(reason)` with zero mutation.
    pub(crate) fn adopt_stand_in_const(&mut self, c: &Const, export: Exported, replay: bool) -> Result<Option<StandInAdoption>, String> {
        let Some(modules) = self.modules.as_ref() else { return Ok(None) };
        let m = modules.current.expect("adopt_stand_in_const outside a module");
        let loaded = self.loaded.clone().unwrap_or_else(|| modules.loaded(m));
        let visible = self.visible.clone().unwrap_or_else(|| modules.visible(m));
        let Some(mut adoption) = self.check_stand_in_adoption(m, &loaded, &visible, c, export, replay, false)? else {
            return Ok(None);
        };
        let record_exact = self.modules.as_ref().is_some_and(|ms| ms.is_lossy(ms.of_const(adoption.index)) && !ms.is_lossy(m));
        if record_exact {
            // Preserve the lossless adopter's exact signature on both the in-memory witness and the serialized
            // output while keeping the already-checked installed body.
            adoption.installed.ty = self.st.persist(c.ty).expect("the persistent segment is full");
        }
        let modules = self.modules.as_mut().expect("modules");
        modules.adopt(m, adoption.index, &adoption.installed, adoption.export);
        self.env.point(adoption.index);
        self.environment_generation += 1;
        Ok(Some(adoption))
    }

    /// Whether `c` matches the loaded environment constant at index `i` closely enough to be adopted
    /// (`subsumesInfo`: same universe parameters, safety, kind, value, and exact/alpha-equivalent type)
    /// in the currently entered module.
    pub fn can_adopt_const_at(&mut self, i: usize, c: &Const) -> bool {
        let cur = self.modules.as_ref().and_then(|ms| ms.current);
        let (same_value, ty, k) = self.prepare_adopt_check(i, c);
        same_value && c.lparams == k.lparams && c.unsafe_ == k.unsafe_ && self.matches_slot_ty(self.loaded.as_ref(), i, k.ty, ty, cur, false)
    }

    /// Like [`Meta::can_adopt_const_at`], evaluated for explicit target module `m` and its import closure `loaded`
    /// (independent of whichever module `self` last entered).
    pub fn can_adopt_const_at_in(&mut self, m: Option<u32>, loaded: Option<&ModuleSet>, i: usize, c: &Const) -> bool {
        let (same_value, ty, k) = self.prepare_adopt_check(i, c);
        same_value && c.lparams == k.lparams && c.unsafe_ == k.unsafe_ && self.matches_slot_ty(loaded, i, k.ty, ty, m, false)
    }

    fn prepare_adopt_check(&mut self, i: usize, c: &Const) -> (bool, Expr, Const) {
        let k = self.env.at(&self.st, i).clone();
        let st = &mut self.st;
        let mut persist = |e: Expr| st.persist(e).expect("the persistent segment is full");
        let same_value = match (&c.kind, &k.kind) {
            (Kind::Thm { all: x, .. }, Kind::Thm { all: y, .. }) => x == y,
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: a, hints: h, all: x, partial: p }, Kind::Def { value: b, hints: g, all: y, partial: q }) => h == g && x == y && p == q && persist(*a) == *b,
            (Kind::Opaque { value: a, all: x }, Kind::Opaque { value: b, all: y }) => x == y && persist(*a) == *b,
            _ => false,
        };
        let ty = persist(c.ty);
        (same_value, ty, k)
    }

    /// Update the current module's export view for an already-loaded constant `n` without re-checking its type or
    /// overwriting any recorded exact lossless adopter signature.
    pub fn set_const_export(&mut self, n: Name, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(n) else { return false };
        let Some(modules) = &mut self.modules else { return false };
        let Some(m) = modules.current else { return false };
        modules.set_export(m, i, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }

    /// Exact lossless type recorded when the current lossless module adopted a lossy owner's constant `n`.
    pub fn current_adopted_exact_ty(&self, n: Name) -> Option<Expr> {
        let i = self.loaded_copy(n)?;
        let modules = self.modules.as_ref()?;
        let m = modules.current?;
        modules.adopted_exact_ty(m, i)
    }
    /// Take up `c`, a constant the current module realizes, as the environment's constant of its name when a module
    /// its environment has added an identical one (Lean merges such realizations on import), exported as `export`:
    /// whether it did. Identical as Lean's `subsumesInfo` has it: the same universe parameters and kind, types
    /// alpha-equivalent, and the same value but for a theorem's.
    pub fn adopt_const(&mut self, c: &Const, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(c.name) else { return false };
        if !self.can_adopt_const_at(i, c) {
            return false;
        }
        let mut k = self.env.at(&self.st, i).clone();
        let record_exact = self.modules.as_ref().is_some_and(|ms| {
            ms.current.is_some_and(|m| ms.is_lossy(ms.of_const(i)) && !ms.is_lossy(m))
        });
        if record_exact {
            k.ty = self.st.persist(c.ty).expect("the persistent segment is full");
        }
        let Some(modules) = &mut self.modules else { return false };
        let m = modules.current.expect("adopt_const outside a module");
        modules.adopt(m, i, &k, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }
    /// A file build's measurement on stand-ins: adopt the constant of `c`'s name that a stock stand-in module realized
    /// when `c` equals it up to binder names (universe parameters, safety and kind the same; the types, and the
    /// values but a theorem's, alpha-equivalent). False when no stand-in made it or they differ.
    pub fn adopt_stand_in_realization(&mut self, c: &Const, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(c.name) else { return false };
        let mut k = self.env.at(&self.st, i).clone();
        let Some(modules) = &self.modules else { return false };
        let owner = modules.of_const(i);
        let cur = modules.current;
        if !modules.is_stand_in(owner) || c.lparams != k.lparams || c.unsafe_ != k.unsafe_ {
            return false;
        }
        let ty = self.st.persist(c.ty).expect("the persistent segment is full");
        if !self.matches_slot_ty(self.loaded.as_ref(), i, k.ty, ty, cur, false) {
            return false;
        }
        let same = match (&c.kind, &k.kind) {
            (Kind::Thm { all: x, .. }, Kind::Thm { all: y, .. }) => x == y,
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: a, hints: h, all: x, partial: p }, Kind::Def { value: b, hints: g, all: y, partial: q }) => {
                let a = self.st.persist(*a).expect("the persistent segment is full");
                h == g && x == y && p == q && self.const_expr_eq(a, cur, *b, Some(owner), false)
            }
            _ => false,
        };
        if !same {
            return false;
        }
        k.ty = ty;
        let modules = self.modules.as_mut().expect("modules");
        let m = modules.current.expect("adopt outside a module");
        modules.adopt(m, i, &k, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }
    /// Take up a record of `TermElab.lean meta` (an attribute, an instance, reducibility, …) that the current
    /// module adds (Lean's `modifyEnv` on an extension), for the rest of the run: in force at once, with the caches
    /// built on instances dropped.
    pub fn add_entry(&mut self, r: &crate::record::Record) {
        self.log_entry(r);
        self.add_logged_entry(self.record_layer, r);
    }
    /// Log record `r` for the meta layer's states of the current module (`crate::elab::lean_meta::log_record`) in
    /// the current layer, which has taken an entry once a Lean layer: Lean code sees its entries from now on, as
    /// Lean's `modifyEnv` on an extension puts them in the environment it makes.
    pub fn log_entry(&mut self, r: &crate::record::Record) -> crate::record::RecordLayer {
        let (names, modules) = (&self.st.names, self.modules.as_ref());
        crate::elab::lean_meta::log_record(|| {
            let modules = modules.expect("log_entry outside a module");
            names.display(modules.name(modules.current.expect("log_entry outside a module"))).to_string()
        }, r, self.record_layer);
        if self.record_layer != crate::record::MODULE_LAYER {
            self.layer_used = true;
        }
        self.record_layer
    }
    /// `add_entry` of a record `log_entry` logged: in force for the rest of the run.
    pub fn add_logged_entry(&mut self, layer: crate::record::RecordLayer, r: &crate::record::Record) {
        if let Some(added) = self.overlay_entries.last_mut() {
            added.push((layer, r.clone()));
        }
        self.take_entry(layer, r);
    }
    /// `add_entry` of a record whose entry Lean's extension state already holds (Lean code made it): in force
    /// natively, and not logged for the meta layer's states.
    pub fn add_held_entry(&mut self, r: &crate::record::Record) {
        self.take_entry(self.record_layer, r);
    }
    /// `add_held_entry` of a record of a finished module being installed. Its `extraModUses` entry is left out:
    /// only the module itself reads it while it is elaborated, as an import's state starts empty
    /// (`addImportedFn _ := {}`).
    pub fn install_entry(&mut self, r: &crate::record::Record) {
        if !matches!(r, crate::record::Record::ExtraModUse { .. }) {
            self.add_held_entry(r);
        }
    }
    /// Record `r` in force (`add_held_entry`), whatever layer takes it.
    pub(crate) fn apply_entry(&mut self, r: &crate::record::Record) {
        self.environment_generation += 1;
        let module = self.modules.as_ref().and_then(|m| m.current).expect("add_entry outside a module");
        crate::elab::lean_meta::note_record(&self.st.names, r);
        let rebuild = !self.restore_view_only && matches!(r, crate::record::Record::Instance { .. }) && self.local.local_count != 0;
        if rebuild {
            self.clear_local_instance_suffix();
        }
        let red_before = self.info.red.version();
        let first = self.info.instances.len();
        use crate::record::Record;
        if matches!(r, Record::SimpThm { .. } | Record::SimpUnfold { .. } | Record::SimpUnfoldThms { .. }) {
            self.simp_entries.clear();
        }
        if self.info.add_record(&mut self.st.names, r, module) {
            if self.restore_view_only {
                self.prepare_instance_indexes();
            } else {
                for index in first..self.info.instances.len() {
                    self.index_instance_registration(index as u32);
                }
                self.extend_instance_view(first, rebuild);
            }
            self.registered_view(r);
        }
        // Instance answers and candidates kept across declarations were found under the reducibility settings in force.
        if let crate::record::Record::Reducibility { name, status, scope } = r {
            if scope.is_none() && crate::core::Core::module_of(self, *name).is_some() {
                self.info.red.add_extra(None, *name, crate::info::Red::from_record(status));
            }
            // An answer found before the constant existed is still valid; others may have unfolded it, or not.
            if self.xcache.red_version == red_before {
                let cut = self.earliest_const_index(*name);
                self.xcache.keep_older_than(cut);
            } else {
                self.xcache.clear_answers();
            }
            self.xcache.red_version = self.info.red.version();
            self.xcands.clear();
            self.synth.clear_scope_caches();
            self.synth.change_view(self.info.red.version());
        }
        if matches!(r, crate::record::Record::UnificationHint { .. }) {
            self.unification_hints_changed();
        }
    }

    /// Apply the records of an entry of Lean code's environment (`enter_entries`): those that add to the simp sets as
    /// an earlier entry that added the same to the same sets made them (`Info::entered_simp`), the others one by one.
    pub(crate) fn apply_entered_records(
        &mut self,
        simp: &std::rc::Rc<[crate::record::Record]>,
        defeq_tags: &std::rc::Rc<[(bool, Name)]>,
        simp_erased: &[(Name, Name, bool)],
        other: &[crate::record::Record],
    ) {
        if !simp.is_empty() || !defeq_tags.is_empty() || !simp_erased.is_empty() {
            let can_cache = simp_erased.is_empty();
            let from = can_cache.then(|| self.info.simp_identity());
            let entered = can_cache && self.info.entered_simp(&self.simp_entries, simp, defeq_tags);
            if !entered {
                let module = (!simp.is_empty() || !simp_erased.is_empty())
                    .then(|| self.modules.as_ref().and_then(|m| m.current).expect("add_entry outside a module"));
                if !simp.is_empty() {
                    let module = module.unwrap();
                    for r in simp.iter() {
                        self.info.add_record(&mut self.st.names, r, module);
                    }
                }
                for &(backward, name) in defeq_tags.iter() {
                    if backward {
                        self.info.backward_defeq.insert(name);
                    } else {
                        self.info.defeq.insert(name);
                    }
                }
                if !simp_erased.is_empty() {
                    self.info.erase_simp_overlay(simp_erased, module.unwrap());
                }
                if let Some(from) = from {
                    self.info.keep_entered_simp(&mut self.simp_entries, from, simp.clone(), defeq_tags.clone());
                }
            }
            self.entries_changed();
        }
        for r in other {
            self.apply_overlay_entry(r);
        }
    }

    /// Earliest index in `self.env` ever assigned to `name` (across repeated rolled-back copies), or `self.env.len()`.
    pub(crate) fn earliest_const_index(&self, name: Name) -> usize {
        self.env.copies(name)
            .and_then(|cs| cs.iter().copied().min().map(|i| i as usize))
            .or_else(|| self.env.index_of(name))
            .unwrap_or_else(|| self.env.len())
    }

    /// Apply a temporary overlay record from `enter_entries`: reducibility records update `overlay_red_changes`
    /// and `overlay_red_hash` without pruning `xcache` (so entries created inside an overlay survive across calls).
    pub(crate) fn apply_overlay_entry(&mut self, r: &crate::record::Record) {
        if let crate::record::Record::Reducibility { name, status, scope } = r {
            self.environment_generation += 1;
            let module = self.modules.as_ref().and_then(|m| m.current).expect("add_entry outside a module");
            crate::elab::lean_meta::note_record(&self.st.names, r);
            self.info.add_record(&mut self.st.names, r, module);
            let red = crate::info::Red::from_record(status);
            if scope.is_none() && crate::core::Core::module_of(self, *name).is_some() {
                self.info.red.add_extra(None, *name, red);
            }
            self.push_overlay_reducibility(&[(*name, red)]);
            self.reducibility_overlay_changed();
            return;
        }
        self.apply_entry(r);
    }

    pub(crate) fn reducibility_view_changed(&mut self) {
        self.xcache.clear_answers();
        self.reducibility_overlay_changed();
    }

    pub(crate) fn reducibility_overlay_changed(&mut self) {
        self.xcache.red_version = self.info.red.version();
        self.xcands.clear();
        self.synth.clear_scope_caches();
        self.synth.change_view(self.info.red.version());
    }
    fn select_loaded_copy(
        &self,
        modules: &Modules,
        loaded: &ModuleSet,
        visible: Option<&ModuleSet>,
        rank: &[u32],
        copies: &[u32],
    ) -> Option<usize> {
        let mut best: Option<(u8, usize)> = None;
        for &raw in copies {
            let j = raw as usize;
            if !loaded.contains(modules.of_const(j)) {
                continue;
            }
            let tier = match visible.and_then(|v| modules.seen_as(v, j, || false)) {
                Some(false) => 2u8,
                Some(true) => 1u8,
                None => 0u8,
            };
            if best.is_none_or(|(bt, bi)| {
                tier.cmp(&bt).then_with(|| cmp_copy_rank(&self.st.names, modules, rank, j, bi)).is_gt()
            }) {
                best = Some((tier, j));
            }
        }
        best.map(|(_, j)| j)
    }

    /// The constant named `n` loaded in module `m`'s import closure `loaded` (preferring one visible whole in
    /// `visible`, then visible as axiom, then any loaded copy, breaking multi-copy ties by `m`'s import rank and
    /// module name so selection does not depend on parallel build completion order).
    pub(crate) fn loaded_copy_in(&self, m: u32, loaded: &ModuleSet, visible: &ModuleSet, n: Name) -> Option<usize> {
        let modules = self.modules.as_ref()?;
        let i = self.env.index_of(n)?;
        if let Some(copies) = self.env.copies(n) {
            let mut single = None;
            let mut count = 0usize;
            for &raw in copies {
                let j = raw as usize;
                if loaded.contains(modules.of_const(j)) {
                    single = Some(j);
                    count += 1;
                    if count > 1 {
                        break;
                    }
                }
            }
            if count <= 1 {
                return single;
            }
            let rank = modules.import_rank(m);
            self.select_loaded_copy(modules, loaded, Some(visible), &rank, copies)
        } else if loaded.contains(modules.of_const(i)) {
            Some(i)
        } else {
            None
        }
    }

    /// The constant named `n` the current module's environment has, of a module in its whole import closure or the
    /// module itself (Lean's import loads them all, its realizations found there), chosen deterministically by
    /// visibility tier, import rank, and module name regardless of parallel build order.
    pub fn loaded_copy(&self, n: Name) -> Option<usize> {
        let i = self.env.index_of(n)?;
        let (Some(modules), Some(loaded)) = (self.modules.as_ref(), self.loaded.as_ref()) else {
            return Some(i);
        };
        let Some(copies) = self.env.copies(n) else {
            return loaded.contains(modules.of_const(i)).then_some(i);
        };
        let mut single = None;
        let mut count = 0usize;
        for &raw in copies {
            let j = raw as usize;
            if loaded.contains(modules.of_const(j)) {
                single = Some(j);
                count += 1;
                if count > 1 {
                    break;
                }
            }
        }
        if count <= 1 {
            return single;
        }
        let computed_rank;
        let rank: &[u32] = if !self.import_rank.is_empty() {
            &self.import_rank
        } else if let Some(cur) = modules.current {
            computed_rank = modules.import_rank(cur);
            &computed_rank
        } else {
            &[]
        };
        self.select_loaded_copy(modules, loaded, self.visible_constants.as_ref(), rank, copies)
    }
    /// Whether the module loads module `m`'s data.
    pub(crate) fn loads_module_data(&self, m: u32) -> bool {
        self.loaded.as_ref().is_none_or(|l| l.contains(m))
    }
    /// Whether `name` is currently installed as a declaration owned by the current module (as opposed to an
    /// imported constant adopted via [`Meta::adopt_const`] or [`Meta::adopt_stand_in_realization`]).
    pub(crate) fn is_own_const(&self, name: Name) -> bool {
        let Some(ms) = self.modules.as_ref() else { return true };
        let Some(cur) = ms.current else { return true };
        let Some(i) = self.env.index_of(name) else { return true };
        ms.of_const(i) == cur
    }
    /// Whether the current module's environment loads the environment's `i`-th constant (its module is in the
    /// module's import closure, or it is the module's own).
    pub(crate) fn loads_const(&self, i: usize) -> bool {
        match (&self.modules, &self.loaded) {
            (Some(ms), Some(l)) => l.contains(ms.of_const(i)),
            _ => true,
        }
    }
    /// Whether a constant named `n` is in the current module's import closure or the module itself.
    pub fn sees_name(&self, n: Name) -> bool {
        self.env.index_of(n).is_some_and(|i| self.sees_const(i))
    }
    /// Whether the current module sees the `i`-th constant's module (every constant without modules).
    fn sees_const(&self, i: usize) -> bool {
        match (&self.modules, &self.visible_constants) {
            (Some(ms), Some(v)) => v.contains(ms.of_const(i)),
            _ => true,
        }
    }

    /// Elaborate the following declarations as declarations of `module`: see only its import closure and itself.
    /// Cross-declaration results that depend on what is visible (instance answers and candidates) are dropped.
    pub fn enter_module(&mut self, module: Name) {
        self.simp_entries.clear();
        // No environment layer of an earlier module can be selected again: its journals' entries, taken in that
        // module's view, are settled before the view changes.
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.kernel_pending.clear();
        let rank = modules.import_rank(m);
        let visible = modules.visible(m);
        // Instance answers and candidates and constant instantiations start empty in each module: a module's count
        // depends on its own source and imports, not on the modules a lane elaborated before it (ideas/heartbeats.md,
        // rule 6).
        self.import_rank = rank.into();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        self.hb.units = crate::units::cost();
        self.hb.remainder = 0;
        // Each name more than one module defines: the constant this module sees, through its own module or a module
        // that adopted it (`Modules::seen_as`), never another module's. Lean's import adds the modules in import order
        // and a copy replaces an earlier one it subsumes: a copy seen whole replaces its axiom view (`subsumesInfo`),
        // and of equal forms the one latest in the import order (breaking equal-rank ties from adopted private copies
        // by module name) stands, whatever order the build loaded them in.
        let repeated: Vec<usize> = self.env.repeated()
            .filter_map(|(_, is)| select_visible_copy(&self.st.names, modules, &visible, &self.import_rank, is))
            .collect();
        for i in repeated {
            self.env.point(i);
        }
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.loaded = Some(modules.loaded(m));
        if !self.restore_view_only && self.visible.as_ref() == Some(&visible) {
            self.xcache.red_version = self.info.red.version();
            return;
        }
        self.restore_view_only = false;
        // The view is over the environment's instances: the scope's local ones go first, and the next declaration
        // sets its own.
        self.clear_local_instance_suffix();
        let modules = self.modules.as_ref().expect("modules");
        self.import_all_modules = modules.view(&visible).into_iter()
            .filter_map(|(n, _)| (n != module && visible.private(modules.index(n).expect("visible module"))).then_some(n)).collect();
        self.info.module_view_with_rank(&self.st.names, modules, &visible, Some(&self.import_rank), true);
        self.xcache.red_version = self.info.red.version();
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.initialize_instance_view();
        self.synth.view = 0;
        self.synth.change_view(m);
    }

    /// Lightweight `enter_module` for `.olean` stand-in conversion (`driver::enter_stand_in`): sets up module
    /// identity, visibility, import ranks, and repeated-constant pointers without building the full elaboration
    /// `info.views` / `inst_trie` / `synth` state. Call [`Self::ensure_stand_in_elaboration_view`] lazily only when
    /// a stand-in module actually runs `MetaM` (`no_index` simp keys) or realizes `sparse_cases_on`.
    pub fn enter_module_for_stand_in(&mut self, module: Name) {
        self.simp_entries.clear();
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module_for_stand_in without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.kernel_pending.clear();
        let rank = modules.import_rank(m);
        let visible = modules.visible(m);
        self.import_rank = rank.into();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        self.hb.units = crate::units::cost();
        self.hb.remainder = 0;
        let repeated: Vec<usize> = self.env.repeated()
            .filter_map(|(_, is)| select_visible_copy(&self.st.names, modules, &visible, &self.import_rank, is))
            .collect();
        for i in repeated {
            self.env.point(i);
        }
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.loaded = Some(modules.loaded(m));
        self.clear_local_instance_suffix();
        self.prepare_instance_indexes();
        self.inst_trie = Default::default();
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.restore_view_only = true;
    }

    /// Complete the elaboration view setup skipped by [`Self::enter_module_for_stand_in`] when a stand-in module
    /// needs `MetaM` (`no_index` simp keys) or `sparse_cases_on` realization.
    pub fn ensure_stand_in_elaboration_view(&mut self) {
        if !self.restore_view_only {
            return;
        }
        let Some((m, module, visible)) = self.modules.as_ref().and_then(|modules| {
            let m = modules.current?;
            let visible = self.visible.clone().unwrap_or_else(|| modules.visible(m));
            Some((m, modules.name(m), visible))
        }) else { return };
        self.restore_view_only = false;
        self.clear_local_instance_suffix();
        let modules = self.modules.as_ref().expect("modules");
        self.import_all_modules = modules.view(&visible).into_iter()
            .filter_map(|(n, _)| (n != module && visible.private(modules.index(n).expect("visible module"))).then_some(n)).collect();
        self.info.module_view_with_rank(&self.st.names, modules, &visible, Some(&self.import_rank), true);
        self.xcache.red_version = self.info.red.version();
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.initialize_instance_view();
        self.synth.view = 0;
        self.synth.change_view(m);
    }

    /// Set the zygote's current module. Artifact restore computes visibility on demand.
    /// Before a parallel source fork, warm the import view so lanes can share its prefixes.
    /// The lane still computes import ranks, resolves repeated constants and activates instances.
    pub fn enter_module_for_restore(&mut self, module: Name, warm_views: bool) {
        self.simp_entries.clear();
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module_for_restore without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.import_rank = Default::default();
        self.kernel_pending.clear();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.clear_local_instance_suffix();
        self.prepare_instance_indexes();
        self.inst_trie = Default::default();
        self.environment_generation += 1;
        self.restore_view_only = true;
        if warm_views {
            let modules = self.modules.as_mut().expect("enter_module_for_restore without the snapshot's modules");
            let visible = modules.visible(m);
            self.loaded = Some(modules.loaded(m));
            let modules = self.modules.as_ref().expect("modules");
            self.info.module_view_with_rank(&self.st.names, modules, &visible, None, false);
            self.xcache.red_version = self.info.red.version();
            self.visible_constants = Some(visible.clone());
            self.visible = Some(visible);
        } else {
            self.loaded = None;
            self.visible_constants = None;
            self.visible = None;
        }
    }

    /// Populate `loaded` and `visible` lazily during a lightweight restore (`warm_views == false`)
    /// when a restored constant name already exists in `self.env`.
    pub(crate) fn ensure_restore_visibility(&mut self) {
        if self.loaded.is_some() && self.visible.is_some() {
            return;
        }
        let modules = self.modules.as_mut().expect("ensure_restore_visibility without the snapshot's modules");
        let m = modules.current.expect("ensure_restore_visibility outside a module");
        let visible = modules.visible(m);
        self.loaded = Some(modules.loaded(m));
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
    }

    /// The view of the current module's stand-in (`Modules::stand_in`, current), entered after its module: the module's
    /// view with the stand-in's own constants, which its lookups then find.
    pub fn enter_stand_in_view(&mut self) {
        let modules = self.modules.as_ref().expect("the build's modules");
        let visible = modules.visible(modules.current.expect("the stand-in module"));
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
    }
}

impl Meta {
    /// Lean's refusal of the current module's imports (`importModules`' `throwAlreadyImported`): a name two modules of
    /// its import closure both declare, in the forms it sees them, where neither copy subsumes the other. Lean adds the
    /// closure's modules in import order and keeps a copy that subsumes the one before it; the message names the
    /// module whose copy was refused and the module that first declared the name.
    pub fn import_conflict(&self) -> Option<String> {
        let modules = self.modules.as_ref().expect("import_conflict without the snapshot's modules");
        let m = modules.current.expect("import_conflict before enter_module");
        let visible = self.visible.as_ref().expect("import_conflict before enter_module");
        let rank = &self.import_rank;
        let mut conflicts = Vec::new();
        let mut check_slots = |name: Name, is: &[u32]| {
            let mut copies: Vec<(u32, u32, &Const, bool, Expr, u32)> = Vec::new();
            for &i in is {
                if !modules.has_ranked_visible_holder(visible, rank, m, i as usize) {
                    continue;
                }
                for (holder, c, lossy, ty) in modules.seen_holders(visible, i as usize, self.env.at(&self.st, i as usize)) {
                    let Some(&r) = rank.get(holder as usize) else { continue };
                    if holder == m || r == u32::MAX { continue; }
                    copies.push((r, holder, c, lossy, ty, i));
                }
            }
            // One copy per module, its last: a module that declares a name again after the kernel refused it (or
            // independently realizes it twice) exports one constant of the name, as Lean's import sees it.
            copies.sort_by_key(|&(r, _, _, _, _, slot)| (r, slot));
            copies.dedup_by(|later, earlier| {
                if later.1 == earlier.1 { std::mem::swap(later, earlier); true } else { false }
            });
            let Some(&(_, first, mut kept, mut kept_lossy, mut kept_ty, _)) = copies.first() else { return };
            // Retain the first lossless signature across intermediate lossy copies so a lossy copy in the middle
            // cannot mask an exact `Expr` mismatch between two lossless imports.
            let mut exact_ty = (!kept_lossy).then_some(kept_ty);
            for &(r, owner, c, lossy, ty, _) in &copies[1..] {
                if !lossy {
                    if let Some(ety) = exact_ty {
                        if !self.st.expr_eqv(ty, ety) {
                            conflicts.push((r, owner, name, first));
                            break;
                        }
                    } else {
                        exact_ty = Some(ty);
                    }
                }
                if self.subsumes_typed(c, lossy, ty, kept, kept_lossy, kept_ty) {
                    kept = c;
                    kept_lossy = lossy;
                    kept_ty = ty;
                } else if !self.subsumes_typed(kept, kept_lossy, kept_ty, c, lossy, ty) {
                    conflicts.push((r, owner, name, first));
                    break;
                }
            }
        };
        for (name, is) in self.env.repeated() {
            check_slots(name, is);
        }
        // Also check single-slot constants where multiple lossless modules adopted the same lossy owner's slot
        // with distinct exact signatures.
        for slot in modules.adopted_exact_slots() {
            let name = self.env.name_at(slot);
            if !self.env.is_repeated(name) {
                check_slots(name, &[slot as u32]);
            }
        }
        // Lean stops at the first module of the import order whose constant it refuses.
        let (_, owner, name, first) = conflicts.into_iter().min_by_key(|&(r, _, n, _)| (r, self.st.names.display(n)))?;
        let names = &self.st.names;
        Some(format!("import {} failed, environment already contains '{}' from {}",
            names.display(modules.name(owner)), names.display(name), names.display(modules.name(first))))
    }

    /// Lean's `subsumesInfo`: whether importing `a` over `b`, of one name, keeps `a` without a conflict. The types
    /// compare by Lean's `Expr` equality when both sides are lossless (counting metadata and `let`'s `nonDep`, ignoring
    /// binder names and infos), and modulo metadata and `nonDep` when either side came from a lossy binary reference.
    #[cfg(test)]
    fn subsumes(&self, a: &Const, a_owner: Option<u32>, b: &Const, b_owner: Option<u32>) -> bool {
        let a_lossy = self.modules.as_ref().is_some_and(|ms| a_owner.is_some_and(|m| ms.is_lossy(m)));
        let b_lossy = self.modules.as_ref().is_some_and(|ms| b_owner.is_some_and(|m| ms.is_lossy(m)));
        self.subsumes_typed(a, a_lossy, a.ty, b, b_lossy, b.ty)
    }

    fn subsumes_typed(&self, a: &Const, a_lossy: bool, a_ty: Expr, b: &Const, b_lossy: bool, b_ty: Expr) -> bool {
        let ty_eq = if a_lossy || b_lossy {
            alpha_eq(&self.st, a_ty, b_ty, &mut Default::default())
        } else {
            self.st.expr_eqv(a_ty, b_ty)
        };
        a.name == b.name && a.lparams == b.lparams && ty_eq && match (&a.kind, &b.kind) {
            (Kind::Thm { .. }, Kind::Thm { .. }) => a.all() == b.all(),
            (Kind::Thm { .. }, Kind::Axiom) => a.all() == [b.name] && !b.unsafe_,
            (Kind::Axiom, Kind::Axiom) => a.unsafe_ == b.unsafe_ && self.is_prop_cheap(a_ty),
            _ => false,
        }
    }

    /// Lean's `isPropCheap`: whether `ty` is `∀ ..., p xs...` where `p`'s type is `∀ args..., Prop` with as many `args`
    /// as `xs`.
    fn is_prop_cheap(&self, ty: Expr) -> bool {
        if let (Some(ms), Some(loaded), Some(visible)) = (&self.modules, &self.loaded, &self.visible)
            && let Some(m) = ms.current
        {
            return self.is_prop_cheap_in(m, loaded, visible, ty);
        }
        self.is_prop_cheap_with(ty, |n| self.env.get(&self.st, n))
    }

    fn is_prop_cheap_in(&self, m: u32, loaded: &ModuleSet, visible: &ModuleSet, ty: Expr) -> bool {
        self.is_prop_cheap_with(ty, |n| self.loaded_copy_in(m, loaded, visible, n).map(|i| self.env.at(&self.st, i)))
    }

    fn is_prop_cheap_with<'a>(&'a self, mut ty: Expr, lookup: impl Fn(Name) -> Option<&'a Const>) -> bool {
        use crate::expr::E;
        while let E::Pi(_, _, _, body) = self.st.get(ty) { ty = body; }
        let mut args = 0;
        while let E::App(f, _) = self.st.get(ty) { ty = f; args += 1; }
        let E::Const(n, _) = self.st.get(ty) else { return false };
        let Some(decl) = lookup(n) else { return false };
        let mut p = decl.ty;
        for _ in 0..args {
            let E::Pi(_, _, _, body) = self.st.get(p) else { return false };
            p = body;
        }
        matches!(self.st.get(p), E::Sort(l) if self.st.lv.is_zero(l))
    }
}

/// Validated stand-in adoption of an already-installed constant from the module's import closure.
#[derive(Clone, Debug)]
pub(crate) struct StandInAdoption {
    pub index: usize,
    pub installed: Const,
    pub export: Exported,
}

/// Whether `a` and `b` are equal up to binder names and binder infos.
pub(crate) fn alpha_eq(st: &crate::env::Store, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    use crate::expr::E;
    if a == b || !seen.insert((a, b)) {
        return true;
    }
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => alpha_eq(st, f, g, seen) && alpha_eq(st, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => alpha_eq(st, t, u, seen) && alpha_eq(st, x, y, seen),
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq(st, t, u, seen) && alpha_eq(st, v, w, seen) && alpha_eq(st, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && st.ex.proj_index_eq(i, j) && alpha_eq(st, x, y, seen),
        (E::MData(_, x), _) => alpha_eq(st, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq(st, a, y, seen),
        (x, y) => st.same_leaf(x, y),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Hints, Store};

    #[test]
    fn final_constant_supersedes_recursive_axiom_and_rolls_back() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let name = m.st.names.of("recursive");
        let value = m.st.prop();
        let one = m.st.lv.of_nat(1);
        let ty = m.st.sort(one);
        let prototype = Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        m.aux.push(prototype.clone(), Exported::AsIs);
        let before = m.environment_checkpoint();
        m.add_const(Const { kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, ..prototype }, Exported::AsIs);
        assert!(matches!(m.find(name).unwrap().kind, Kind::Def { .. }));
        assert!(matches!(m.env.get(&m.st, name).unwrap().kind, Kind::Def { .. }));
        assert!(m.restore_environment(&before));
        assert!(m.env.get(&m.st, name).is_none());
        assert!(matches!(m.find(name).unwrap().kind, Kind::Axiom));
    }

    #[test]
    fn inductive_block_rejects_duplicate_names_before_kernel_transport() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let name = m.st.names.of("Duplicate");
        let ty = m.st.prop();
        let block = [
            Const { name, lparams: vec![], ty,
                kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![name], ctors: vec![name],
                    is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false },
            Const { name, lparams: vec![], ty,
                kind: Kind::Ctor { induct: name, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false },
        ];
        let err = m.declare_inductive(&block, NestedRecursors::Elaborator).unwrap_err();
        assert!(err.contains("constant has already been declared 'Duplicate'"));
    }

    #[test]
    fn stand_in_adoption_matching_mismatched_and_view_rules() {
        use crate::env::Block;
        use crate::modules::Modules;

        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let one_lv = meta.st.lv.of_nat(1);
        let type0 = meta.st.sort(one_lv);
        let prop = meta.st.prop();

        let base_m = meta.st.names.of("Base");
        let origin_m = meta.st.names.of("Origin");
        let mid_m = meta.st.names.of("Middle");
        let priv_stand_in_m = meta.st.names.of("PrivStandIn");
        let direct_stand_in_m = meta.st.names.of("DirectStandIn");
        let public_user_m = meta.st.names.of("PublicUser");

        let mut modules = Modules::empty();
        let base_id = modules.add_module(base_m, &[], true);
        let origin_id = modules.add_module(origin_m, &[(base_id, true, false, false)], true);
        let mid_id = modules.add_module(mid_m, &[(base_id, true, false, false), (origin_id, false, false, false)], true);
        modules.add_module(priv_stand_in_m, &[(base_id, true, false, false), (mid_id, true, false, false)], true);
        let direct_id = modules.add_module(direct_stand_in_m, &[(base_id, true, false, false), (origin_id, true, false, false)], true);
        modules.add_module(public_user_m, &[(base_id, true, false, false), (direct_id, true, false, false)], true);
        meta.modules = Some(modules);

        let my_prop_n = meta.st.names.of("Base.MyProp");
        let my_nat_n = meta.st.names.of("Base.MyNat");
        let zero_n = meta.st.names.of("Base.zero");
        let one_n = meta.st.names.of("Base.one");
        let pf1_n = meta.st.names.of("Base.pf1");
        let pf2_n = meta.st.names.of("Base.pf2");
        let my_prop = meta.st.cnst(my_prop_n, &[]);
        let my_nat = meta.st.cnst(my_nat_n, &[]);
        let zero = meta.st.cnst(zero_n, &[]);
        let one = meta.st.cnst(one_n, &[]);
        let pf1 = meta.st.cnst(pf1_n, &[]);
        let pf2 = meta.st.cnst(pf2_n, &[]);

        meta.enter_module(base_m);
        for (name, ty) in [
            (my_prop_n, prop),
            (my_nat_n, type0),
            (zero_n, my_nat),
            (one_n, my_nat),
            (pf1_n, my_prop),
            (pf2_n, my_prop),
        ] {
            meta.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        }

        let dup_def_n = meta.st.names.of("Origin.dup_def");
        let priv_def_n = meta.st.names.of("Origin.priv_def");
        let ax_def_n = meta.st.names.of("Origin.ax_def");
        let dup_opaque_n = meta.st.names.of("Origin.dup_opaque");
        let dup_thm_n = meta.st.names.of("Origin.dup_thm");
        let pub_realized_thm_n = meta.st.names.of("Origin.pub_realized_thm");
        let priv_thm_n = meta.st.names.of("Origin.priv_thm");
        let prop_ax_n = meta.st.names.of("Origin.prop_ax");
        let nat_ax_n = meta.st.names.of("Origin.nat_ax");
        let ind_n = meta.st.names.of("Origin.Ind");

        let mk_def = |name, value| Const {
            name,
            lparams: vec![],
            ty: my_nat,
            kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let mk_opaque = |name, value| Const {
            name,
            lparams: vec![],
            ty: my_nat,
            kind: Kind::Opaque { value, all: Block::Alone },
            unsafe_: false,
        };
        let mk_thm = |name, value: Expr| Const {
            name,
            lparams: vec![],
            ty: my_prop,
            kind: Kind::Thm { value: value.into(), all: Block::Alone },
            unsafe_: false,
        };

        meta.enter_module(origin_m);
        meta.add_const(mk_def(dup_def_n, zero), Exported::AsIs);
        meta.add_const(mk_def(priv_def_n, zero), Exported::Absent);
        meta.add_const(mk_def(ax_def_n, zero), Exported::Axiom);
        meta.add_const(mk_opaque(dup_opaque_n, zero), Exported::AsIs);
        meta.add_const(mk_thm(dup_thm_n, pf1), Exported::Axiom);
        meta.add_const(mk_thm(pub_realized_thm_n, pf1), Exported::AsIs);
        meta.add_const(mk_thm(priv_thm_n, pf1), Exported::Absent);
        meta.add_const(Const { name: prop_ax_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_const(Const { name: nat_ax_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_const(Const {
            name: ind_n,
            lparams: vec![],
            ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![ind_n], ctors: vec![], is_rec: false, reflexive: false, nnested: 0 },
            unsafe_: false,
        }, Exported::AsIs);

        // 1. Legitimate duplicate Def/Opaque realization behind a private import (`PrivStandIn`).
        meta.enter_module(priv_stand_in_m);
        assert!(!meta.sees_name(dup_def_n));
        let adopted_def = meta.adopt_stand_in_const(&mk_def(dup_def_n, zero), Exported::AsIs, false).unwrap().unwrap();
        assert!(matches!(adopted_def.installed.kind, Kind::Def { value, .. } if value == zero));
        assert_eq!(adopted_def.export, Exported::AsIs);
        let adopted_op = meta.adopt_stand_in_const(&mk_opaque(dup_opaque_n, zero), Exported::AsIs, false).unwrap().unwrap();
        assert!(matches!(adopted_op.installed.kind, Kind::Opaque { value, .. } if value == zero));
        // Duplicate realized theorem already exported `AsIs` by privately-imported `Origin` adopts installed `pf1`
        // (even when `PrivStandIn`'s stock proof `pf2` has different private auxiliaries), and replay still rejects `pf2`.
        assert!(!meta.sees_name(pub_realized_thm_n));
        let adopted_pub_thm = meta.adopt_stand_in_const(&mk_thm(pub_realized_thm_n, pf2), Exported::AsIs, false).unwrap().unwrap();
        assert_eq!(adopted_pub_thm.export, Exported::AsIs);
        match &adopted_pub_thm.installed.kind {
            Kind::Thm { value, .. } => assert_eq!(value.expect_ready(), pf1, "must serialize installed proof pf1, not unchecked pf2"),
            other => panic!("expected Thm, got {other:?}"),
        }
        assert!(meta.adopt_stand_in_const(&mk_thm(pub_realized_thm_n, pf2), Exported::AsIs, true).is_err(), "replay must reject unchecked pf2");
        assert!(meta.adopt_stand_in_const(&mk_thm(pub_realized_thm_n, pf1), Exported::AsIs, true).unwrap().is_some());

        // 2. Direct stand-in tests for matching/mismatched adoption & private/public view rules.
        meta.enter_module(direct_stand_in_m);

        // 2a. Matching `(Thm, Thm)` with different incoming proof `pf2` MUST return installed `k` (`pf1`),
        // NEVER serialize unchecked `pf2`, and replay MUST reject unchecked `pf2` while accepting `pf1`.
        let thm_pf2 = mk_thm(dup_thm_n, pf2);
        let thm_pf1 = mk_thm(dup_thm_n, pf1);
        let adopted_thm = meta.adopt_stand_in_const(&thm_pf2, Exported::Axiom, false).unwrap().unwrap();
        match &adopted_thm.installed.kind {
            Kind::Thm { value, .. } => assert_eq!(value.expect_ready(), pf1, "must serialize installed proof pf1, not unchecked pf2"),
            other => panic!("expected Thm, got {other:?}"),
        }
        assert!(meta.adopt_stand_in_const(&thm_pf2, Exported::Axiom, true).is_err(), "replay must reject unchecked proof pf2");
        assert!(meta.adopt_stand_in_const(&thm_pf1, Exported::Axiom, true).unwrap().is_some());

        // 2b. Attempting to expose hidden `priv_thm` as `Exported::AsIs` with unchecked different proof `pf2` MUST fail.
        assert!(meta.adopt_stand_in_const(&mk_thm(priv_thm_n, pf2), Exported::AsIs, false).is_err());

        // 2c. Directional `(Axiom, Thm)` subsumption clamps `Exported::AsIs` to `Exported::Axiom`,
        // preventing public exposure of `priv_thm`'s body through a weaker `Axiom` export!
        let ax_for_priv_thm = Const { name: priv_thm_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false };
        let adopted_ax_thm = meta.adopt_stand_in_const(&ax_for_priv_thm, Exported::AsIs, false).unwrap().unwrap();
        assert_eq!(adopted_ax_thm.export, Exported::Axiom, "weaker Axiom export must clamp to Exported::Axiom");
        assert!(matches!(adopted_ax_thm.installed.kind, Kind::Thm { .. }));
        // Stale replay with `Exported::AsIs` on `(Axiom, Thm)` MUST be rejected.
        assert!(meta.adopt_stand_in_const(&ax_for_priv_thm, Exported::AsIs, true).is_err());

        // 2d. Reverse directional `(Thm, Axiom)` MUST be rejected (`Axiom` does not subsume `Thm`).
        assert!(meta.adopt_stand_in_const(&mk_thm(prop_ax_n, pf1), Exported::Axiom, false).is_err());

        // 2e. `(Axiom, Axiom)`: `isPropCheap` (`MyProp`) succeeds; general non-Prop (`MyNat`) MUST fail!
        let prop_ax = Const { name: prop_ax_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false };
        let nat_ax = Const { name: nat_ax_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        assert!(meta.adopt_stand_in_const(&prop_ax, Exported::AsIs, false).unwrap().is_some());
        assert!(meta.adopt_stand_in_const(&nat_ax, Exported::AsIs, false).is_err(), "non-Prop axiom pair must be rejected");

        // 2f. Private body exposure attempts `(Axiom, Def)` / `(Axiom, Opaque)` MUST be rejected!
        let ax_over_ax_def = Const { name: ax_def_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        let ax_over_priv_def = Const { name: priv_def_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        assert!(meta.adopt_stand_in_const(&ax_over_ax_def, Exported::AsIs, false).is_err());
        assert!(meta.adopt_stand_in_const(&ax_over_priv_def, Exported::AsIs, false).is_err());

        // 2g. Mismatched Def body, Induct collision, and self-duplicate MUST all be rejected!
        assert!(meta.adopt_stand_in_const(&mk_def(dup_def_n, one), Exported::AsIs, false).is_err());
        let dup_ind = Const {
            name: ind_n,
            lparams: vec![],
            ty: type0,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![ind_n], ctors: vec![], is_rec: false, reflexive: false, nnested: 0 },
            unsafe_: false,
        };
        assert!(meta.adopt_stand_in_const(&dup_ind, Exported::AsIs, false).is_err());
        let own_n = meta.st.names.of("DirectStandIn.own");
        meta.add_const(mk_def(own_n, zero), Exported::AsIs);
        assert!(meta.adopt_stand_in_const(&mk_def(own_n, zero), Exported::AsIs, false).is_err(), "self-adoption must be rejected");

        // 3. Downstream `PublicUser` view check:
        // - `priv_thm` (adopted via clamped `(Axiom, Thm)`) is seen ONLY as `Kind::Axiom`, NOT `Kind::Thm`!
        // - `priv_def` remains completely hidden (`None`) and `ax_def` remains `Kind::Axiom`!
        meta.enter_module(public_user_m);
        let seen_priv_thm = meta.find(priv_thm_n).expect("PublicUser sees adopted priv_thm as Axiom");
        assert!(matches!(seen_priv_thm.kind, Kind::Axiom), "PublicUser must not see private theorem body, got {:?}", seen_priv_thm.kind);
        assert!(meta.find(priv_def_n).is_none(), "PublicUser must not see rejected private def");
        let seen_ax_def = meta.find(ax_def_n).expect("PublicUser sees ax_def as Axiom");
        assert!(matches!(seen_ax_def.kind, Kind::Axiom), "PublicUser must not see private def body, got {:?}", seen_ax_def.kind);
    }

    #[test]
    fn stand_in_and_restore_install_entry_after_local_instance_do_not_panic() {
        use crate::info::Info;
        use crate::modules::Modules;
        use crate::record::Record;

        let mut st = crate::env::Store::empty();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(one);
        let mut meta = Meta::new(st, crate::env::Env::new(Vec::new()), Info::default());

        let base_m = meta.st.names.of("Base");
        let fail_m = meta.st.names.of("FailMod");
        let restored_m = meta.st.names.of("RestoredMod");
        let user_m = meta.st.names.of("UserMod");

        let mut modules = Modules::empty();
        let base_id = modules.add_module(base_m, &[], true);
        let fail_id = modules.add_module(fail_m, &[(base_id, true, false, false)], true);
        let restored_id = modules.add_module(restored_m, &[(base_id, true, false, false)], true);
        modules.add_module(
            user_m,
            &[(base_id, true, false, false), (fail_id, true, false, false), (restored_id, true, false, false)],
            true,
        );
        meta.modules = Some(modules);

        let cls_n = meta.st.names.of("Base.C");
        let cls_ty = meta.st.cnst(cls_n, &[]);
        let local_n1 = meta.st.names.of("FailMod.localInst1");
        let local_n2 = meta.st.names.of("FailMod.localInst2");
        let stand_in_inst_n = meta.st.names.of("FailMod.standInInst");
        let restored_inst_n = meta.st.names.of("RestoredMod.inst");

        meta.enter_module(base_m);
        meta.add_const(Const { name: cls_n, lparams: vec![], ty: type0, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_held_entry(&Record::Class { name: cls_n, out_params: vec![], out_level_params: vec![] });

        // 1. Elaborate `FailMod` with two local instances (pushed at `base` and `base + 1` in `inst_trie`,
        // so `base + 1` stays out of bounds after one stand-in registration).
        meta.enter_module(fail_m);
        meta.add_const(Const { name: local_n1, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_const(Const { name: local_n2, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.set_scope(&[], &[(local_n1, 1000), (local_n2, 1000)], &[]);
        assert_eq!(meta.local.local_count, 2);

        // 2. Fall back to a stand-in for `FailMod`: `enter_module_for_stand_in` truncates the local
        // instance suffix and enters `restore_view_only`. Installing a stand-in `Record::Instance`
        // sharing the same discrimination key must not touch stale `inst_trie` indices.
        meta.enter_module_for_stand_in(fail_m);
        let stand_in_mod = meta.modules.as_mut().unwrap().stand_in(fail_id);
        meta.modules.as_mut().unwrap().current = Some(stand_in_mod);
        meta.enter_stand_in_view();
        meta.add_const(Const { name: stand_in_inst_n, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.install_entry(&Record::Instance {
            name: stand_in_inst_n,
            class: Some(cls_n),
            priority: crate::record::InstancePriority::Small(1000),
            synth_order: vec![],
            scope: None,
            keys: vec!["const:Base.C:0".into()],
        });

        // 3. Same sequence for `enter_module_for_restore` after a module with two local instances.
        meta.enter_module(user_m);
        let user_local_n1 = meta.st.names.of("UserMod.localInst1");
        let user_local_n2 = meta.st.names.of("UserMod.localInst2");
        meta.add_const(Const { name: user_local_n1, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.add_const(Const { name: user_local_n2, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.set_scope(&[], &[(user_local_n1, 1000), (user_local_n2, 1000)], &[]);
        assert_eq!(meta.local.local_count, 2);

        meta.enter_module_for_restore(restored_m, false);
        meta.add_const(Const { name: restored_inst_n, lparams: vec![], ty: cls_ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        meta.install_entry(&Record::Instance {
            name: restored_inst_n,
            class: Some(cls_n),
            priority: crate::record::InstancePriority::Small(1000),
            synth_order: vec![],
            scope: None,
            keys: vec!["const:Base.C:0".into()],
        });
        // Consecutive restore without an intervening `enter_module` (`warm_restored_keyed_decodes`):
        // `prepare_instance_indexes` must keep `local.base`, `xcache` prefixes, and `xcands.lparams`
        // synced so `clone_module_view` does not truncate and `fork_realization` can look up instances.
        assert_eq!(meta.local.base, meta.info.instances.len());
        meta.enter_module_for_restore(user_m, true);
        let env = meta.realization_environment(true);
        let mut inner = meta.fork_realization(&env);
        assert_eq!(inner.info.instances.len(), meta.info.instances.len());
        assert_eq!(inner.get_instances(cls_ty).unwrap().len(), 2);
        meta.restore_realization(inner);

        // 4. Next elaboration rebuilds `inst_trie` cleanly and sees both installed instances.
        meta.enter_module(user_m);
        let visible_names: Vec<Name> = (0..meta.info.instances.len())
            .filter(|&i| meta.info.instance_visible(i as u32))
            .map(|i| meta.info.instances.at(i).name)
            .collect();
        assert!(visible_names.contains(&stand_in_inst_n), "downstream module must see stand-in instance");
        assert!(visible_names.contains(&restored_inst_n), "downstream module must see restored instance");
        assert!(!visible_names.contains(&local_n1), "truncated local instance must not survive");
        assert!(!visible_names.contains(&local_n2), "truncated local instance must not survive");
        let trie_names: Vec<Name> = meta
            .inst_trie
            .child_vals(crate::meta::discr::Key::Const(cls_n, 0))
            .into_iter()
            .map(|i| meta.info.instances.at(i as usize).name)
            .collect();
        assert!(trie_names.contains(&stand_in_inst_n), "rebuilt inst_trie must contain stand-in instance");
        assert!(trie_names.contains(&restored_inst_n), "rebuilt inst_trie must contain restored instance");
        assert!(!trie_names.contains(&local_n1) && !trie_names.contains(&local_n2));
        assert!(!trie_names.contains(&user_local_n1) && !trie_names.contains(&user_local_n2));
    }

    /// Two independently built sibling modules that both realize the same theorem (behind private imports, or in
    /// different import-rank positions) must produce the exact same `loaded_copy`, `loaded_copy_in`, and `adopt_const`
    /// result regardless of which sibling was installed first in parallel build order.
    #[test]
    fn loaded_copy_and_adopt_const_are_independent_of_module_install_order() {
        use crate::env::Block;

        let run = |install_beta_first: bool, direct_private: bool| -> (String, String, String) {
            let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
            let alpha_n = meta.st.names.of("Pkg.Alpha");
            let beta_n = meta.st.names.of("Pkg.Beta");
            let mid_a_n = meta.st.names.of("Pkg.MidA");
            let mid_b_n = meta.st.names.of("Pkg.MidB");
            let user_n = meta.st.names.of("Pkg.User");
            let real_n = meta.st.names.of("Origin.stripPis.eq_3");
            let pf_alpha_n = meta.st.names.of("_private.Pkg.Alpha.0.pf");
            let pf_beta_n = meta.st.names.of("_private.Pkg.Beta.0.pf");
            let pf_user_n = meta.st.names.of("_private.Pkg.User.0.pf");
            let prop = meta.st.prop();
            let pf_alpha = meta.st.cnst(pf_alpha_n, &[]);
            let pf_beta = meta.st.cnst(pf_beta_n, &[]);
            let pf_user = meta.st.cnst(pf_user_n, &[]);
            let mk_thm = |value: Expr| Const {
                name: real_n,
                lparams: vec![],
                ty: prop,
                kind: Kind::Thm { value: value.into(), all: Block::Alone },
                unsafe_: false,
            };

            let mut modules = Modules::empty();
            let (a, b) = if install_beta_first {
                let b = modules.add_module(beta_n, &[], true);
                let a = modules.add_module(alpha_n, &[], true);
                (a, b)
            } else {
                let a = modules.add_module(alpha_n, &[], true);
                let b = modules.add_module(beta_n, &[], true);
                (a, b)
            };
            let user_id = if direct_private {
                // Both siblings are directly privately imported (`Beta` then `Alpha` in header order).
                modules.add_module(user_n, &[(b, false, false, false), (a, false, false, false)], true)
            } else {
                // Both siblings sit behind private imports of `MidA`/`MidB`, so neither is in `User`'s
                // `header_modules` (`import_rank == u32::MAX` for both, exercising the module-name tie-breaker).
                let ma = modules.add_module(mid_a_n, &[(a, false, false, false)], true);
                let mb = modules.add_module(mid_b_n, &[(b, false, false, false)], true);
                modules.add_module(user_n, &[(ma, true, false, false), (mb, true, false, false)], true)
            };
            meta.modules = Some(modules);

            let install_alpha = |meta: &mut Meta| {
                meta.enter_module(alpha_n);
                meta.add_const(mk_thm(pf_alpha), Exported::Absent);
            };
            let install_beta = |meta: &mut Meta| {
                meta.enter_module(beta_n);
                meta.add_const(mk_thm(pf_beta), Exported::Absent);
            };
            if install_beta_first {
                install_beta(&mut meta);
                install_alpha(&mut meta);
            } else {
                install_alpha(&mut meta);
                install_beta(&mut meta);
            }

            meta.enter_module(user_n);
            let loaded = meta.modules.as_ref().unwrap().loaded(user_id);
            let visible = meta.modules.as_ref().unwrap().visible(user_id);
            let via_loaded_copy = meta.loaded_copy(real_n).expect("loaded copy");
            let via_loaded_copy_in = meta.loaded_copy_in(user_id, &loaded, &visible, real_n).expect("loaded copy in");
            assert_eq!(via_loaded_copy, via_loaded_copy_in);
            let chosen_mod = |idx: usize| {
                let ms = meta.modules.as_ref().unwrap();
                meta.st.names.display(ms.name(ms.of_const(idx)))
            };
            let m1 = chosen_mod(via_loaded_copy);
            let m2 = chosen_mod(via_loaded_copy_in);

            assert!(meta.adopt_const(&mk_thm(pf_user), Exported::Absent));
            let adopted = meta.env.get(&meta.st, real_n).unwrap();
            let pf_expr = meta.env.value(&meta.st, adopted).expect("theorem value");
            let pf_name = meta.st.const_name(pf_expr).unwrap();
            (m1, m2, meta.st.names.display(pf_name))
        };

        // Direct private imports (`Beta` then `Alpha`): `Alpha` has higher import rank and must win in both orders.
        let direct_ab = run(false, true);
        let direct_ba = run(true, true);
        assert_eq!(direct_ab, direct_ba);
        assert_eq!(direct_ab.0, "Pkg.Alpha");
        assert_eq!(direct_ab.2, "_private.Pkg.Alpha.0.pf");

        // Transitive private imports (both outside `header_modules`, rank ties at 0): lexicographically larger
        // module name (`Pkg.Beta`) wins deterministically in both install orders.
        let trans_ab = run(false, false);
        let trans_ba = run(true, false);
        assert_eq!(trans_ab, trans_ba);
        assert_eq!(trans_ab.0, "Pkg.Beta");
        assert_eq!(trans_ab.2, "_private.Pkg.Beta.0.pf");

        // Restore modes (`enter_module_for_restore` with warm_views=true and warm_views=false +
        // `ensure_restore_visibility`) must clear any previous module's stale `import_rank` so `loaded_copy`
        // agrees with `loaded_copy_in` regardless of sibling installation order.
        let run_restore = |install_beta_first: bool, warm_views: bool| -> (String, String, String) {
            let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
            let alpha_n = meta.st.names.of("Pkg.Alpha");
            let beta_n = meta.st.names.of("Pkg.Beta");
            let user_n = meta.st.names.of("Pkg.User");
            let real_n = meta.st.names.of("Origin.stripPis.eq_3");
            let pf_alpha_n = meta.st.names.of("_private.Pkg.Alpha.0.pf");
            let pf_beta_n = meta.st.names.of("_private.Pkg.Beta.0.pf");
            let pf_user_n = meta.st.names.of("_private.Pkg.User.0.pf");
            let prop = meta.st.prop();
            let pf_alpha = meta.st.cnst(pf_alpha_n, &[]);
            let pf_beta = meta.st.cnst(pf_beta_n, &[]);
            let pf_user = meta.st.cnst(pf_user_n, &[]);
            let mk_thm = |value: Expr| Const {
                name: real_n,
                lparams: vec![],
                ty: prop,
                kind: Kind::Thm { value: value.into(), all: Block::Alone },
                unsafe_: false,
            };

            let mut modules = Modules::empty();
            let (a, b) = if install_beta_first {
                let b = modules.add_module(beta_n, &[], true);
                let a = modules.add_module(alpha_n, &[], true);
                (a, b)
            } else {
                let a = modules.add_module(alpha_n, &[], true);
                let b = modules.add_module(beta_n, &[], true);
                (a, b)
            };
            let user_id = modules.add_module(user_n, &[(b, false, false, false), (a, false, false, false)], true);
            meta.modules = Some(modules);

            if install_beta_first {
                meta.enter_module(beta_n);
                meta.add_const(mk_thm(pf_beta), Exported::Absent);
                meta.enter_module(alpha_n);
                meta.add_const(mk_thm(pf_alpha), Exported::Absent);
            } else {
                meta.enter_module(alpha_n);
                meta.add_const(mk_thm(pf_alpha), Exported::Absent);
                meta.enter_module(beta_n);
                meta.add_const(mk_thm(pf_beta), Exported::Absent);
            }
            // Previous `enter_module` left a nonempty `self.import_rank` for the last sibling!
            assert!(!meta.import_rank.is_empty());

            meta.enter_module_for_restore(user_n, warm_views);
            if !warm_views {
                meta.ensure_restore_visibility();
            }
            let loaded = meta.modules.as_ref().unwrap().loaded(user_id);
            let visible = meta.modules.as_ref().unwrap().visible(user_id);
            let via_loaded_copy = meta.loaded_copy(real_n).expect("loaded copy");
            let via_loaded_copy_in = meta.loaded_copy_in(user_id, &loaded, &visible, real_n).expect("loaded copy in");
            assert_eq!(via_loaded_copy, via_loaded_copy_in);
            let chosen_mod = |idx: usize| {
                let ms = meta.modules.as_ref().unwrap();
                meta.st.names.display(ms.name(ms.of_const(idx)))
            };
            let m1 = chosen_mod(via_loaded_copy);
            let m2 = chosen_mod(via_loaded_copy_in);
            assert!(meta.adopt_const(&mk_thm(pf_user), Exported::Absent));
            let adopted = meta.env.get(&meta.st, real_n).unwrap();
            let pf_expr = meta.env.value(&meta.st, adopted).expect("theorem value");
            let pf_name = meta.st.const_name(pf_expr).unwrap();
            (m1, m2, meta.st.names.display(pf_name))
        };

        for warm_views in [true, false] {
            let r_ab = run_restore(false, warm_views);
            let r_ba = run_restore(true, warm_views);
            assert_eq!(r_ab, r_ba, "warm_views={warm_views}");
            assert_eq!(r_ab.0, "Pkg.Alpha");
            assert_eq!(r_ab.2, "_private.Pkg.Alpha.0.pf");
        }

        // Visible-through-adopters tie: `MidA` adopts private `Alpha`'s copy as `AsIs` and `MidB` adopts private
        // `Beta`'s copy as `AsIs`. Both copies are visible to `User` while both original owners have rank MAX.
        // `enter_module`, `enter_module_for_stand_in`, and `loaded_copy` must all agree regardless of install order.
        let run_adopted_visible = |install_beta_first: bool, stand_in: bool| -> (String, String) {
            let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
            let alpha_n = meta.st.names.of("Pkg.Alpha");
            let beta_n = meta.st.names.of("Pkg.Beta");
            let mid_a_n = meta.st.names.of("Pkg.MidA");
            let mid_b_n = meta.st.names.of("Pkg.MidB");
            let user_n = meta.st.names.of("Pkg.User");
            let real_n = meta.st.names.of("Origin.stripPis.eq_3");
            let pf_alpha_n = meta.st.names.of("_private.Pkg.Alpha.0.pf");
            let pf_beta_n = meta.st.names.of("_private.Pkg.Beta.0.pf");
            let prop = meta.st.prop();
            let pf_alpha = meta.st.cnst(pf_alpha_n, &[]);
            let pf_beta = meta.st.cnst(pf_beta_n, &[]);
            let mk_thm = |value: Expr| Const {
                name: real_n,
                lparams: vec![],
                ty: prop,
                kind: Kind::Thm { value: value.into(), all: Block::Alone },
                unsafe_: false,
            };

            let mut modules = Modules::empty();
            let (a, b) = if install_beta_first {
                let b = modules.add_module(beta_n, &[], true);
                let a = modules.add_module(alpha_n, &[], true);
                (a, b)
            } else {
                let a = modules.add_module(alpha_n, &[], true);
                let b = modules.add_module(beta_n, &[], true);
                (a, b)
            };
            let ma = modules.add_module(mid_a_n, &[(a, false, false, false)], true);
            let mb = modules.add_module(mid_b_n, &[(b, false, false, false)], true);
            modules.add_module(user_n, &[(ma, true, false, false), (mb, true, false, false)], true);
            meta.modules = Some(modules);

            let install_a = |meta: &mut Meta| {
                meta.enter_module(alpha_n);
                meta.add_const(mk_thm(pf_alpha), Exported::Absent);
                meta.enter_module(mid_a_n);
                assert!(meta.adopt_const(&mk_thm(pf_alpha), Exported::AsIs));
            };
            let install_b = |meta: &mut Meta| {
                meta.enter_module(beta_n);
                meta.add_const(mk_thm(pf_beta), Exported::Absent);
                meta.enter_module(mid_b_n);
                assert!(meta.adopt_const(&mk_thm(pf_beta), Exported::AsIs));
            };
            if install_beta_first {
                install_b(&mut meta);
                install_a(&mut meta);
            } else {
                install_a(&mut meta);
                install_b(&mut meta);
            }

            if stand_in {
                meta.enter_module_for_stand_in(user_n);
            } else {
                meta.enter_module(user_n);
            }
            let idx_env = meta.env.index_of(real_n).expect("env index");
            let idx_loaded = meta.loaded_copy(real_n).expect("loaded copy");
            assert_eq!(idx_env, idx_loaded);
            let ms = meta.modules.as_ref().unwrap();
            let owner = meta.st.names.display(ms.name(ms.of_const(idx_env)));
            let c = meta.env.at(&meta.st, idx_env);
            let pf_expr = meta.env.value(&meta.st, c).expect("theorem value");
            let pf_name = meta.st.names.display(meta.st.const_name(pf_expr).unwrap());
            (owner, pf_name)
        };

        for stand_in in [false, true] {
            let v_ab = run_adopted_visible(false, stand_in);
            let v_ba = run_adopted_visible(true, stand_in);
            assert_eq!(v_ab, v_ba, "stand_in={stand_in}");
            assert_eq!(v_ab.0, "Pkg.Beta");
            assert_eq!(v_ab.1, "_private.Pkg.Beta.0.pf");
        }
    }

    #[test]
    fn expr_eqv_distinguishes_non_dep_and_mdata_for_lossless_but_allows_lossy_reference() {
        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = meta.st.prop();
        let x = meta.st.names.of("x");
        let y = meta.st.names.of("y");
        let bvar0 = meta.st.bvar(0);
        let let_ty = meta.st.mk(crate::expr::E::Let(x, prop, prop, bvar0, false));
        let have_ty = meta.st.mk(crate::expr::E::Let(y, prop, prop, bvar0, true));
        let tag = meta.st.names.of("tag");
        let kv = meta.st.kv(&[(tag, crate::expr::KVal::Bool(true))]);
        let mdata_ty = meta.st.mdata(kv, let_ty);
        let pf = prop;
        let t_name = meta.st.names.of("T");
        let m_name = meta.st.names.of("M");
        let a_mod = meta.st.names.of("ModA");
        let mid_mod = meta.st.names.of("ModMid");
        let b_mod = meta.st.names.of("ModB");
        let b2_mod = meta.st.names.of("ModB2");
        let imp_mod = meta.st.names.of("ModImp");

        let mut modules = crate::modules::Modules::empty();
        let a_id = modules.add_module(a_mod, &[], true);
        let mid_id = modules.add_module(mid_mod, &[(a_id, false, false, false)], true);
        let b_id = modules.add_module(b_mod, &[(mid_id, false, false, false)], true);
        let _b2_id = modules.add_module(b2_mod, &[(mid_id, false, false, false)], true);
        let _imp_id = modules.add_module(imp_mod, &[(a_id, true, false, false), (b_id, true, false, false)], true);
        meta.modules = Some(modules);

        let mk_thm = |name, ty| Const {
            name,
            lparams: vec![],
            ty,
            kind: Kind::Thm { value: pf.into(), all: crate::env::Block::Alone },
            unsafe_: false,
        };
        let thm_have = mk_thm(t_name, have_ty);
        let thm_let = mk_thm(t_name, let_ty);
        let thm_mdata = mk_thm(m_name, mdata_ty);
        let thm_bare = mk_thm(m_name, let_ty);

        meta.enter_module(a_mod);
        meta.add_const(thm_have.clone(), Exported::AsIs);
        meta.add_const(thm_mdata.clone(), Exported::AsIs);
        let idx_t = meta.env.index_of(t_name).unwrap();
        let idx_m = meta.env.index_of(m_name).unwrap();

        // Both modules lossless: `can_adopt_const_at`, `check_stand_in_adoption`, and `subsumes` all reject
        // `nonDep` and metadata mismatches.
        meta.enter_module(b_mod);
        assert!(!meta.can_adopt_const_at(idx_t, &thm_let));
        assert!(!meta.can_adopt_const_at(idx_m, &thm_bare));
        assert!(meta.adopt_stand_in_const(&thm_let, Exported::AsIs, false).is_err());
        assert!(meta.adopt_stand_in_const(&thm_bare, Exported::AsIs, false).is_err());
        assert!(!meta.subsumes(&thm_let, Some(b_id), &thm_have, Some(a_id)));
        assert!(!meta.subsumes(&thm_bare, Some(b_id), &thm_mdata, Some(a_id)));

        // Install `B`'s own copies and verify `import_conflict` reports the conflict when both are lossless.
        meta.add_const(thm_let.clone(), Exported::AsIs);
        meta.add_const(thm_bare.clone(), Exported::AsIs);
        meta.enter_module(imp_mod);
        let conflict = meta.import_conflict().expect("lossless nonDep/mdata mismatch must conflict");
        assert!(conflict.contains("import ModB failed, environment already contains"), "{conflict}");

        // Marking either side as coming from a lossy binary reference allows `subsumes` and adoption modulo
        // `nonDep` and metadata.
        meta.modules.as_mut().unwrap().mark_lossy(a_id);
        assert!(meta.import_conflict().is_none(), "lossy reference copy must not conflict on nonDep/mdata");
        meta.enter_module(b2_mod);
        assert!(meta.can_adopt_const_at(idx_t, &thm_let));
        assert!(meta.can_adopt_const_at(idx_m, &thm_bare));
        assert!(meta.adopt_stand_in_const(&thm_let, Exported::AsIs, false).unwrap().is_some());
    }

    #[test]
    fn import_conflict_retains_exact_signature_across_lossy_intermediate_and_adopted_slots() {
        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let prop = meta.st.prop();
        let x = meta.st.names.of("x");
        let bvar0 = meta.st.bvar(0);
        let let_ty = meta.st.mk(crate::expr::E::Let(x, prop, prop, bvar0, false));
        let have_ty = meta.st.mk(crate::expr::E::Let(x, prop, prop, bvar0, true));
        let t_name = meta.st.names.of("T");
        let u_name = meta.st.names.of("U");
        let mk_thm = |name, ty| Const {
            name,
            lparams: vec![],
            ty,
            kind: Kind::Thm { value: prop.into(), all: crate::env::Block::Alone },
            unsafe_: false,
        };
        let thm_have = mk_thm(t_name, have_ty);
        let thm_let = mk_thm(t_name, let_ty);
        let u_have = mk_thm(u_name, have_ty);
        let u_let = mk_thm(u_name, let_ty);

        let a_mod = meta.st.names.of("A");
        let b_mod = meta.st.names.of("B");
        let c_mod = meta.st.names.of("C");
        let imp_abc = meta.st.names.of("ImpABC");
        let lossy_priv = meta.st.names.of("LossyPriv");
        let mid_priv = meta.st.names.of("MidPriv");
        let adopter_have = meta.st.names.of("AdopterHave");
        let adopter_let = meta.st.names.of("AdopterLet");
        let downstream_d = meta.st.names.of("DownstreamD");
        let imp_adopter_c = meta.st.names.of("ImpAdopterC");
        let imp_both_adopters = meta.st.names.of("ImpBothAdopters");

        let mut modules = crate::modules::Modules::empty();
        let a_id = modules.add_module(a_mod, &[], true);
        let b_id = modules.add_module(b_mod, &[], true);
        let c_id = modules.add_module(c_mod, &[], true);
        modules.add_module(imp_abc, &[(a_id, true, false, false), (b_id, true, false, false), (c_id, true, false, false)], true);

        let lp_id = modules.add_module(lossy_priv, &[], true);
        let mp_id = modules.add_module(mid_priv, &[(lp_id, false, false, false)], true);
        let ah_id = modules.add_module(adopter_have, &[(mp_id, true, false, false)], true);
        let al_id = modules.add_module(adopter_let, &[(mp_id, true, false, false)], true);
        let dd_id = modules.add_module(downstream_d, &[(ah_id, true, false, false)], true);
        modules.add_module(imp_adopter_c, &[(ah_id, true, false, false), (c_id, true, false, false)], true);
        modules.add_module(imp_both_adopters, &[(ah_id, true, false, false), (al_id, true, false, false)], true);
        modules.mark_lossy(b_id);
        modules.mark_lossy(lp_id);
        meta.modules = Some(modules);

        // 1. Intermediate lossy `B` between lossless `A` (`have`) and lossless `C` (`let`) must not mask `A` vs `C`.
        meta.enter_module(a_mod);
        meta.add_const(thm_have.clone(), Exported::AsIs);
        meta.enter_module(b_mod);
        meta.add_const(thm_let.clone(), Exported::AsIs);
        meta.enter_module(c_mod);
        meta.add_const(thm_let.clone(), Exported::AsIs);
        meta.enter_module(imp_abc);
        let conflict = meta.import_conflict().expect("lossy intermediate B must not hide A vs C mismatch");
        assert!(conflict.contains("import C failed, environment already contains 'T' from A"), "{conflict}");

        // 2. Lossless `AdopterHave` (`have`) adopting a private lossy `LossyPriv` (`let`) slot preserves its exact
        //    signature on serialized stand-in adoption, across form-only export updates, and for downstream adoption
        //    and importer conflict checks.
        meta.enter_module(lossy_priv);
        meta.add_const(u_let.clone(), Exported::AsIs);
        let idx_u = meta.env.index_of(u_name).unwrap();
        meta.enter_module(adopter_have);
        let stand_in_adoption = meta.adopt_stand_in_const(&u_have, Exported::AsIs, false).unwrap().unwrap();
        assert_eq!(stand_in_adoption.installed.ty, have_ty, "serialized stand-in adoption must retain lossless adopter type");
        assert_eq!(meta.current_adopted_exact_ty(u_name), Some(have_ty));
        assert!(meta.set_const_export(u_name, Exported::Axiom));
        assert_eq!(meta.modules.as_ref().unwrap().exported_form(ah_id, idx_u), Some(Exported::Axiom));
        assert_eq!(meta.current_adopted_exact_ty(u_name), Some(have_ty));
        assert!(meta.set_const_export(u_name, Exported::AsIs));
        // Downstream lossless `DownstreamD` importing `AdopterHave` must reject adopting `let` over `have`.
        meta.enter_module(downstream_d);
        assert!(!meta.can_adopt_const_at(idx_u, &u_let));
        assert!(meta.adopt_stand_in_const(&u_let, Exported::AsIs, false).is_err());

        // 3. Two lossless modules adopting the same private lossy slot with mismatched `nonDep` still conflict in an
        //    importer (even though `U` occupies only a single slot in `env`).
        meta.enter_module(adopter_let);
        assert!(meta.adopt_const(&u_let, Exported::AsIs));
        assert!(!meta.env.is_repeated(u_name));
        // Explicit target-module repack check for `DownstreamD` must still reject `let` while `AdopterLet` is current.
        let dd_loaded = meta.modules.as_mut().unwrap().loaded(dd_id);
        assert!(!meta.can_adopt_const_at_in(Some(dd_id), Some(&dd_loaded), idx_u, &u_let));
        meta.enter_module(imp_both_adopters);
        let conflict = meta.import_conflict().expect("lossless adopters with mismatched nonDep must conflict");
        assert!(conflict.contains("import AdopterLet failed, environment already contains 'U' from AdopterHave"), "{conflict}");

        // 4. Lossless adopter (`AdopterHave`) vs independent lossless module (`C`) with mismatched `nonDep`.
        meta.enter_module(c_mod);
        meta.add_const(u_let.clone(), Exported::AsIs);
        meta.enter_module(imp_adopter_c);
        let conflict = meta.import_conflict().expect("lossless adopter vs independent lossless module must conflict");
        assert!(conflict.contains("import C failed, environment already contains 'U' from AdopterHave"), "{conflict}");
    }

    #[test]
    fn public_view_finds_public_copy_when_private_copy_outranks_it() {
        use crate::core::Core as _;
        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let pub_mod = meta.st.names.of("PubMod");
        let priv_mod = meta.st.names.of("PrivMod");
        let consumer = meta.st.names.of("Consumer");
        let rev_consumer = meta.st.names.of("RevConsumer");
        let priv_only = meta.st.names.of("PrivOnly");
        let thm_name = meta.st.names.of("HasDerivAt.congr_simp");
        let def_name = meta.st.names.of("SharedDef");
        let prop = meta.st.prop();
        let thm = Const {
            name: thm_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: prop.into(), all: crate::env::Block::Alone },
            unsafe_: false,
        };
        let defn = Const {
            name: def_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false },
            unsafe_: false,
        };
        let mut modules = Modules::empty();
        let pub_id = modules.add_module(pub_mod, &[], true);
        let priv_id = modules.add_module(priv_mod, &[], true);
        // `Consumer`: `public import PubMod`, then private `import PrivMod` (higher rank in private view).
        modules.add_module(consumer, &[(pub_id, true, false, false), (priv_id, false, false, false)], true);
        // `RevConsumer`: private `import PrivMod` first, then `public import PubMod`.
        modules.add_module(rev_consumer, &[(priv_id, false, false, false), (pub_id, true, false, false)], true);
        // `PrivOnly`: only private `import PrivMod`.
        modules.add_module(priv_only, &[(priv_id, false, false, false)], true);
        meta.modules = Some(modules);

        meta.enter_module(pub_mod);
        meta.add_const(thm.clone(), Exported::AsIs);
        meta.add_const(defn.clone(), Exported::Axiom);
        let pub_thm_idx = meta.env.index_of(thm_name).unwrap();
        let pub_def_idx = meta.env.index_of(def_name).unwrap();

        meta.enter_module(priv_mod);
        meta.add_const(thm.clone(), Exported::AsIs);
        meta.add_const(defn.clone(), Exported::AsIs);
        let priv_thm_idx = meta.env.index_of(thm_name).unwrap();
        let priv_def_idx = meta.env.index_of(def_name).unwrap();
        assert_ne!(pub_thm_idx, priv_thm_idx);

        // In `Consumer`, `PrivMod` has higher import rank so `index_of` points to `PrivMod`'s slot.
        meta.enter_module(consumer);
        assert_eq!(meta.env.index_of(thm_name), Some(priv_thm_idx));
        assert!(meta.contains_public(thm_name));
        assert!(meta.has_exposed_body(thm_name));
        assert_eq!(meta.public_slot_form(thm_name), Some((pub_thm_idx, Exported::AsIs)));
        assert!(meta.contains_public(def_name));
        assert!(!meta.has_exposed_body(def_name));
        assert_eq!(meta.public_slot_form(def_name), Some((pub_def_idx, Exported::Axiom)));
        meta.exported_lookup = true;
        assert_eq!(meta.seen_form::<false>(thm_name), Some((pub_thm_idx, false)));
        assert_eq!(meta.seen_form::<false>(def_name), Some((pub_def_idx, true)));
        meta.exported_lookup = false;

        // In `RevConsumer`, `PrivMod` is at position 0 and `PubMod` at position 1: public holder pos must be 1.
        meta.enter_module(rev_consumer);
        let mut positions = rustc_hash::FxHashMap::default();
        positions.insert(priv_mod, 0);
        positions.insert(pub_mod, 1);
        assert_eq!(meta.module_holder_pos(thm_name, rev_consumer, &positions), Some(Some(0)));
        assert_eq!(meta.public_module_holder_pos(thm_name, rev_consumer, &positions), Some(Some(1)));
        assert_eq!(meta.env.index_of(def_name), Some(priv_def_idx));
        assert!(!meta.has_exposed_body(def_name));

        // In `PrivOnly`, neither constant is public.
        meta.enter_module(priv_only);
        assert!(!meta.contains_public(thm_name));
        assert!(!meta.has_exposed_body(thm_name));
        assert_eq!(meta.public_slot_form(thm_name), None);
        meta.exported_lookup = true;
        assert_eq!(meta.seen_form::<false>(thm_name), None);
        meta.exported_lookup = false;
    }

    #[test]
    fn module_base_len_and_local_const_len_ignore_earlier_workspace_modules() {
        use crate::core::Core;
        use crate::modules::Modules;
        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let mod_a = meta.n("ModA");
        let mod_b = meta.n("ModB");
        let c_a = meta.n("ModA.a");
        let c_b = meta.n("ModB.b");
        let prop = meta.st.prop();
        let mk_const = |name| Const {
            name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false,
        };
        let mut modules = Modules::empty();
        let a_id = modules.add_module(mod_a, &[], false);
        modules.add_module(mod_b, &[(a_id, true, false, false)], false);
        meta.modules = Some(modules);

        meta.enter_module(mod_a);
        assert_eq!(meta.local_const_len(), 0);
        meta.add_const(mk_const(c_a), Exported::AsIs);
        assert_eq!(meta.local_const_len(), 1);

        // Entering `ModB` after `ModA` added constants into the shared `Env`: `ModB` starts with 0 local constants.
        meta.enter_module(mod_b);
        assert_eq!(meta.module_base_len(), meta.env.len());
        assert_eq!(meta.local_const_len(), 0);
        meta.add_const(mk_const(c_b), Exported::AsIs);
        assert_eq!(meta.local_const_len(), 1);
    }

    #[test]
    fn forget_consts_keeps_earlier_workspace_module_installation() {
        use crate::core::Core;
        use crate::modules::Modules;
        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let mod_a1 = meta.n("ModA1");
        let mod_a2 = meta.n("ModA2");
        let mod_b = meta.n("ModB");
        let shared = meta.n("Shared.c");
        let prop = meta.st.prop();
        let mk_const = |name| Const {
            name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false,
        };
        let mut modules = Modules::empty();
        modules.add_module(mod_a1, &[], false);
        modules.add_module(mod_a2, &[], false);
        modules.add_module(mod_b, &[], false);
        meta.modules = Some(modules);

        // Two earlier workspace modules install `Shared.c` below `ModB`'s `module_base_len`.
        meta.enter_module(mod_a1);
        meta.add_const(mk_const(shared), Exported::AsIs);
        let idx_a1 = meta.env.index_of(shared).expect("ModA1 installation");

        meta.enter_module(mod_a2);
        meta.add_const(mk_const(shared), Exported::AsIs);
        let idx_a2 = meta.env.index_of(shared).expect("ModA2 installation");

        // `ModB` installs its own `Shared.c`, then forgets it (e.g. `withoutModifyingEnv`).
        meta.enter_module(mod_b);
        meta.add_const(mk_const(shared), Exported::AsIs);
        let idx_b = meta.env.index_of(shared).expect("ModB installation");
        assert_eq!(meta.env.copies(shared), Some([idx_a1 as u32, idx_a2 as u32, idx_b as u32].as_slice()));

        meta.forget_consts(&[shared]).expect("forget ModB constant");
        assert_eq!(
            meta.env.copies(shared),
            Some([idx_a1 as u32, idx_a2 as u32].as_slice()),
            "earlier workspace module installations must remain listed after forgetting ModB's copy"
        );
    }
}
