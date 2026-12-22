//! The modules of a snapshot's environment: the module each constant comes from, the modules each module imports and
//! how, and what each module's exported part shows, so that a declaration of module M can see what a build of M sees.
//!
//! `importModulesCore` loads private data throughout the import graph of a legacy file. A module-system file
//! sees an import's private declarations only through an uninterrupted chain of `import all` edges.
#![forbid(unsafe_code)]
use crate::env::{Const, Env, Kind};
use crate::name::{Name, Names, NameDelta};
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::sync::{Arc, Mutex, OnceLock};
use std::path::Path;

/// The modules a declaration sees, with private access and public re-export reachability tracked separately.
fn next_module_id() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

#[derive(Clone, Debug)]
pub struct ModuleSet {
    /// Two bits per module: whether its data and its private part are visible.
    access: crate::shared::Shared<Vec<u64>>,
    /// Modules reached entirely through public imports, including the current module.
    exported: crate::shared::Shared<Vec<u64>>,
    id: u64,
}

/// The two tables read by `sees_entry`. A module closure and a module header
/// can change independently. Weak identities track both without retaining either.
#[derive(Default)]
pub(crate) struct EntryView {
    access: Option<crate::shared::Identity<Vec<u64>>>,
    kinds: Option<crate::shared::Identity<Vec<bool>>>,
}

impl EntryView {
    /// Update the identities and report whether an entry can have changed visibility.
    pub(crate) fn update(&mut self, visible: Option<&ModuleSet>, modules: Option<&Modules>) -> bool {
        use crate::shared::{Identity, Shared};
        fn changed<T>(key: &mut Option<Identity<T>>, value: Option<&Shared<T>>) -> bool {
            match (&*key, value) {
                (Some(old), Some(current)) if old.is(current) => false,
                (None, None) => false,
                _ => {
                    *key = value.map(Shared::identity);
                    true
                }
            }
        }
        let access = changed(&mut self.access, visible.map(|v| &v.access));
        let kinds = changed(&mut self.kinds, modules.map(|m| &m.is_module));
        access || kinds
    }
}

impl PartialEq for ModuleSet {
    fn eq(&self, other: &Self) -> bool {
        self.access == other.access && self.exported == other.exported
    }
}

impl Eq for ModuleSet {}

impl ModuleSet {
    #[inline(always)]
    pub(crate) fn unique_id(&self) -> u64 { self.id }
    /// A fingerprint of the modules it holds and how: equal sets have equal identities.
    pub fn identity(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hash = rustc_hash::FxHasher::default();
        let trim = |v: &[u64]| { let n = v.iter().rposition(|&w| w != 0).map_or(0, |i| i + 1); v[..n].to_vec() };
        (trim(&self.access), trim(&self.exported)).hash(&mut hash);
        hash.finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustc_hash::FxHashSet;
    use crate::core::Core;
    use crate::env::Store;

    #[test]
    fn declaration_visibility_matches_effective_imports_on_branched_graphs() {
        for seed in 0..64u64 {
            let mut random = seed + 1;
            let mut next = || {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                random >> 32
            };
            let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
                is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
            for m in 0..16u32 {
                let mut imports = Vec::new();
                for dep in 0..m {
                    let bits = next();
                    if bits & 3 == 0 { imports.push((dep, bits & 4 != 0, bits & 8 != 0, bits & 16 != 0)); }
                }
                modules.add_module(Name(m + 1), &imports, next() & 1 != 0);
            }
            let check = |modules: &Modules| {
                for m in 0..modules.names.len() as u32 {
                    let expected: FxHashMap<_, _> = modules.effective_imports(m).into_iter().map(|e| (e.module, e)).collect();
                    let visible = modules.visible(m);
                    for dep in 0..modules.names.len() as u32 {
                        let entry = expected.get(&dep);
                        let flags = (visible.contains(dep), visible.private(dep), visible.exports(dep));
                        let header = (entry.is_some_and(|e| e.has_data), entry.is_some_and(|e| e.has_data && e.import_all),
                            entry.is_some_and(|e| e.is_exported));
                        assert_eq!(flags, if dep == m { (true, true, true) } else { header }, "seed {seed}, root {m}, import {dep}");
                    }
                }
            };
            check(&modules);
            let saved = modules.clone();
            let replacement = modules.stand_in(5);
            check(&modules);
            check(&saved);
            for (before, after) in saved.imports.iter().zip(modules.imports.iter()) {
                if before.iter().any(|i| i.module == 5) {
                    assert!(!after.iter().any(|i| i.module == 5));
                    assert!(after.iter().any(|i| i.module == replacement));
                } else {
                    assert!(std::ptr::eq(&**before, &**after), "an unchanged import list stays shared");
                }
            }
        }
    }

    #[test]
    fn from_import_graph_matches_add_module_visibility() {
        let edges = vec![
            vec![],
            vec![(0, true, false, false)],
            vec![(1, false, true, false)],
            vec![(1, true, false, false), (2, true, false, false)],
        ];
        let is_mod = vec![true, true, true, false];
        let graph = Modules::from_import_graph(&edges, &is_mod);
        let mut st = Store::empty();
        let mut manual = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        for (k, (imps, &m)) in edges.iter().zip(&is_mod).enumerate() {
            manual.add_module(st.names.of(&format!("M{k}")), imps, m);
        }
        for m in 0..edges.len() as u32 {
            assert_eq!(graph.visible(m), manual.visible(m), "module {m}");
        }
    }

    #[test]
    fn body_visibility_agrees_with_private_imports() {
        let edges = vec![
            vec![],
            vec![(0, true, true, false)],
            vec![(1, true, false, false)],
            vec![(2, false, true, false), (1, false, true, false)],
            vec![(3, false, false, false)],
        ];
        let modules = Modules::from_import_graph(&edges, &[true, true, true, true, false]);
        for m in 0..edges.len() as u32 {
            let (all, owners) = modules.body_visibility(m);
            let visible = modules.visible(m);
            for n in 0..m {
                assert_eq!(all || owners.contains(&n), visible.private(n), "module {m}, owner {n}");
            }
        }
        assert_eq!(modules.body_visibility(4), (true, vec![]));
    }

    #[test]
    fn imported_realization_scope_matches_its_module_instance_view() {
        use crate::{info::Info, meta::Meta};
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let class = m.st.names.of("Class");
        let global = m.st.names.of("global");
        let local = m.st.names.of("local");
        let sort = m.st.prop();
        let ty = m.st.cnst(class, &[]);
        for (name, ty) in [(class, sort), (global, ty), (local, ty)] {
            m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        }
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dependency = modules.add_module(m.st.names.of("Dependency"), &[], true);
        let current = m.st.names.of("Current");
        modules.add_module(current, &[(dependency, true, false, false)], true);
        for (i, c) in m.env.since(&m.st, 0).enumerate() { modules.push_const(dependency, i, c, Exported::AsIs); }
        m.info.classes.insert(class, Default::default());
        let record = serde_json::json!({"instance": ["global"], "class": ["Class"], "priority": 1000,
            "synthOrder": [], "scope": null, "keys": ["const:Class:0"]});
        let r = crate::record::Record::from_value(&mut m.st.names, &record).expect("a record");
        m.info.add_record(&mut m.st.names, &r, dependency);
        m.modules = Some(modules);
        m.enter_module(current);
        m.set_scope(&[], &[(local, 1000)], &[]);
        assert_eq!(m.get_instances(ty).unwrap().len(), 2);
        let imported = m.realization_environment(true);
        let mut inner = m.fork_realization(&imported);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        inner.set_scope(&[], &[], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        inner.set_scope(&[], &[(local, 1000)], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 2);
        inner.set_scope(&[], &[], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        m.restore_realization(inner);
        assert_eq!(m.get_instances(ty).unwrap().len(), 2);
    }

    #[test]
    fn axiom_exports_share_dependencies_and_isolate_realization_branches() {
        let constant = |i| Const { name: Name(i), lparams: vec![Name(10)], ty: crate::expr::Expr(i),
            kind: Kind::Axiom, unsafe_: false };
        let current: Axioms = [(0, constant(0))].into_iter().collect::<FxHashMap<_, _>>().into();
        let saved = current.clone();
        let dependency = current.get(&0, &constant(0)).unwrap() as *const Const;
        let cached = current.get(&1, &constant(1)).unwrap() as *const Const;
        assert_eq!(saved.get(&0, &constant(0)).unwrap() as *const Const, dependency);
        assert_eq!(current.get(&0, &constant(0)).unwrap() as *const Const, dependency);
        assert_eq!(saved.get(&1, &constant(1)).unwrap() as *const Const, cached);
        assert_eq!(current.get(&1, &constant(1)).unwrap() as *const Const, cached);
        assert_eq!(current.keys().count(), 1);
        assert_eq!(saved.keys().count(), 1);
    }

    #[test]
    fn concurrent_readers_materialize_axioms_in_their_own_term_space() {
        let exports = Axioms::from_indices([0]);
        std::thread::scope(|scope| {
            for id in 1..=4 {
                let reader = exports.clone();
                scope.spawn(move || {
                    let c = Const { name: Name(2), lparams: vec![], ty: crate::expr::Expr(id),
                        kind: Kind::Def { value: crate::expr::Expr(10), hints: crate::env::Hints::Opaque,
                            all: crate::env::Block::Alone, partial: false }, unsafe_: false };
                    let ax = reader.get(&0, &c).unwrap();
                    assert_eq!(ax.ty, c.ty);
                    assert!(std::ptr::eq(ax, reader.get(&0, &c).unwrap()));
                });
            }
        });
    }

    #[test]
    fn unread_dependency_axiom_views_are_shared_by_saved_branches() {
        let original = Const { name: Name(7), lparams: vec![Name(8)], ty: crate::expr::Expr(9),
            kind: Kind::Def { value: crate::expr::Expr(10), hints: crate::env::Hints::Opaque,
                all: crate::env::Block::Alone, partial: true }, unsafe_: false };
        let current = Axioms::from_indices([0]);
        let saved = current.clone();
        assert!(current.deferred.as_ref().unwrap().get(&0).unwrap().get().is_none());
        assert!(saved.deferred.as_ref().unwrap().get(&0).unwrap().get().is_none());
        let view = current.get(&0, &original).unwrap();
        assert!(matches!(view.kind, Kind::Axiom));
        assert_eq!((view.name, view.ty, &view.lparams), (original.name, original.ty, &original.lparams));
        assert!(view.unsafe_);
        assert!(std::ptr::eq(view, saved.get(&0, &original).unwrap()));
        assert!(matches!(original.kind, Kind::Def { partial: true, .. }));
        assert!(!original.unsafe_);

        let mut lane = Axioms::from_indices([0]);
        lane.layer_for_lane();
        let lane_view = lane.get(&0, &original).unwrap();
        assert!(matches!(lane_view.kind, Kind::Axiom));
        assert!(lane.deferred.as_ref().unwrap().get(&0).unwrap().get().is_none(), "lane axiom view must not write inherited OnceCell");
        assert!(std::ptr::eq(lane_view, lane.get(&0, &original).unwrap()));
    }

    #[test]
    fn cached_visibility_preserves_names_imports_and_adopted_axioms() {
        let dir = std::env::temp_dir().join(format!("leap-module-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut st = Store::empty();
        let mut env = Env::new(vec![]);
        env.push(Const { name: st.names.of("Origin.realized"), lparams: vec![], ty: st.prop(),
            kind: Kind::Thm { value: st.prop().into(), all: crate::env::Block::Alone }, unsafe_: false });
        std::fs::write(dir.join("modules.txt"), "Origin\nRealizing\nPublic\nAll\n").unwrap();
        std::fs::write(dir.join("imports.txt"), "\n0p\n1p\n0pa\n").unwrap();
        let recs = [1, 1, 1, 1].map(|n| crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, n] });
        std::fs::write(dir.join("modules.bin"), bytemuck::cast_slice(&recs)).unwrap();
        std::fs::write(dir.join("dups.bin"), bytemuck::cast_slice(&[[1u32, 0u32]])).unwrap();
        std::fs::write(dir.join("visibility.jsonl"), concat!(
            r#"{"module":true,"absent":[["Origin","realized"],["Absent",7]],"axioms":[]}"#, "\n",
            r#"{"module":true,"absent":[],"axioms":[["Origin","realized"]]}"#, "\n",
            r#"{"module":true,"absent":[],"axioms":[]}"#, "\n",
            r#"{"module":true,"absent":[],"axioms":[]}"#, "\n")).unwrap();
        let mut other = Store::empty();
        other.names.of("Origin.realized");
        let original = Modules::load_cached(&dir, &mut st.names, &env);
        std::fs::remove_file(dir.join("visibility.jsonl")).unwrap();
        let restored = Modules::load_cached(&dir, &mut other.names, &env);
        assert_eq!(st.names.len(), other.names.len());
        for i in 0..st.names.len() {
            assert_eq!(st.names.display(Name(i as u32)), other.names.display(Name(i as u32)));
        }
        for m in 0..4 {
            assert_eq!(original.visible(m), restored.visible(m));
            let indices: Vec<_> = (0..env.len()).filter(|&i| original.of_const(i) == m).collect();
            assert_eq!(original.constants(m).collect::<Vec<_>>(), indices);
            assert_eq!(restored.constants(m).collect::<Vec<_>>(), indices);
            let view = restored.visible(m);
            assert_eq!(original.exported_form(m, 0), restored.exported_form(m, 0));
            let actual = restored.as_seen(&view, 0, env.at(&st, 0));
            match m {
                0 | 1 | 3 => assert!(matches!(actual.unwrap().kind, Kind::Thm { .. })),
                2 => assert!(matches!(actual.unwrap().kind, Kind::Axiom)),
                _ => unreachable!(),
            }
        }
        let mut branch = restored.clone();
        branch.reserve_constants(4);
        branch.push_const(1, 4, env.at(&st, 0), Exported::AsIs);
        let mut sibling = restored.clone();
        sibling.push_const(2, 4, env.at(&st, 0), Exported::Absent);
        branch.adopt(2, 4, env.at(&st, 0), Exported::AsIs);
        assert_eq!(restored.constants(1).collect::<Vec<_>>(), Vec::<usize>::new());
        assert_eq!(branch.constants(0).collect::<Vec<_>>(), vec![0]);
        assert_eq!(branch.constants(1).collect::<Vec<_>>(), vec![4]);
        assert!(branch.constants(2).next().is_none());
        assert_eq!(sibling.constants(2).collect::<Vec<_>>(), vec![4]);
        assert!(sibling.constants(1).next().is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn stand_in_retains_unaffected_closures_across_bitset_growth() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dependency = modules.add_module(st.names.of("Dependency"), &[], true);
        let source = modules.add_module(st.names.of("Source"), &[(dependency, true, true, false)], true);
        let importer = modules.add_module(st.names.of("Importer"), &[(source, true, false, false)], true);
        let unrelated = modules.add_module(st.names.of("Unrelated"), &[(dependency, false, true, false)], true);
        for i in 4..64 {
            modules.add_module(st.names.of(&format!("Padding{i}")), &[], true);
        }
        let dependency_view = modules.visible(dependency);
        let unrelated_view = modules.visible(unrelated);
        assert!(modules.visible(importer).contains(source));
        let saved = modules.clone();
        let saved_view = saved.visible(importer);
        let shared_view = saved_view.clone();
        assert_eq!(saved_view.access.as_ptr(), shared_view.access.as_ptr());
        let mut without_source = shared_view;
        without_source.remove(source);
        assert!(saved_view.contains(source));
        assert!(!without_source.contains(source));
        let replacement = modules.stand_in(source);
        assert_eq!(replacement, 64);
        {
            let cached = modules.closures.lock().unwrap();
            assert_eq!(cached.get(&(dependency, ImportAccess::All, true)), Some(&dependency_view));
            assert_eq!(cached.get(&(unrelated, ImportAccess::All, true)), Some(&unrelated_view));
            assert!(!cached.contains_key(&(importer, ImportAccess::All, true)));
        }
        let actual = [dependency, importer, unrelated, replacement].map(|m| modules.visible(m));
        assert!(actual[1].contains(replacement));
        assert!(!actual[1].contains(source));
        assert_eq!(saved.visible(importer), saved_view);
        assert!(!saved.visible(importer).contains(replacement));
        modules.closures.lock().unwrap().clear();
        for (m, actual) in [dependency, importer, unrelated, replacement].into_iter().zip(actual) {
            let rebuilt = modules.visible(m);
            for i in 0..=replacement {
                assert_eq!((actual.contains(i), actual.private(i), has(&actual.exported, i)),
                    (rebuilt.contains(i), rebuilt.private(i), has(&rebuilt.exported, i)));
            }
        }
    }

    #[test]
    fn rollback_stand_in_restores_owner_imports_and_adoptions() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let src_name = st.names.of("Src");
        let src = modules.add_module(src_name, &[(dep, true, true, false)], true);
        let imp = modules.add_module(st.names.of("Imp"), &[(src, true, false, false)], true);
        let dummy = Const { name: st.names.of("c0"), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        modules.push_const(dep, 0, &dummy, Exported::AsIs);
        let start = modules.of_const.len();

        let stand_in = modules.stand_in(src);
        assert!(modules.is_stand_in(stand_in));
        assert_eq!(modules.index(src_name), Some(stand_in));
        assert!(modules.visible(imp).contains(stand_in));
        assert!(!modules.visible(imp).contains(src));

        modules.push_const(stand_in, start, &dummy, Exported::AsIs);
        modules.adopt(stand_in, 0, &dummy, Exported::Axiom);
        assert!(modules.adopted.contains_key(&0));

        modules.rollback_stand_in(stand_in, src, start);
        assert_eq!(modules.index(src_name), Some(src));
        assert!(!modules.is_stand_in(src));
        assert!(modules.visible(imp).contains(src));
        assert!(!modules.by_module.contains_key(&stand_in));
        assert!(!modules.adopted.contains_key(&0));
        assert_eq!(modules.of_const[start], crate::info::ALWAYS);
        assert_eq!(modules.form[start], Exported::Absent);
    }

    #[test]
    fn rollback_module_consts_clears_entries_and_adoptions() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let target = modules.add_module(st.names.of("Target"), &[(dep, true, true, false)], true);
        let dummy = Const { name: st.names.of("c0"), lparams: vec![], ty: st.prop(), kind: Kind::Axiom, unsafe_: false };
        modules.push_const(dep, 0, &dummy, Exported::AsIs);
        let start = modules.of_const.len();
        modules.push_const(target, start, &dummy, Exported::AsIs);
        modules.adopt(target, 0, &dummy, Exported::Axiom);

        modules.rollback_module_consts(target, start);
        assert!(!modules.by_module.contains_key(&target));
        assert!(!modules.adopted.contains_key(&0));
        assert_eq!(modules.of_const[start], crate::info::ALWAYS);
        assert_eq!(modules.form[start], Exported::Absent);
        assert_eq!(modules.of_const[0], dep);
    }

    #[test]
    fn effective_imports_follow_lean_import_rules() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let lib = modules.add_module(st.names.of("Lib"), &[(dep, false, false, false)], true);
        let tac = modules.add_module(st.names.of("Tac"), &[(dep, true, false, false)], true);
        let main = modules.add_module(st.names.of("Main"), &[(lib, true, false, false), (tac, true, false, true)], true);
        let flags = |e: &EffectiveImport| (e.module, e.is_exported, e.import_all, e.has_data, e.ir_phases);
        // `Lib`'s private import of `Dep` loads nothing; `meta import Tac` makes `Tac` and its closure compile-time.
        let got: Vec<_> = modules.effective_imports(main).iter().map(flags).collect();
        assert_eq!(got, vec![
            (lib, true, false, true, IrPhases::Runtime),
            (dep, true, false, true, IrPhases::Comptime),
            (tac, true, false, true, IrPhases::Comptime),
        ]);
        // `import all` of `Lib` loads its private import's IR; `Dep`, reached again through `Tac`'s public import,
        // gains its data and the IR of both phases.
        let user = modules.add_module(st.names.of("User"), &[(lib, false, true, false), (tac, true, false, true)], true);
        let got: Vec<_> = modules.effective_imports(user).iter().map(flags).collect();
        assert_eq!(got, vec![
            (dep, true, false, true, IrPhases::All),
            (lib, false, true, true, IrPhases::All),
            (tac, true, false, true, IrPhases::Comptime),
        ]);
    }

    #[test]
    fn a_module_reached_again_passes_on_its_own_import_flags() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let mid = modules.add_module(st.names.of("Mid"), &[(dep, true, false, false)], true);
        // `public meta import Mid`, then `public import Mid`: `Dep` is needed at run time too.
        let root = modules.add_module(st.names.of("Root"), &[(mid, true, false, true), (mid, true, false, false)], true);
        let got: Vec<_> = modules.effective_imports(root).iter().map(|e| (e.module, e.ir_phases)).collect();
        assert_eq!(got, vec![(dep, IrPhases::All), (mid, IrPhases::All)]);
    }

    #[test]
    fn dep_visibility_and_prefix_match_visible_and_import_order() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let core_a = modules.add_module(st.names.of("CoreA"), &[], true);
        let core_b = modules.add_module(st.names.of("CoreB"), &[(core_a, true, false, false)], true);
        let core_c = modules.add_module(st.names.of("CoreC"), &[(core_a, false, false, false), (core_b, true, false, false)], true);
        let core_leg = modules.add_module(st.names.of("CoreLeg"), &[(core_c, true, false, false)], false);
        let limit = 4usize;
        let proj_1 = modules.add_module(st.names.of("Proj1"), &[(core_b, true, false, false)], false);
        let proj_2 = modules.add_module(st.names.of("Proj2"), &[(core_a, true, false, false), (proj_1, true, false, false), (core_c, true, false, false)], false);
        let proj_mod = modules.add_module(st.names.of("ProjMod"), &[(core_c, false, true, false), (proj_1, true, false, false)], true);
        let proj_pub = modules.add_module(st.names.of("ProjPub"), &[(core_c, true, false, false), (core_leg, false, false, true)], true);
        let all_targets = [core_a, core_b, core_c, core_leg, proj_1, proj_2, proj_mod, proj_pub];
        let dv = modules.dep_visibility(limit);
        let mut pcache = LegacyPrefixCache::new(all_targets.len(), limit);
        for &t in &all_targets {
            let slow = modules.visible_uncached(t);
            for x in 0..limit as u32 {
                assert_eq!(dv.contains(t, x), slow.contains(x), "contains mismatch target={t} x={x}");
                assert_eq!(
                    dv.contains(t, x) && (dv.private(t, x) || !modules.is_module(x)),
                    modules.sees_entry(&slow, x, || true),
                    "sees_entry mismatch target={t} x={x}"
                );
            }
            let slow_prefix: Vec<(Name, bool)> = modules.import_order(t, &slow).into_iter()
                .filter(|&(nm, _)| nm != modules.name(t))
                .map_while(|(nm, priv_)| {
                    let id = modules.index(nm)?;
                    ((id as usize) < limit && id != core_b).then_some((nm, priv_))
                })
                .collect();
            let fast_prefix: Vec<(Name, bool)> = modules.dep_import_prefix(t, &dv, limit, &|x| x != core_b, &mut pcache)
                .into_iter()
                .map(|(id, priv_)| (modules.name(id), priv_))
                .collect();
            assert_eq!(fast_prefix, slow_prefix, "prefix mismatch target={t}");
        }
        let tv = modules.target_axiom_visibility(&all_targets);
        for &m in &all_targets {
            let slow = modules.visible_uncached(m);
            let mask = tv.mask(m);
            for (slot, &target) in all_targets.iter().enumerate() {
                let want = modules.is_module(m) && slow.contains(target) && !slow.private(target);
                let got = !mask.is_empty() && (mask[slot >> 6] & (1u64 << (slot & 63))) != 0;
                assert_eq!(got, want, "target_axiom_visibility mismatch m={m} target={target}");
            }
        }
    }

    #[test]
    fn target_axiom_visibility_matches_visible_randomized_multiword() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let mut seed: u64 = 0x517cc1b727220a95;
        let mut next = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let n = 140usize;
        let mut ids = Vec::with_capacity(n);
        for i in 0..n {
            let is_mod = (next() % 5) != 0;
            let mut imps = Vec::new();
            if i > 0 {
                let deg = (next() % 4) as usize;
                for _ in 0..deg {
                    let dep = ids[(next() as usize) % i];
                    let public = (next() % 3) != 0;
                    let all = (next() % 7) == 0;
                    let meta = (next() % 5) == 0;
                    imps.push((dep, public, all, meta));
                }
            }
            let id = modules.add_module(st.names.of(&format!("M{i}")), &imps, is_mod);
            ids.push(id);
        }
        // Choose > 64 targets to exercise multi-word bitsets.
        let targets: Vec<u32> = ids.iter().copied().step_by(2).collect();
        assert!(targets.len() > 64);
        let tv = modules.target_axiom_visibility(&targets);
        for &m in &ids {
            let slow = modules.visible_uncached(m);
            let mask = tv.mask(m);
            for (slot, &target) in targets.iter().enumerate() {
                let want = modules.is_module(m) && slow.contains(target) && !slow.private(target);
                let got = !mask.is_empty() && (mask[slot >> 6] & (1u64 << (slot & 63))) != 0;
                assert_eq!(got, want, "multiword mismatch m={m} target={target} slot={slot}");
            }
        }
    }

    #[test]
    fn import_order_and_rank_follow_the_modules_import_loads() {
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dep = modules.add_module(st.names.of("Dep"), &[], true);
        let lib = modules.add_module(st.names.of("Lib"), &[(dep, false, false, false)], true);
        let other = modules.add_module(st.names.of("Other"), &[(dep, true, false, false)], true);
        let main = modules.add_module(st.names.of("Main"), &[(lib, true, false, false), (other, true, false, false)], true);
        // `Lib`'s private import loads nothing: `Dep` is loaded through `Other`, after `Lib`.
        let rank = modules.import_rank(main);
        assert_eq!([lib, dep, other, main].map(|m| rank[m as usize]), [0, 1, 2, 3]);
        let order: Vec<_> = modules.import_order(main, &modules.visible(main)).into_iter().map(|(n, _)| n).collect();
        assert_eq!(order, [lib, dep, other, main].map(|m| modules.name(m)));
    }

    #[test]
    fn access_levels_survive_word_boundaries_and_removal_of_the_root() {
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(),
            names: vec![].into(), by_name: Default::default(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: Default::default(), adopted: Default::default(), adopted_bits: Default::default(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        for m in 0..96 { modules.add_module(Name(m + 1), &[], true); }
        let imports = [(31, true, false, false), (32, false, true, false), (64, true, true, false)];
        let root = modules.add_module(Name(97), &imports, true);
        let next = modules.add_module(Name(98), &imports, true);
        let mut view = modules.visible(root);
        for m in 0..=next {
            assert_eq!(view.contains(m), [31, 32, 64, root].contains(&m));
            assert_eq!(view.private(m), [32, 64, root].contains(&m));
            assert_eq!(view.exports(m), [31, 64, root].contains(&m));
        }
        view.remove(root);
        let mut later = modules.visible(next);
        later.remove(next);
        assert_eq!(view, later);
    }

    #[test]
    fn import_layers_match_record_replay_with_private_upgrades_and_replacements() {
        use crate::info::{Info, ALWAYS};
        let mut st = Store::empty();
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let a = modules.add_module(st.names.of("A"), &[], true);
        let mut chain = a;
        let mut pads = Vec::new();
        // The chain crosses a project checkpoint before the private-import fork.
        for i in 0..300 {
            chain = modules.add_module(st.names.of(&format!("Pad{i}")), &[(chain, true, false, false)], true);
            pads.push(chain);
        }
        let b = modules.add_module(st.names.of("B"), &[(chain, true, false, false)], true);
        let c = modules.add_module(st.names.of("C"), &[(a, false, true, false), (b, true, false, false)], true);
        let cls = st.names.of("Cls");
        let instance_leaf = |info: &Info| {
            use crate::meta::discr::Key;
            info.inst_trie.child_vals(Key::Const(cls, 0)).into_iter()
                .filter(|&index| info.instance_visible(index))
                .map(|index| {
                    let instance = info.instances.at(index as usize);
                    (instance.name, instance.prio.to_vec())
                }).collect::<Vec<_>>()
        };
        let private = crate::info::name(&mut st.names, &serde_json::json!(["_private", "A", 0, "inst"]));
        let public = st.names.of("inst");
        let mut info = Info::default();
        let mut records = vec![
            (ALWAYS, serde_json::json!({"namespace": ["Builtin"]})),
            (ALWAYS, serde_json::json!({"reducibility": ["red"], "scope": null, "status": "implicitReducible"})),
            (a, serde_json::json!({"alias": ["x"], "target": ["a"]})),
            (a, serde_json::json!({"reducibility": ["red"], "scope": null, "status": "reducible"})),
            (a, serde_json::json!({"instance": ["_private", "A", 0, "inst"], "class": ["Cls"], "priority": 1000, "synthOrder": [], "scope": null, "keys": ["const:Cls:0"]})),
            (a, serde_json::json!({"instance": ["inst"], "class": ["Cls"], "priority": 900, "synthOrder": [], "scope": null, "keys": ["const:Cls:0"]})),
            (b, serde_json::json!({"alias": ["x"], "target": ["b"]})),
            (b, serde_json::json!({"reducibility": ["red"], "scope": null, "status": "irreducible"})),
            (b, serde_json::json!({"instance": ["inst"], "class": ["Cls"], "priority": 500, "synthOrder": [], "scope": null, "keys": ["const:Cls:0"]})),
        ];
        for (i, m) in pads.into_iter().enumerate() {
            records.push((m, serde_json::json!({"alias": ["x"], "target": [format!("pad{i}")]})));
        }
        for (m, v) in &records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); info.add_record(&mut st.names, &r, *m); }
        let cache = std::env::temp_dir().join(format!("leap-view-layers-{}", std::process::id()));
        for run in 0..4 {
            if run > 0 {
                info = Info::default();
                for (m, v) in &records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); info.add_record(&mut st.names, &r, *m); }
            }
            if run > 0 { info.cache_views(&cache); }
            if run == 2 { info.plan_views(&modules, [a, b, c]); }
            if run == 3 { info.plan_views(&modules, [c]); }
            let targets: &[u32] = if run == 3 { &[c] } else { &[b, c, a, b, c] };
            for &m in targets {
                if run > 0 { modules.current = Some(m); }
                let visible = modules.visible(m);
                info.module_view(&st.names, &modules, &visible);
                let mut replay = Info::default();
                for (m, v) in &records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); replay.add_record(&mut st.names, &r, *m); }
                replay.view(&st.names, |m, private| m == ALWAYS || modules.sees_entry(&visible, m, || private));
                assert_eq!(info.aliases, replay.aliases);
                assert_eq!(info.namespaces, replay.namespaces);
                let red = st.names.of("red");
                assert_eq!(info.red.get(&red), replay.red.get(&red));
                assert!(info.red.get(&red).is_some());
                let actual = instance_leaf(&info);
                assert_eq!(actual, instance_leaf(&replay));
                assert_eq!(actual.iter().any(|&(name, _)| name == private), m != b);
                assert!(actual.iter().any(|&(name, _)| name == public));
            }
        }
        // Project sources arrive as the build proceeds; retiring cached prefixes must preserve their replay.
        let mut project = Info::default();
        let mut built_records = Vec::new();
        for (m, v) in records.iter().filter(|(m, _)| *m == ALWAYS) {
            let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record");
            project.add_record(&mut st.names, &r, *m);
            built_records.push((*m, v.clone()));
        }
        project.cache_views(&cache);
        project.plan_views(&modules, a..=c);
        for m in a..=c {
            for (source, v) in records.iter().filter(|(source, _)| *source == m) {
                let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record");
                project.add_record(&mut st.names, &r, *source);
                built_records.push((*source, v.clone()));
            }
            modules.current = Some(m);
            let visible = modules.visible(m);
            project.module_view(&st.names, &modules, &visible);
            let mut replay = Info::default();
            for (source, v) in &built_records { let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record"); replay.add_record(&mut st.names, &r, *source); }
            replay.view(&st.names, |source, private| source == ALWAYS || modules.sees_entry(&visible, source, || private));
            assert_eq!(project.aliases, replay.aliases);
            assert_eq!(instance_leaf(&project), instance_leaf(&replay));
        }
        // A replacement is loaded after its importers but takes the replaced module's place in their import order:
        // equal-name entries follow the import order, the replacement's before its importers'.
        let replacement = modules.stand_in(a);
        records.push((replacement, serde_json::json!({"alias": ["x"], "target": ["replacement"]})));
        let (m, v) = records.last().unwrap();
        let r = crate::record::Record::from_value(&mut st.names, &v).expect("a record");
        info.add_record(&mut st.names, &r, *m);
        modules.current = Some(b);
        let visible = modules.visible(b);
        info.module_view(&st.names, &modules, &visible);
        let x = st.names.of("x");
        let targets = info.alias_targets(x);
        assert_eq!(targets[0], st.names.of("b"));
        assert_eq!(targets.last(), Some(&st.names.of("replacement")));
        std::fs::remove_dir_all(cache).unwrap();
    }

    #[test]
    fn realized_ownership_merges_visible_forms_across_import_paths() {
        let mut st = Store::empty();
        let origin = st.names.of("Origin");
        let realizing = st.names.of("Realizing");
        let importer = st.names.of("Importer");
        let only_origin = st.names.of("OnlyOrigin");
        let all_origin = st.names.of("AllOrigin");
        let c = Const { name: st.names.of("Origin.realized"), lparams: vec![], ty: st.prop(),
            kind: Kind::Thm { value: st.prop().into(), all: crate::env::Block::Alone }, unsafe_: false };
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let a = modules.add_module(origin, &[], true);
        let b = modules.add_module(realizing, &[(a, true, false, false)], true);
        let d = modules.add_module(importer, &[(a, true, false, false), (b, true, false, false)], true);
        let e = modules.add_module(only_origin, &[(a, true, false, false)], true);
        let f = modules.add_module(all_origin, &[(a, true, true, false)], true);
        modules.push_const(a, 0, &c, Exported::Absent);
        modules.adopt(b, 0, &c, Exported::Axiom);
        // A module sees the original theorem it realizes, even when the first owner hides it.
        assert!(matches!(modules.as_seen(&modules.visible(b), 0, &c).unwrap().kind, Kind::Thm { .. }));
        // Ordinary import sees only the realizing module's axiom view; unrelated imports cannot see it.
        assert!(matches!(modules.as_seen(&modules.visible(d), 0, &c).unwrap().kind, Kind::Axiom));
        assert!(modules.as_seen(&modules.visible(e), 0, &c).is_none());
        assert!(matches!(modules.as_seen(&modules.visible(f), 0, &c).unwrap().kind, Kind::Thm { .. }));
        assert_eq!(modules.exported_form(a, 0), Some(Exported::Absent));
        assert_eq!(modules.exported_form(b, 0), Some(Exported::Axiom));
        // A weaker first import does not hide a full theorem independently exported by another owner.
        modules.form[0] = Exported::Axiom;
        modules.adopted.get_mut(&0).unwrap()[0].1 = Exported::AsIs;
        assert!(matches!(modules.as_seen(&modules.visible(d), 0, &c).unwrap().kind, Kind::Thm { .. }));
        assert!(matches!(c.kind, Kind::Thm { .. }));
    }

    #[test]
    fn exported_defeq_scopes_constant_views_and_reduction_caches() {
        use crate::{env::{Block, Hints}, meta::Meta};

        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let dependency_name = m.st.names.of("Dependency");
        let current_name = m.st.names.of("Current");
        let legacy_name = m.st.names.of("Legacy");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(),
            names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(),
            axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let dependency = modules.add_module(dependency_name, &[], true);
        let current = modules.add_module(current_name, &[(dependency, false, false, false)], true);
        modules.add_module(legacy_name, &[(current, true, true, false)], false);
        m.modules = Some(modules);
        let prop = m.st.prop();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let hidden = m.st.names.of("Current.hiddenBody");
        let exposed = m.st.names.of("Current.exposedBody");
        let helper = m.st.names.of("Current.pendingHelper");
        let private_import = m.st.names.of("Dependency.body");
        let definition = Const { name: hidden, lparams: vec![], ty, unsafe_: false,
            kind: Kind::Def { value: prop, hints: Hints::Abbrev, all: Block::Alone, partial: false } };
        m.enter_module(dependency_name);
        m.add_const(Const { name: private_import, ..definition.clone() }, Exported::AsIs);
        m.enter_module(current_name);
        m.add_const(definition.clone(), Exported::Axiom);
        m.add_const(Const { name: exposed, ..definition.clone() }, Exported::AsIs);
        m.aux.push(Const { name: helper, ..definition }, Exported::Axiom);
        let hidden = m.st.cnst(hidden, &[]);
        let exposed = m.st.cnst(exposed, &[]);
        let helper = m.st.cnst(helper, &[]);
        let private_import = m.st.cnst(private_import, &[]);

        for expr in [hidden, helper] {
            assert!(m.is_def_eq(expr, prop).unwrap());
            assert!(!m.is_def_eq_exported(expr, prop).unwrap());
            assert!(m.is_def_eq(expr, prop).unwrap());
        }
        assert!(m.is_def_eq(private_import, prop).unwrap());
        assert!(!m.is_def_eq_exported(private_import, prop).unwrap_or(false));
        assert!(m.is_def_eq_exported(exposed, prop).unwrap());
        m.with_zeta_delta(false, FxHashSet::default(), |m| {
            assert!(m.is_def_eq(hidden, prop).unwrap());
            assert!(!m.is_def_eq_exported(hidden, prop).unwrap());
        });
        m.enter_module(legacy_name);
        assert!(m.is_def_eq_exported(hidden, prop).unwrap());
    }

    #[test]
    fn realization_replay_replaces_only_its_owners_public_view() {
        let mut st = Store::empty();
        let c = Const { name: st.names.of("Origin.realized"), lparams: vec![], ty: st.prop(),
            kind: Kind::Thm { value: st.prop().into(), all: crate::env::Block::Alone }, unsafe_: false };
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let origin = modules.add_module(st.names.of("Origin"), &[], true);
        let realizing = modules.add_module(st.names.of("Realizing"), &[], true);
        let only_origin = modules.add_module(st.names.of("OnlyOrigin"), &[(origin, true, false, false)], true);
        let both = modules.add_module(st.names.of("Both"), &[(origin, true, false, false), (realizing, true, false, false)], true);
        modules.push_const(origin, 0, &c, Exported::AsIs);
        modules.adopt(realizing, 0, &c, Exported::AsIs);
        modules.adopt(origin, 0, &c, Exported::Axiom);
        assert_eq!(modules.exported_form(origin, 0), Some(Exported::Axiom));
        assert_eq!(modules.exported_form(realizing, 0), Some(Exported::AsIs));
        assert!(matches!(modules.as_seen(&modules.visible(only_origin), 0, &c).unwrap().kind, Kind::Axiom));
        assert!(matches!(modules.as_seen(&modules.visible(both), 0, &c).unwrap().kind, Kind::Thm { .. }));
        modules.adopt(realizing, 0, &c, Exported::Axiom);
        assert_eq!(modules.adopted[&0].len(), 1);
        assert_eq!(modules.exported_form(realizing, 0), Some(Exported::Axiom));
        assert!(matches!(modules.as_seen(&modules.visible(both), 0, &c).unwrap().kind, Kind::Axiom));
        assert!(matches!(c.kind, Kind::Thm { .. }));
    }

    #[test]
    fn environment_rollback_releases_adopted_and_new_declarations() {
        use crate::{core::Core, meta::Meta};

        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let origin = meta.st.names.of("Origin");
        let current = meta.st.names.of("Current");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(), of_const: vec![].into(),
            form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let origin_index = modules.add_module(origin, &[], true);
        modules.add_module(current, &[(origin_index, true, false, false)], true);
        meta.modules = Some(modules);
        let imported = meta.st.names.of("realized");
        let fresh = meta.st.names.of("temporary");
        let decl = Const { name: imported, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(origin);
        meta.add_const(decl.clone(), Exported::Absent);
        let imported_slot = meta.env.index_of(imported).unwrap();
        meta.enter_module(current);
        assert!(meta.find(imported).is_none());
        assert!(meta.adopt_const(&decl, Exported::AsIs));
        meta.add_const(Const { name: fresh, ..decl.clone() }, Exported::AsIs);
        let fresh_slot = meta.env.index_of(fresh).unwrap();
        assert!(meta.find(imported).is_some());
        assert!(meta.find(fresh).is_some());

        meta.forget_consts(&[imported, fresh]).unwrap();
        assert_eq!(meta.env.index_of(imported), Some(imported_slot));
        assert!(meta.find(imported).is_none());
        assert!(meta.env.get(&meta.st, fresh).is_none());
        assert!(meta.find(fresh).is_none());
        meta.enter_module(origin);
        assert!(meta.find(imported).is_some());

        meta.enter_module(current);
        assert!(meta.adopt_const(&decl, Exported::AsIs));
        meta.add_const(Const { name: fresh, ..decl }, Exported::AsIs);
        assert_eq!(meta.env.index_of(imported), Some(imported_slot));
        assert_ne!(meta.env.index_of(fresh).unwrap(), fresh_slot);
        assert!(meta.find(imported).is_some());
        assert!(meta.find(fresh).is_some());
    }

    #[test]
    fn unrelated_realizations_get_their_own_declaration_slots() {
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let second = meta.st.names.of("Second");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        modules.add_module(first, &[], true);
        modules.add_module(second, &[], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(first);
        meta.add_const(declaration.clone(), Exported::AsIs);
        let original = meta.env.index_of(name).unwrap();
        meta.enter_module(second);
        assert!(!meta.adopt_const(&declaration, Exported::AsIs));
        meta.add_const(declaration, Exported::AsIs);
        let second_copy = meta.env.index_of(name).unwrap();
        assert_ne!(original, second_copy);
        meta.enter_module(first);
        assert_eq!(meta.env.index_of(name), Some(original));
        meta.enter_module(second);
        assert_eq!(meta.env.index_of(name), Some(second_copy));
    }

    /// A module whose environment has another's realization only through a private import of its import (Lean's
    /// import loads it, though names do not resolve to it) adopts that realization rather than declaring its own.
    #[test]
    fn realizations_behind_private_imports_are_adopted() {
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let middle = meta.st.names.of("Middle");
        let current = meta.st.names.of("Current");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let f = modules.add_module(first, &[], true);
        let m = modules.add_module(middle, &[(f, false, false, false)], true);
        modules.add_module(current, &[(m, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(first);
        meta.add_const(declaration.clone(), Exported::AsIs);
        let original = meta.env.index_of(name).unwrap();
        meta.enter_module(current);
        assert!(!meta.sees_name(name));
        assert_eq!(meta.loaded_copy(name), Some(original));
        assert!(meta.adopt_const(&declaration, Exported::AsIs));
        assert_eq!(meta.env.index_of(name), Some(original));
        assert!(!meta.env.is_repeated(name));
    }

    /// A module holds the copy of a realization it adopted although its importer does not load the copy's own
    /// module (Lean's import merged two independent realizations): the importer finds the name in the adopter.
    #[test]
    fn adopters_of_unloaded_copies_hold_them() {
        use crate::core::Core;
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let origin = meta.st.names.of("Origin");
        let adopter = meta.st.names.of("Adopter");
        let importer = meta.st.names.of("Importer");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        modules.add_module(origin, &[], true);
        let a = modules.add_module(adopter, &[], true);
        modules.add_module(importer, &[(a, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(origin);
        meta.add_const(declaration.clone(), Exported::AsIs);
        let i = meta.env.index_of(name).unwrap();
        meta.modules.as_mut().unwrap().adopt(a, i, &declaration, Exported::AsIs);
        meta.enter_module(importer);
        assert_eq!(meta.module_holders(name), vec![adopter]);
    }

    #[test]
    fn first_holder_depends_on_the_imported_part() {
        use crate::core::Core;
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let second = meta.st.names.of("Second");
        let ordinary = meta.st.names.of("Ordinary");
        let all = meta.st.names.of("All");
        let mut modules = Modules::empty();
        let a = modules.add_module(first, &[], true);
        let b = modules.add_module(second, &[], true);
        modules.add_module(ordinary, &[(a, true, false, false), (b, true, false, false)], true);
        modules.add_module(all, &[(a, false, true, false), (b, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let decl = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };
        meta.enter_module(first);
        meta.add_const(decl.clone(), Exported::Absent);
        let i = meta.env.index_of(name).unwrap();
        meta.modules.as_mut().unwrap().adopt(b, i, &decl, Exported::Axiom);

        let positions = [(first, 0), (second, 1)].into_iter().collect();
        meta.enter_module(ordinary);
        assert_eq!(meta.module_holders(name), vec![second]);
        assert_eq!(meta.module_holder_pos(name, ordinary, &positions), Some(Some(1)));
        meta.enter_module(all);
        assert_eq!(meta.module_holders(name), vec![first, second]);
        assert_eq!(meta.module_holder_pos(name, all, &positions), Some(Some(0)));
    }

    /// A realization the module's environment has only behind a private import of its import is in no module of
    /// the module's `getModuleIdxFor?`: a constant's holders are the imports whose data the module loads.
    #[test]
    fn realizations_behind_private_imports_have_no_holders() {
        use crate::core::Core;
        let mut meta = crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let first = meta.st.names.of("First");
        let middle = meta.st.names.of("Middle");
        let current = meta.st.names.of("Current");
        let direct = meta.st.names.of("Direct");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(),
            of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let f = modules.add_module(first, &[], true);
        let m = modules.add_module(middle, &[(f, false, false, false)], true);
        modules.add_module(current, &[(m, true, false, false)], true);
        modules.add_module(direct, &[(f, true, false, false)], true);
        meta.modules = Some(modules);
        let name = meta.st.names.of("realized");
        let declaration = Const { name, lparams: vec![], ty: meta.st.prop(), kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(first);
        meta.add_const(declaration.clone(), Exported::AsIs);
        meta.enter_module(current);
        assert_eq!(meta.loaded_copy(name), meta.env.index_of(name));
        assert!(meta.module_holders(name).is_empty());
        meta.enter_module(direct);
        assert_eq!(meta.module_holders(name), vec![first]);
    }

    #[test]
    fn exposed_body_uses_public_paths_and_all_realizing_owners() {
        let mut st = Store::empty();
        let nat = st.names.of("Nat");
        let ty = st.cnst(nat, &[]);
        let c = Const { name: st.names.of("Origin.realized"), lparams: vec![], ty,
            kind: Kind::Def { value: st.nat_lit(0), hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(), imports: vec![].into(),
            is_module: vec![].into(), of_const: vec![].into(), form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        let origin = modules.add_module(st.names.of("Origin"), &[], true);
        let realizing = modules.add_module(st.names.of("Realizing"), &[], true);
        let public = modules.add_module(st.names.of("Public"), &[(origin, true, false, false)], true);
        let private = modules.add_module(st.names.of("Private"), &[(origin, false, false, false)], true);
        let private_all = modules.add_module(st.names.of("PrivateAll"), &[(origin, false, true, false)], true);
        let reexport = modules.add_module(st.names.of("Reexport"), &[(realizing, true, false, false)], true);
        let diamond = modules.add_module(st.names.of("Diamond"), &[(public, true, false, false), (private, true, false, false)], true);
        modules.push_const(origin, 0, &c, Exported::AsIs);
        assert!(modules.exposed(0, Some(&modules.visible(public))));
        assert!(modules.contains_public(0, Some(&modules.visible(public))));
        assert!(!modules.exposed(0, Some(&modules.visible(private))));
        assert!(!modules.contains_public(0, Some(&modules.visible(private))));
        assert!(!modules.exposed(0, Some(&modules.visible(private_all))));
        assert!(!modules.contains_public(0, Some(&modules.visible(private_all))));
        // A later public route upgrades a module first visited along a private route.
        assert!(modules.exposed(0, Some(&modules.visible(diamond))));
        assert!(modules.contains_public(0, Some(&modules.visible(diamond))));
        modules.form[0] = Exported::Absent;
        assert!(!modules.contains_public(0, Some(&modules.visible(public))));
        modules.adopt(realizing, 0, &c, Exported::AsIs);
        assert!(modules.exposed(0, Some(&modules.visible(reexport))));
        assert!(!modules.exposed(0, Some(&modules.visible(public))));
        modules.adopted.get_mut(&0).unwrap()[0].1 = Exported::Axiom;
        assert!(!modules.exposed(0, Some(&modules.visible(reexport))));
        assert!(modules.contains_public(0, Some(&modules.visible(reexport))));
    }

    /// A type that was not a class reads as one once its class record is in force in the same command, and not once a
    /// restored environment drops the record, whatever was asked of it before.
    #[test]
    fn a_class_recorded_mid_command_is_a_class_to_later_queries() {
        use crate::meta::Meta;
        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let current = meta.st.names.of("Current");
        let mut modules = Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), by_module: Default::default(), names: vec![].into(),
            by_name: FxHashMap::default().into(), imports: vec![].into(), is_module: vec![].into(), of_const: vec![].into(),
            form: vec![].into(), axioms: FxHashMap::default().into(), adopted: FxHashMap::default().into(), adopted_bits: Vec::new().into(), base_lossy_until: 0, lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() };
        modules.add_module(current, &[], true);
        meta.modules = Some(modules);
        meta.enter_module(current);
        let foo = meta.st.names.of("Foo");
        let ty = meta.st.prop();
        meta.add_const(Const { name: foo, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        let class = meta.st.cnst(foo, &[]);
        assert_eq!(meta.is_class(class).unwrap(), None);
        let before = meta.environment_checkpoint();
        meta.add_entry(&crate::record::Record::Class { name: foo, out_params: vec![], out_level_params: vec![] });
        assert_eq!(meta.is_class(class).unwrap(), Some(foo));
        meta.restore_environment(&before);
        assert_eq!(meta.is_class(class).unwrap(), None);
    }

    #[test]
    fn lazy_axiom_cache_handles_sibling_reuse_and_lane_isolation() {
        let mut st = Store::empty();
        let a_mod = st.names.of("ModA");
        let b_mod = st.names.of("ModB");
        let foo = st.names.of("foo");
        let bar = st.names.of("bar");
        let prop = st.prop();
        let ty_bar = crate::expr::Expr(99);
        let c_foo = Const { name: foo, lparams: vec![], ty: prop, kind: Kind::Def { value: prop, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: true }, unsafe_: false };
        let c_bar = Const { name: bar, lparams: vec![], ty: ty_bar, kind: Kind::Def { value: prop, hints: crate::env::Hints::Opaque, all: crate::env::Block::Alone, partial: false }, unsafe_: false };

        let mut base = Modules {
            current: None, closures: Default::default(), headers: Default::default(), server: Default::default(),
            by_module: Default::default(), names: vec![].into(), by_name: FxHashMap::default().into(),
            imports: vec![].into(), is_module: vec![].into(), of_const: vec![].into(),
            form: vec![].into(), axioms: Default::default(), adopted: FxHashMap::default().into(),
            adopted_bits: Vec::new().into(),
            base_lossy_until: 0,
            lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(),
            state_gen: next_module_id(), graph_gen: next_module_id(),
        };
        let ma = base.add_module(a_mod, &[], true);
        let mb = base.add_module(b_mod, &[(ma, true, false, false)], true);

        // Sibling clones push distinct constants at the same index 0.
        let mut left = base.clone();
        let mut right = base.clone();
        left.push_lazy_const(ma, 0, Exported::Axiom);
        right.push_lazy_const(ma, 0, Exported::Axiom);

        let view = left.visible(mb);
        let ax_foo = left.as_seen(&view, 0, &c_foo).expect("foo axiom");
        assert_eq!(ax_foo.name, foo);
        assert!(matches!(ax_foo.kind, Kind::Axiom));
        assert!(ax_foo.unsafe_, "partial def exported as unsafe axiom");

        let ax_bar = right.as_seen(&view, 0, &c_bar).expect("bar axiom");
        assert_eq!(ax_bar.name, bar);
        assert_eq!(ax_bar.ty, ty_bar);
        assert!(matches!(ax_bar.kind, Kind::Axiom));
        assert!(!ax_bar.unsafe_, "theorem exported as safe axiom");

        // Forked lane materializes new indices into `lane` without mutating inherited `cache`.
        let mut lane = left.clone();
        lane.layer_for_lane();
        lane.push_lazy_const(ma, 1, Exported::Axiom);
        let ax_lane = lane.as_seen(&view, 1, &c_bar).expect("lane axiom");
        assert_eq!(ax_lane.name, bar);
        assert!(left.axioms.cache.by_idx.lock().unwrap().get(&1).is_none());
    }

    #[test]
    fn load_cached_tracks_lossy_modules_and_sparse_binary_exports() {
        let dir = std::env::temp_dir().join(format!("leap-modules-lossy-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let art_dir = dir.join("artifact-snap");
        let sparse_dir = dir.join("sparse-snap");
        std::fs::create_dir_all(&art_dir).unwrap();
        std::fs::create_dir_all(&sparse_dir).unwrap();

        let write_common = |d: &Path| {
            std::fs::write(d.join("modules.txt"), "ModExact\nModLossy\nelab.«13407»\n").unwrap();
            std::fs::write(d.join("imports.txt"), "\n0p\n0p\n").unwrap();
            std::fs::write(d.join("visibility.jsonl"), "{\"module\":true}\n{\"module\":true}\n{\"module\":true}\n").unwrap();
            let recs = [
                crate::env::ModuleRec { hash: 0, bounds: [0; 8] },
                crate::env::ModuleRec { hash: 0, bounds: [0; 8] },
                crate::env::ModuleRec { hash: 0, bounds: [0; 8] },
            ];
            std::fs::write(d.join("modules.bin"), bytemuck::cast_slice(&recs)).unwrap();
        };

        // 1. Artifact snapshot with `lossy-modules.txt`: only listed modules (including escaped numeric components)
        //    are lossy across both cold and cached loads.
        write_common(&art_dir);
        std::fs::write(art_dir.join("export-format"), "leap-artifact-test\n").unwrap();
        std::fs::write(art_dir.join(crate::build::deps::LOSSY_MODULES), "ModLossy\nelab.«13407»\n").unwrap();
        let env = Env::new(Vec::new());
        let mut names = Names::new();
        let cold = Modules::load_cached(&art_dir, &mut names, &env);
        assert!(!cold.is_lossy(0));
        assert!(cold.is_lossy(1));
        assert!(cold.is_lossy(2));
        let mut names2 = Names::new();
        let warm = Modules::load_cached(&art_dir, &mut names2, &env);
        assert!(!warm.is_lossy(0));
        assert!(warm.is_lossy(1));
        assert!(warm.is_lossy(2));

        // 2. Sparse binary reference export omits `export-format` but has non-empty `nodes.bin`: all base modules lossy.
        write_common(&sparse_dir);
        std::fs::write(sparse_dir.join("nodes.bin"), [1u8; 8]).unwrap();
        let mut names3 = Names::new();
        let sparse_cold = Modules::load_cached(&sparse_dir, &mut names3, &env);
        assert!(sparse_cold.is_lossy(0));
        assert!(sparse_cold.is_lossy(1));
        assert!(sparse_cold.is_lossy(2));
        let mut names4 = Names::new();
        let sparse_warm = Modules::load_cached(&sparse_dir, &mut names4, &env);
        assert!(sparse_warm.is_lossy(0));
        assert!(sparse_warm.is_lossy(1));
        assert!(sparse_warm.is_lossy(2));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn module_visibility_flat_format_round_trips_and_rejects_corrupt() {
        let dir = std::env::temp_dir().join(format!("leap-modules-flat-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let make_base_names = || {
            let mut n = Names::new();
            let _ = n.of("A.def0");
            let _ = n.of("A.ax1");
            let _ = n.of("B.priv2");
            let _ = n.of("B.pub3");
            n
        };
        let mut st = crate::env::Store::empty();
        let c0 = st.names.of("A.def0");
        let c1 = st.names.of("A.ax1");
        let c2 = st.names.of("B.priv2");
        let c3 = st.names.of("B.pub3");
        let prop = st.prop();
        let mut env = Env::new(Vec::new());
        for c in [c0, c1, c2, c3] {
            env.push(Const { name: c, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
        }
        std::fs::write(dir.join("modules.txt"), "ModA\nModB\nModC\n").unwrap();
        std::fs::write(dir.join("imports.txt"), "\n0p\n0pa 1m\n").unwrap();
        std::fs::write(
            dir.join("visibility.jsonl"),
            concat!(
                "{\"module\":true,\"axioms\":[[\"str\",0,\"A\",\"ax1\"]]}\n",
                "{\"module\":true,\"absent\":[[\"str\",0,\"B\",\"priv2\"]]}\n",
                "{\"module\":false}\n",
            ),
        ).unwrap();
        let recs = [
            crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 2] },
            crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 4] },
            crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 4] },
        ];
        std::fs::write(dir.join("modules.bin"), bytemuck::cast_slice(&recs)).unwrap();
        let dups: [[u32; 2]; 1] = [[2, 0]];
        std::fs::write(dir.join("dups.bin"), bytemuck::cast_slice(&dups)).unwrap();

        let mut names_cold = make_base_names();
        let cold = Modules::load_cached(&dir, &mut names_cold, &env);
        let raw_bytes = std::fs::read(dir.join("module-visibility.bin")).unwrap();
        assert!(raw_bytes.starts_with(MODULE_VIS_FLAT_MAGIC));

        let mut names_warm = make_base_names();
        let warm = Modules::load_cached(&dir, &mut names_warm, &env);
        assert_eq!(names_warm.len(), names_cold.len());
        assert_eq!(warm.names.iter().copied().collect::<Vec<_>>(), cold.names.iter().copied().collect::<Vec<_>>());
        assert_eq!(*warm.is_module, *cold.is_module);
        assert_eq!(warm.of_const.iter().copied().collect::<Vec<_>>(), cold.of_const.iter().copied().collect::<Vec<_>>());
        assert_eq!(warm.form.iter().copied().collect::<Vec<_>>(), cold.form.iter().copied().collect::<Vec<_>>());
        assert_eq!(*warm.adopted, *cold.adopted);
        assert_eq!(*warm.adopted_bits, *cold.adopted_bits);
        assert_eq!(warm.by_module.constants(0).collect::<Vec<_>>(), vec![0, 1]);
        assert_eq!(warm.by_module.constants(1).collect::<Vec<_>>(), vec![2, 3]);
        assert_eq!(warm.by_module.constants(2).collect::<Vec<_>>(), Vec::<usize>::new());
        assert_eq!(warm.imports[2].len(), 2);
        assert!(warm.imports[2][0].public && warm.imports[2][0].all && !warm.imports[2][0].meta);
        assert!(!warm.imports[2][1].public && !warm.imports[2][1].all && warm.imports[2][1].meta);
        assert!(warm.axioms.keys().collect::<Vec<_>>() == cold.axioms.keys().collect::<Vec<_>>());

        // Bad magic, truncation, and trailing bytes are rejected cleanly.
        assert!(decode_flat_modules(b"BADMAGIC").is_none());
        assert!(decode_flat_modules(&raw_bytes[..raw_bytes.len() - 1]).is_none());
        let mut trailing = raw_bytes.clone();
        trailing.push(0);
        assert!(decode_flat_modules(&trailing).is_none());

        let _ = std::fs::remove_dir_all(&dir);
    }
}

fn has(s: &[u64], m: u32) -> bool {
    s.get(m as usize / 64).is_some_and(|w| w >> (m % 64) & 1 != 0)
}

fn set(s: &mut [u64], m: u32) {
    s[m as usize / 64] |= 1 << (m % 64);
}

impl ModuleSet {
    pub(crate) fn remove(&mut self, m: u32) {
        for (bits, index, mask) in [
            (&mut self.access, m as usize / 32, 3 << (2 * (m % 32))),
            (&mut self.exported, m as usize / 64, 1 << (m % 64)),
        ] {
            if let Some(word) = bits.get_mut(index) {
                *word &= !mask;
                while bits.last() == Some(&0) { bits.pop(); }
            }
        }
    }
    #[inline]
    fn access(&self, m: u32) -> u64 {
        self.access.get(m as usize / 32).map_or(0, |w| (w >> (2 * (m % 32))) & 3)
    }
    /// Whether the declaration sees module `m`'s data.
    #[inline]
    pub fn contains(&self, m: u32) -> bool {
        self.access(m) != 0
    }
    /// Whether the declaration sees module `m`'s private part.
    #[inline]
    pub fn private(&self, m: u32) -> bool {
        self.access(m) & 2 != 0
    }
    /// Whether a public import path reaches `m`, including this closure's root.
    #[inline]
    pub fn exports(&self, m: u32) -> bool {
        has(&self.exported, m)
    }
}

/// Access to declarations along an import path. The root's private import level applies transitively.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ImportAccess { Exported, All, Legacy }

impl ImportAccess {
    fn through(self, edge: &Import) -> Option<Self> {
        match self {
            Self::Legacy => Some(Self::Legacy),
            Self::All if edge.all => Some(Self::All),
            Self::All => Some(Self::Exported),
            Self::Exported => edge.public.then_some(Self::Exported),
        }
    }
}

/// An import: the imported module, whether it is public (re-exported), whether it is `import all` and whether it is
/// `meta`.
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
struct Import {
    module: u32,
    public: bool,
    all: bool,
    meta: bool,
}

/// A module's header as Lean's import makes it: whether it is a `module` file, its direct imports (module, public,
/// import all, meta) and the modules its import closure loads (`EnvironmentHeader.modules`), in Lean's order.
pub struct ModuleHeader {
    pub is_module: bool,
    pub imports: Vec<(Name, bool, bool, bool)>,
    pub modules: Vec<(Name, EffectiveImport)>,
}

/// The phases a module's IR is available for, as Lean's `IRPhases`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IrPhases {
    Runtime,
    Comptime,
    All,
}

/// A module as an import closure loads it, as Lean's `EffectiveImport`: the import that first reached it (its
/// `meta` flag) with the effective flags of every path reaching it.
#[derive(Clone, Copy, Debug)]
pub struct EffectiveImport {
    pub module: u32,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
    pub ir_phases: IrPhases,
    pub has_data: bool,
    pub needs_ir_trans: bool,
}

/// How a constant of a `module` file appears in its module's exported part, which importers that do not see the
/// module's private part see.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Exported {
    AsIs,
    /// As an axiom: a definition whose body it does not expose, or a theorem.
    Axiom,
    /// Not at all: a private declaration.
    Absent,
}

/// An axiom view describes the exact declaration a reader sees. Sibling
/// readers can reuse a numeric index for independently decoded declarations.
#[derive(Default)]
struct AxiomCache {
    entries: crate::expr::ChunkedArena<Const, 8>,
    by_idx: Mutex<FxHashMap<u32, smallvec::SmallVec<[usize; 1]>>>,
}

impl AxiomCache {
    #[inline]
    fn matches(cached: &Const, c: &Const) -> bool {
        cached.name == c.name && cached.ty == c.ty && cached.unsafe_ == c.exported_axiom_unsafe()
            && cached.lparams == c.lparams
    }

    fn find(&self, slots: &[usize], c: &Const) -> Option<&Const> {
        slots.iter().map(|&slot| self.entries.get(slot)).find(|entry| Self::matches(entry, c))
    }

    fn get_matching(&self, i: u32, c: &Const) -> Option<&Const> {
        self.find(self.by_idx.lock().unwrap().get(&i)?, c)
    }

    fn get_or_insert(&self, i: u32, c: &Const) -> &Const {
        let mut index = self.by_idx.lock().unwrap();
        let slots = index.entry(i).or_default();
        if let Some(entry) = self.find(slots, c) { return entry; }
        let slot = self.entries.push_shared(c.exported_axiom());
        slots.push(slot);
        self.entries.get(slot)
    }
}

/// Axiom exports of the dependency snapshot and build modules, materialized on first read.
/// Dependency positions live in `deferred` (`AxiomViews`); build-module axiom exports are identified
/// by `Modules.form` / `Modules.adopted` and materialized lazily into `cache` (or `lane` after `fork()`).
#[derive(Clone, Default)]
struct Axioms {
    base: crate::shared::Shared<FxHashMap<u32, Const>>,
    deferred: Option<crate::shared::Shared<AxiomViews>>,
    cache: Arc<AxiomCache>,
    /// Per-lane side cache for deferred axiom views so forked lanes do not write into inherited pages.
    lane: Option<Arc<AxiomCache>>,
}

/// Dependency constant positions are dense; the index holds only positions exported as axioms.
#[derive(Default)]
struct AxiomViews {
    positions: Box<[u32]>,
    values: Box<[OnceLock<Box<Const>>]>,
}

impl AxiomViews {
    fn from_indices(indices: impl IntoIterator<Item = u32>) -> Self {
        let indices: Vec<_> = indices.into_iter().collect();
        let len = indices.iter().max().map_or(0, |&i| i as usize + 1);
        let mut positions = vec![u32::MAX; len];
        let mut values = Vec::with_capacity(indices.len());
        for i in indices {
            if positions[i as usize] != u32::MAX { continue; }
            positions[i as usize] = values.len() as u32;
            values.push(OnceLock::new());
        }
        Self { positions: positions.into_boxed_slice(), values: values.into_boxed_slice() }
    }
    #[inline]
    fn get(&self, i: &u32) -> Option<&OnceLock<Box<Const>>> {
        let &position = self.positions.get(*i as usize)?;
        (position != u32::MAX).then(|| &self.values[position as usize])
    }
    fn contains_key(&self, i: &u32) -> bool {
        self.positions.get(*i as usize).is_some_and(|&position| position != u32::MAX)
    }
    fn keys(&self) -> impl Iterator<Item = u32> {
        self.positions.iter().enumerate().filter_map(|(i, &position)| (position != u32::MAX).then_some(i as u32))
    }
}

impl From<FxHashMap<u32, Const>> for Axioms {
    fn from(base: FxHashMap<u32, Const>) -> Self {
        Self { base: base.into(), deferred: None, cache: Default::default(), lane: None }
    }
}

impl Axioms {
    fn from_indices(indices: impl IntoIterator<Item = u32>) -> Self {
        Self { deferred: Some(AxiomViews::from_indices(indices).into()), ..Self::default() }
    }
    fn layer_for_lane(&mut self) {
        self.lane = Some(Default::default());
    }
    /// Return the cached axiom view of constant `i`, or materialize `c.exported_axiom()` lazily without
    /// mutating inherited zygote pages in a forked lane. Callers must already have confirmed `Exported::Axiom`.
    #[inline]
    fn get(&self, i: &u32, c: &Const) -> Option<&Const> {
        if let Some(v) = self.base.get(i) {
            return Some(v);
        }
        if let Some(cell) = self.deferred.as_ref().and_then(|views| views.get(i)) {
            return Some(match cell.get() {
                Some(view) if AxiomCache::matches(view, c) => view.as_ref(),
                Some(_) => self.materialize_cached(*i, c),
                None => self.materialize_cell(*i, cell, c),
            });
        }
        Some(self.materialize_cached(*i, c))
    }
    #[cold]
    #[inline(never)]
    fn materialize_cell<'a>(&'a self, i: u32, cell: &'a OnceLock<Box<Const>>, c: &Const) -> &'a Const {
        if self.lane.is_some() {
            return self.materialize_cached(i, c);
        }
        let view = cell.get_or_init(|| Box::new(c.exported_axiom()));
        if AxiomCache::matches(view, c) { view } else { self.materialize_cached(i, c) }
    }
    #[cold]
    #[inline(never)]
    fn materialize_cached(&self, i: u32, c: &Const) -> &Const {
        if let Some(lane) = &self.lane {
            if let Some(v) = self.cache.get_matching(i, c) {
                return v;
            }
            lane.get_or_insert(i, c)
        } else {
            self.cache.get_or_insert(i, c)
        }
    }
    fn keys(&self) -> impl Iterator<Item = u32> {
        self.base.keys().copied().chain(self.deferred.iter().flat_map(|views| views.keys()))
    }
}

fn build_adopted_bits(adopted: &FxHashMap<u32, Vec<(u32, Exported)>>) -> crate::shared::Shared<Vec<u64>> {
    let Some(&max_id) = adopted.keys().max() else {
        return Vec::new().into();
    };
    let mut bits = vec![0u64; (max_id as usize >> 6) + 1];
    for &id in adopted.keys() {
        bits[id as usize >> 6] |= 1u64 << (id & 63);
    }
    bits.into()
}

fn set_adopted_bit(bits: &mut Vec<u64>, i: usize) {
    let w = i >> 6;
    if w >= bits.len() {
        bits.resize(w + 1, 0);
    }
    bits[w] |= 1u64 << (i & 63);
}

fn clear_adopted_bit(bits: &mut Vec<u64>, i: usize) {
    let w = i >> 6;
    if let Some(slot) = bits.get_mut(w) {
        *slot &= !(1u64 << (i & 63));
    }
}

/// Per-module constant index: contiguous `[start, end)` ranges for immutable dependency modules plus an
/// `im::HashMap` overlay for newly built or mutated modules, avoiding per-module heap vectors at startup.
#[derive(Clone, Default)]
struct ModuleConstIndex {
    dep_ranges: crate::shared::Shared<Vec<Option<(u32, u32)>>>,
    extra: crate::shared::LayeredMap<u32, crate::shared::AppendVec<u32>>,
}

enum ModuleConstIter<'a> {
    Empty,
    Range(std::ops::Range<usize>),
    Append { vec: &'a crate::shared::AppendVec<u32>, pos: usize },
}

impl Iterator for ModuleConstIter<'_> {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        match self {
            Self::Empty => None,
            Self::Range(r) => r.next(),
            Self::Append { vec, pos } => {
                let v = vec.get(*pos).copied()?;
                *pos += 1;
                Some(v as usize)
            }
        }
    }
}

impl ModuleConstIndex {
    fn from_owners(owners: impl Iterator<Item = u32>, num_modules: usize) -> Self {
        let mut ranges: Vec<Option<(u32, u32)>> = vec![Some((0, 0)); num_modules];
        let mut extra = FxHashMap::<u32, Vec<u32>>::default();
        for (i, m) in owners.enumerate() {
            if m == crate::info::ALWAYS {
                continue;
            }
            let mi = m as usize;
            let iu = i as u32;
            if mi < ranges.len() {
                match ranges[mi] {
                    Some((0, 0)) => ranges[mi] = Some((iu, iu + 1)),
                    Some((s, e)) if e == iu => ranges[mi] = Some((s, iu + 1)),
                    Some((s, e)) => {
                        let v = extra.entry(m).or_default();
                        v.extend(s..e);
                        v.push(iu);
                        ranges[mi] = None;
                    }
                    None => extra.entry(m).or_default().push(iu),
                }
            } else {
                extra.entry(m).or_default().push(iu);
            }
        }
        Self {
            dep_ranges: ranges.into(),
            extra: extra.into_iter().map(|(m, v)| (m, v.into())).collect::<FxHashMap<_, _>>().into(),
        }
    }

    fn constants(&self, m: u32) -> ModuleConstIter<'_> {
        if let Some(indices) = self.extra.get(&m) {
            ModuleConstIter::Append { vec: indices, pos: 0 }
        } else if let Some(Some((s, e))) = self.dep_ranges.get(m as usize) {
            if s < e {
                ModuleConstIter::Range((*s as usize)..(*e as usize))
            } else {
                ModuleConstIter::Empty
            }
        } else {
            ModuleConstIter::Empty
        }
    }

    fn materialize(&mut self, m: u32) {
        if let Some(slot) = self.dep_ranges.get(m as usize).copied().flatten() {
            self.dep_ranges[m as usize] = None;
            if slot.0 < slot.1 {
                let mut v = crate::shared::AppendVec::default();
                for j in slot.0..slot.1 {
                    v.push(j);
                }
                self.extra.insert(m, v);
            }
        }
    }

    fn push(&mut self, m: u32, i: u32) {
        if (m as usize) < self.dep_ranges.len() {
            self.materialize(m);
        }
        self.extra.entry_or_default_mut(m).push(i);
    }

    fn remove(&mut self, m: &u32) {
        if (*m as usize) < self.dep_ranges.len() && self.dep_ranges[*m as usize].is_some() {
            self.dep_ranges[*m as usize] = None;
        }
        self.extra.remove(m);
    }

    fn remove_const(&mut self, m: u32, old: usize) {
        if (m as usize) < self.dep_ranges.len() {
            self.materialize(m);
        }
        if let Some(existing) = self.extra.get(&m) {
            let mut kept = crate::shared::AppendVec::default();
            for &j in existing.iter().filter(|&&j| j as usize != old) {
                kept.push(j);
            }
            self.extra.insert(m, kept);
        }
    }

    #[cfg(test)]
    fn contains_key(&self, m: &u32) -> bool {
        self.extra.contains_key(m)
            || self.dep_ranges.get(*m as usize).copied().flatten().is_some_and(|(s, e)| s < e)
    }
}

type ImportClosures = im::HashMap<(u32, ImportAccess, bool), ModuleSet, rustc_hash::FxBuildHasher>;

#[derive(Clone)]
pub struct Modules {
    /// The module the current declarations are of (`Meta::enter_module`).
    pub current: Option<u32>,
    closures: Arc<Mutex<ImportClosures>>,
    /// The last module's `header_modules`: the ones before it are not kept, as each holds its import closure.
    headers: Arc<Mutex<Option<(u32, Arc<[u32]>)>>>,
    /// The `module` files that import at the server level: `Elab.inServer` is set in their header-time options
    /// (`processHeaderCore`), or a program imports them at that level (`importModules (level := .server)`).
    server: crate::shared::Shared<rustc_hash::FxHashSet<u32>>,
    names: crate::shared::AppendVec<Name>,
    by_name: crate::shared::LayeredCopyMap<Name, u32>,
    imports: crate::shared::AppendVec<crate::shared::Shared<Vec<Import>>>,
    /// Whether each module is a `module` file (others export everything).
    is_module: crate::shared::Shared<Vec<bool>>,
    /// The module of each constant, in the environment's order.
    of_const: crate::shared::AppendVec<u32>,
    /// Constants by owning module, in environment order, shared across realization branches.
    by_module: ModuleConstIndex,
    form: crate::shared::AppendVec<Exported>,
    /// The axiom form of the constants exported as axioms.
    axioms: Axioms,
    /// Constants other modules took up as their own (`adopt`), by position: each taking module and how it exports
    /// the constant.
    adopted: crate::shared::Shared<FxHashMap<u32, Vec<(u32, Exported)>>>,
    adopted_bits: crate::shared::Shared<Vec<u64>>,
    /// Modules `< base_lossy_until` came from a lossy binary reference snapshot (`LeapExport/Basic.lean`'s
    /// `removeMData` clears `let`'s `nonDep` and strips metadata).
    base_lossy_until: u32,
    /// Stand-in modules loaded from lossy binary references (`driver::stand_in`).
    lossy_stand_ins: crate::shared::Shared<rustc_hash::FxHashSet<u32>>,
    /// Exact lossless type of an adopted constant when a lossless module adopts a slot owned by a lossy
    /// binary-reference module (`of_const[i]` is lossy, adopter `m` is lossless). Empty in lossless builds.
    adopted_exact_ty: crate::shared::Shared<FxHashMap<(u32, u32), crate::expr::Expr>>,
    /// Monotonic generation bumped on every constant/form/adoption mutation, for O(1) `seen_form` cache validation.
    state_gen: u64,
    /// Monotonic generation bumped on every import-graph / `by_name` mutation (`add_module`, `stand_in`,
    /// `rollback_stand_in`), for O(1) visibility-matrix cache validation.
    graph_gen: u64,
}

const MODULE_VIS_FLAT_MAGIC: &[u8; 8] = b"LMVB0001";

#[inline]
fn encode_exported(f: Exported) -> u8 {
    match f {
        Exported::AsIs => 0,
        Exported::Axiom => 1,
        Exported::Absent => 2,
    }
}

#[inline]
fn decode_exported(b: u8) -> Option<Exported> {
    match b {
        0 => Some(Exported::AsIs),
        1 => Some(Exported::Axiom),
        2 => Some(Exported::Absent),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_flat_modules(
    added_names: &NameDelta,
    names: &crate::shared::AppendVec<Name>,
    imports: &crate::shared::AppendVec<crate::shared::Shared<Vec<Import>>>,
    is_module: &[bool],
    of_const: &crate::shared::AppendVec<u32>,
    form: &crate::shared::AppendVec<Exported>,
    axioms: &[u32],
    by_module: &ModuleConstIndex,
    adopted: &FxHashMap<u32, Vec<(u32, Exported)>>,
    adopted_bits: &[u64],
) -> Vec<u8> {
    let added_bytes = bincode::serialize(added_names).expect("serialize module NameDelta");
    let total_imports: usize = imports.iter().map(|v| v.len()).sum();
    let est = 64
        + added_bytes.len()
        + names.len() * 13
        + total_imports * 5
        + of_const.len() * 5
        + axioms.len() * 4
        + adopted_bits.len() * 8;
    let mut out = Vec::with_capacity(est);
    out.extend_from_slice(MODULE_VIS_FLAT_MAGIC);
    out.extend_from_slice(&(added_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&added_bytes);
    out.extend_from_slice(&(names.len() as u32).to_le_bytes());
    for &n in names.iter() {
        out.extend_from_slice(&n.0.to_le_bytes());
    }
    for &b in is_module {
        out.push(u8::from(b));
    }
    for imp_list in imports.iter() {
        out.extend_from_slice(&(imp_list.len() as u32).to_le_bytes());
        for imp in imp_list.iter() {
            out.extend_from_slice(&imp.module.to_le_bytes());
            let flags = u8::from(imp.public) | (u8::from(imp.all) << 1) | (u8::from(imp.meta) << 2);
            out.push(flags);
        }
    }
    out.extend_from_slice(&(of_const.len() as u32).to_le_bytes());
    for &owner in of_const.iter() {
        out.extend_from_slice(&owner.to_le_bytes());
    }
    for &f in form.iter() {
        out.push(encode_exported(f));
    }
    out.extend_from_slice(&(axioms.len() as u32).to_le_bytes());
    for &ax in axioms {
        out.extend_from_slice(&ax.to_le_bytes());
    }
    out.extend_from_slice(&(by_module.dep_ranges.len() as u32).to_le_bytes());
    for &slot in by_module.dep_ranges.iter() {
        let (s, e) = slot.unwrap_or((u32::MAX, u32::MAX));
        out.extend_from_slice(&s.to_le_bytes());
        out.extend_from_slice(&e.to_le_bytes());
    }
    out.extend_from_slice(&(by_module.extra.len() as u32).to_le_bytes());
    for (&m, vals) in by_module.extra.iter() {
        out.extend_from_slice(&m.to_le_bytes());
        out.extend_from_slice(&(vals.len() as u32).to_le_bytes());
        for &v in vals.iter() {
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    out.extend_from_slice(&(adopted.len() as u32).to_le_bytes());
    for (&k, list) in adopted {
        out.extend_from_slice(&k.to_le_bytes());
        out.extend_from_slice(&(list.len() as u32).to_le_bytes());
        for &(m, f) in list {
            out.extend_from_slice(&m.to_le_bytes());
            out.push(encode_exported(f));
        }
    }
    out.extend_from_slice(&(adopted_bits.len() as u32).to_le_bytes());
    for &w in adopted_bits {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

struct FlatModules {
    added_names: NameDelta,
    names: Vec<Name>,
    imports: Vec<crate::shared::Shared<Vec<Import>>>,
    is_module: Vec<bool>,
    of_const: Vec<u32>,
    form: Vec<Exported>,
    axioms: Vec<u32>,
    by_module: ModuleConstIndex,
    adopted: FxHashMap<u32, Vec<(u32, Exported)>>,
    adopted_bits: Vec<u64>,
}

/// The file of a dependency snapshot's directory that caches its modules' visibility ([`Modules::load_cached`]),
/// which the first process loading the snapshot writes after its seal.
pub(crate) const VISIBILITY_CACHE: &str = "module-visibility.bin";

fn decode_flat_modules(bytes: &[u8]) -> Option<FlatModules> {
    let mut cur = bytes.strip_prefix(MODULE_VIS_FLAT_MAGIC)?;
    fn take<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
        let (head, tail) = cur.split_at_checked(n)?;
        *cur = tail;
        Some(head)
    }
    fn read_u32(cur: &mut &[u8]) -> Option<u32> {
        Some(u32::from_le_bytes(take(cur, 4)?.try_into().ok()?))
    }
    let added_len = read_u32(&mut cur)? as usize;
    let added_names: NameDelta = bincode::deserialize(take(&mut cur, added_len)?).ok()?;
    let n_mods = read_u32(&mut cur)? as usize;
    let names_raw = take(&mut cur, n_mods.checked_mul(4)?)?;
    let names: Vec<Name> = names_raw
        .chunks_exact(4)
        .map(|c| Name(u32::from_le_bytes(c.try_into().unwrap())))
        .collect();
    let is_module_raw = take(&mut cur, n_mods)?;
    let is_module: Vec<bool> = is_module_raw.iter().map(|&b| b != 0).collect();
    let mut imports = Vec::with_capacity(n_mods);
    for _ in 0..n_mods {
        let len = read_u32(&mut cur)? as usize;
        let raw = take(&mut cur, len.checked_mul(5)?)?;
        let mut list = Vec::with_capacity(len);
        for chunk in raw.chunks_exact(5) {
            let module = u32::from_le_bytes(chunk[..4].try_into().unwrap());
            let flags = chunk[4];
            list.push(Import {
                module,
                public: flags & 1 != 0,
                all: flags & 2 != 0,
                meta: flags & 4 != 0,
            });
        }
        imports.push(list.into());
    }
    let n_consts = read_u32(&mut cur)? as usize;
    let of_const_raw = take(&mut cur, n_consts.checked_mul(4)?)?;
    let of_const: Vec<u32> = of_const_raw
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let form_raw = take(&mut cur, n_consts)?;
    let mut form = Vec::with_capacity(n_consts);
    for &b in form_raw {
        form.push(decode_exported(b)?);
    }
    let n_axioms = read_u32(&mut cur)? as usize;
    let axioms_raw = take(&mut cur, n_axioms.checked_mul(4)?)?;
    let axioms: Vec<u32> = axioms_raw
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let n_ranges = read_u32(&mut cur)? as usize;
    if n_ranges != n_mods {
        return None;
    }
    let ranges_raw = take(&mut cur, n_ranges.checked_mul(8)?)?;
    let dep_ranges: Vec<Option<(u32, u32)>> = ranges_raw
        .chunks_exact(8)
        .map(|c| {
            let s = u32::from_le_bytes(c[..4].try_into().unwrap());
            let e = u32::from_le_bytes(c[4..8].try_into().unwrap());
            if s == u32::MAX && e == u32::MAX { None } else { Some((s, e)) }
        })
        .collect();
    let n_extra = read_u32(&mut cur)? as usize;
    let mut extra = FxHashMap::with_capacity_and_hasher(n_extra, Default::default());
    for _ in 0..n_extra {
        let m = read_u32(&mut cur)?;
        let len = read_u32(&mut cur)? as usize;
        let vals_raw = take(&mut cur, len.checked_mul(4)?)?;
        let vals: Vec<u32> = vals_raw
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect();
        extra.insert(m, vals.into());
    }
    let by_module = ModuleConstIndex { dep_ranges: dep_ranges.into(), extra: extra.into() };
    let n_adopted = read_u32(&mut cur)? as usize;
    if n_adopted > cur.len() / 8 {
        return None;
    }
    let mut adopted = FxHashMap::with_capacity_and_hasher(n_adopted, Default::default());
    for _ in 0..n_adopted {
        let k = read_u32(&mut cur)?;
        let len = read_u32(&mut cur)? as usize;
        let raw = take(&mut cur, len.checked_mul(5)?)?;
        let mut list = Vec::with_capacity(len);
        for chunk in raw.chunks_exact(5) {
            let m = u32::from_le_bytes(chunk[..4].try_into().unwrap());
            let f = decode_exported(chunk[4])?;
            list.push((m, f));
        }
        adopted.insert(k, list);
    }
    let n_words = read_u32(&mut cur)? as usize;
    let words_raw = take(&mut cur, n_words.checked_mul(8)?)?;
    let adopted_bits: Vec<u64> = words_raw
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    if !cur.is_empty() {
        return None;
    }
    Some(FlatModules { added_names, names, imports, is_module, of_const, form, axioms, by_module, adopted, adopted_bits })
}

impl Modules {
    /// Dependency visibility cached inside the build's binary- and input-keyed snapshot lease.
    pub(crate) fn load_cached(dir: &Path, names: &mut Names, env: &Env) -> Modules {
        Self::cached(&dir.join(VISIBILITY_CACHE), dir, names, env)
    }

    /// Whether `bytes` are a visibility cache ([`VISIBILITY_CACHE`]) this binary reads, of a snapshot of the modules
    /// whose direct imports are `imports`: each module's, in order, as the index of an earlier module with its flags
    /// (public, all, meta).
    pub(crate) fn visibility_cache_is_of(bytes: &[u8], imports: &[Vec<(u32, bool, bool, bool)>]) -> bool {
        decode_flat_modules(bytes).is_some_and(|flat| {
            flat.imports.len() == imports.len() && flat.imports.iter().zip(imports).all(|(theirs, ours)| {
                theirs.len() == ours.len()
                    && theirs.iter().zip(ours).all(|(i, &(module, public, all, meta))| (i.module, i.public, i.all, i.meta) == (module, public, all, meta))
            })
        })
    }
    /// The modules of the snapshot in `dir` (`modules.txt`, `imports.txt` and `visibility.jsonl` from the export,
    /// `modules.bin` from build-env), whose environment is `env`: read once per snapshot and binary on a machine and
    /// kept in its cache (`startup/`, by the identities of the snapshot's files and the binary).
    pub fn load(dir: &Path, names: &mut Names, env: &Env) -> Modules {
        let mut files: Vec<_> = std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
            .filter_map(|e| e.ok()).filter(|e| e.file_type().is_ok_and(|t| t.is_file())).collect();
        files.sort_by_key(|e| e.file_name());
        let mut h = blake3::Hasher::new();
        h.update(env!("LEAP_BUILD_ID").as_bytes());
        for f in files {
            let m = f.metadata().unwrap_or_else(|e| panic!("{}: {e}", f.path().display()));
            h.update(f.file_name().as_encoded_bytes());
            h.update(&lean_rt::region::file_identity(&m));
        }
        let cache = crate::elab::lean_meta::startup_cache(&h.finalize());
        Self::cached(&cache.join("module-visibility.bin"), dir, names, env)
    }
    fn cached(path: &Path, dir: &Path, names: &mut Names, env: &Env) -> Modules {
        match std::fs::read(path) {
            Ok(bytes) => {
                let flat = decode_flat_modules(&bytes).expect("dependency module visibility");
                flat.added_names.restore(names);
                let mut by_name = FxHashMap::with_capacity_and_hasher(flat.names.len(), Default::default());
                for (i, &n) in flat.names.iter().enumerate() {
                    by_name.insert(n, i as u32);
                }
                let by_name = by_name.into();
                let axioms = Axioms::from_indices(flat.axioms);
                let base_lossy_until = if Self::is_lossy_snapshot(dir) { flat.names.len() as u32 } else { 0 };
                let lossy_stand_ins = Self::read_lossy_modules(dir, &by_name, names).into();
                Modules {
                    current: None, closures: Default::default(), headers: Default::default(), server: Default::default(),
                    names: flat.names.into(), by_name, imports: flat.imports.into(),
                    is_module: flat.is_module.into(), of_const: flat.of_const.into(), by_module: flat.by_module,
                    form: flat.form.into(), axioms, adopted: flat.adopted.into(), adopted_bits: flat.adopted_bits.into(),
                    base_lossy_until, lossy_stand_ins, adopted_exact_ty: Default::default(),
                    state_gen: next_module_id(), graph_gen: next_module_id(),
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let first = names.len();
                let modules = Self::read(dir, names, env);
                let added_names = NameDelta::capture(names, first);
                let axioms: Vec<u32> = modules.axioms.keys().collect();
                let flat_bytes = encode_flat_modules(
                    &added_names,
                    &modules.names,
                    &modules.imports,
                    &modules.is_module,
                    &modules.of_const,
                    &modules.form,
                    &axioms,
                    &modules.by_module,
                    &modules.adopted,
                    &modules.adopted_bits,
                );
                // A pruning process may have removed the directory meanwhile: the next process then reads the modules again.
                match crate::env::replace(path, &flat_bytes) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    r => r.unwrap_or_else(|e| panic!("{}: {e}", path.display())),
                }
                modules
            }
            Err(e) => panic!("{}: {e}", path.display()),
        }
    }
    /// Dependency axiom views are made only as the modules read them.
    fn read(dir: &Path, names: &mut Names, env: &Env) -> Modules {
        let read = |f: &str| std::fs::read_to_string(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let module_names: Vec<Name> = read("modules.txt").lines().map(|m| crate::meta::discr::parse_name(names, m)).collect();
        let by_name: crate::shared::LayeredCopyMap<Name, u32> = module_names.iter().enumerate().map(|(i, &m)| (m, i as u32)).collect::<FxHashMap<_, _>>().into();
        let imports: Vec<crate::shared::Shared<Vec<Import>>> = read("imports.txt")
            .lines()
            .map(|l| {
                l.split_whitespace()
                    .map(|t| {
                        let k = t.trim_end_matches(['p', 'a', 'm']);
                        let flags = &t[k.len()..];
                        Import {
                            module: k.parse().expect("imports.txt"),
                            public: flags.contains('p'),
                            all: flags.contains('a'),
                            meta: flags.contains('m'),
                        }
                    })
                    .collect::<Vec<_>>().into()
            })
            .collect();
        let recs = crate::env::read_modules(dir);
        assert_eq!(recs.len(), imports.len(), "modules.bin and imports.txt of different exports");
        let mut of_const = Vec::new();
        for (m, r) in recs.iter().enumerate() {
            of_const.resize(r.bounds[7] as usize, m as u32);
        }
        let mut is_module = Vec::new();
        let mut form = vec![Exported::AsIs; of_const.len()];
        let mut deferred_axioms = rustc_hash::FxHashSet::default();
        // The constants several modules have: each later module's, exported as its visibility says.
        let mut adopted: FxHashMap<u32, Vec<(u32, Exported)>> = FxHashMap::default();
        for [m, i] in crate::env::read_dups(dir) {
            adopted.entry(i).or_default().push((m, Exported::AsIs));
        }
        for (k, line) in read("visibility.jsonl").lines().enumerate() {
            let v: Value = serde_json::from_str(line).expect("visibility.jsonl");
            is_module.push(v["module"].as_bool().expect("visibility.jsonl"));
            for (key, f) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
                for n in v[key].as_array().into_iter().flatten() {
                    let n = crate::info::name(names, n);
                    let Some(i) = env.index_of(n) else { continue };
                    let i = env.copies(n).and_then(|copies| copies.iter().copied()
                        .find(|&j| of_const.get(j as usize) == Some(&(k as u32))))
                        .map_or(i, |j| j as usize);
                    if of_const.get(i) == Some(&(k as u32)) {
                        form[i] = f;
                    } else if let Some(a) = adopted.get_mut(&(i as u32)).and_then(|a| a.iter_mut().find(|(m, _)| *m == k as u32)) {
                        a.1 = f;
                    } else {
                        continue;
                    }
                    if f == Exported::Axiom {
                        deferred_axioms.insert(i as u32);
                    }
                }
            }
        }
        assert_eq!(is_module.len(), imports.len(), "visibility.jsonl and imports.txt of different exports");
        let by_module = ModuleConstIndex::from_owners(of_const.iter().copied(), module_names.len());
        let base_lossy_until = if Self::is_lossy_snapshot(dir) { module_names.len() as u32 } else { 0 };
        let lossy_stand_ins = Self::read_lossy_modules(dir, &by_name, names).into();
        Modules { current: None, closures: Default::default(), headers: Default::default(), server: Default::default(), names: module_names.into(), by_name: by_name.into(), imports: imports.into(), is_module: is_module.into(), of_const: of_const.into(), by_module, form: form.into(), axioms: Axioms::from_indices(deferred_axioms), adopted_bits: build_adopted_bits(&adopted), adopted: adopted.into(), base_lossy_until, lossy_stand_ins, adopted_exact_ty: Default::default(), state_gen: next_module_id(), graph_gen: next_module_id() }
    }
    fn is_lossy_snapshot(dir: &Path) -> bool {
        match crate::env::export_format(dir) {
            Ok(Some(fmt)) => !fmt.starts_with(b"leap-artifact-"),
            // Sparse binary reference exports omit `export-format` while storing serialized expressions in `nodes.bin`.
            Ok(None) => dir.join("nodes.bin").metadata().is_ok_and(|m| m.len() > 0),
            Err(_) => false,
        }
    }
    fn read_lossy_modules(dir: &Path, by_name: &crate::shared::LayeredCopyMap<Name, u32>, names: &mut Names) -> rustc_hash::FxHashSet<u32> {
        let Ok(text) = std::fs::read_to_string(dir.join(crate::build::deps::LOSSY_MODULES)) else {
            return Default::default();
        };
        let mut out = rustc_hash::FxHashSet::default();
        for line in text.lines() {
            if line.is_empty() {
                continue;
            }
            let n = crate::meta::discr::parse_name(names, line);
            if let Some(&m) = by_name.get(&n) {
                out.insert(m);
            }
        }
        out
    }
    /// Mark module `m` as loaded from a lossy binary reference export (`removeMData`).
    pub fn mark_lossy(&mut self, m: u32) {
        self.lossy_stand_ins.insert(m);
        if !self.adopted_exact_ty.is_empty() {
            self.adopted_exact_ty.retain(|&(_, adopter), _| adopter != m);
        }
    }
    /// Whether module `m`'s expressions came from a lossy binary reference export (`removeMData` clears
    /// `let`'s `nonDep` and strips metadata).
    pub fn is_lossy(&self, m: u32) -> bool {
        m < self.base_lossy_until || self.lossy_stand_ins.contains(&m)
    }
    /// Slot indices with at least one lossless adopter recorded over a lossy owner.
    pub(crate) fn adopted_exact_slots(&self) -> Vec<usize> {
        if self.adopted_exact_ty.is_empty() {
            return Vec::new();
        }
        let mut slots: Vec<usize> = self.adopted_exact_ty.keys().map(|&(i, _)| i as usize).collect();
        slots.sort_unstable();
        slots.dedup();
        slots
    }
    /// Exact lossless type recorded when lossless adopter `m` adopted lossy slot `i`.
    pub(crate) fn adopted_exact_ty(&self, m: u32, i: usize) -> Option<crate::expr::Expr> {
        if self.adopted_exact_ty.is_empty() || self.is_lossy(m) {
            return None;
        }
        self.adopted_exact_ty.get(&(i as u32, m)).copied()
    }
    /// Exact lossless types recorded for loaded lossless adopters of constant slot `i`.
    pub(crate) fn exact_adopter_tys(&self, loaded: Option<&ModuleSet>, i: usize) -> Vec<crate::expr::Expr> {
        if self.adopted_exact_ty.is_empty() || !self.has_adopted(i) {
            return Vec::new();
        }
        let Some(adopters) = self.adopted.get(&(i as u32)) else {
            return Vec::new();
        };
        adopters
            .iter()
            .filter(|&&(a, _)| !self.is_lossy(a) && loaded.is_none_or(|l| l.contains(a)))
            .filter_map(|&(a, _)| self.adopted_exact_ty.get(&(i as u32, a)).copied())
            .collect()
    }
    pub(crate) fn constants(&self, m: u32) -> impl Iterator<Item = usize> + '_ {
        self.by_module.constants(m)
    }
    /// The constants module `m` holds, as its `.olean` lists them: those it installed, then in index order those it
    /// adopted, an identical constant another module added that its own realization took up.
    pub(crate) fn held_constants(&self, m: u32) -> impl Iterator<Item = usize> + '_ {
        let mut adopted: Vec<usize> = self.adopted.iter()
            .filter(|(_, owners)| owners.iter().any(|&(a, _)| a == m))
            .map(|(&i, _)| i as usize).collect();
        adopted.sort_unstable();
        self.constants(m).chain(adopted)
    }
    /// Add a module after the snapshot's (one a file build makes): its name, its imports as (module, public, import
    /// all, meta), and whether it is a `module` file. Its index is returned.
    #[cfg(test)]
    pub(crate) fn empty() -> Self {
        Self {
            current: None,
            closures: Default::default(),
            headers: Default::default(),
            server: Default::default(),
            by_module: Default::default(),
            names: vec![].into(),
            by_name: FxHashMap::default().into(),
            imports: vec![].into(),
            is_module: vec![].into(),
            of_const: vec![].into(),
            form: vec![].into(),
            axioms: FxHashMap::default().into(),
            adopted: FxHashMap::default().into(),
            adopted_bits: Vec::new().into(),
            base_lossy_until: 0,
            lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(),
            state_gen: next_module_id(), graph_gen: next_module_id(),
        }
    }

    /// Build a minimal module graph (imports and `is_module` flags only) for visibility queries
    /// before the full dependency snapshot is loaded.
    pub fn from_import_graph(imports: &[Vec<(u32, bool, bool, bool)>], is_module: &[bool]) -> Self {
        assert_eq!(imports.len(), is_module.len(), "module import graph and flags length mismatch");
        let mut modules = Self {
            current: None,
            closures: Default::default(),
            headers: Default::default(),
            server: Default::default(),
            by_module: Default::default(),
            names: Vec::with_capacity(imports.len()).into(),
            by_name: FxHashMap::with_capacity_and_hasher(imports.len(), Default::default()).into(),
            imports: Vec::with_capacity(imports.len()).into(),
            is_module: Vec::with_capacity(imports.len()).into(),
            of_const: Vec::new().into(),
            form: Vec::new().into(),
            axioms: FxHashMap::default().into(),
            adopted: FxHashMap::default().into(),
            adopted_bits: Vec::new().into(),
            base_lossy_until: 0,
            lossy_stand_ins: Default::default(), adopted_exact_ty: Default::default(),
            state_gen: next_module_id(), graph_gen: next_module_id(),
        };
        for (k, (imps, &is_mod)) in imports.iter().zip(is_module).enumerate() {
            modules.add_module(Name(k as u32 + 1), imps, is_mod);
        }
        modules
    }

    /// Keep a cache specific to this import graph. A fork shares its
    /// persistent map until it changes the graph.
    fn edit_closures(&mut self) -> &mut ImportClosures {
        if Arc::get_mut(&mut self.closures).is_none() {
            let entries = self.closures.lock().unwrap().clone();
            self.closures = Arc::new(Mutex::new(entries));
        }
        Arc::get_mut(&mut self.closures).unwrap().get_mut().unwrap()
    }

    pub fn add_module(&mut self, name: Name, imports: &[(u32, bool, bool, bool)], is_module: bool) -> u32 {
        self.edit_closures();
        self.headers = Default::default();
        let m = self.imports.len() as u32;
        assert!(self.by_name.insert(name, m).is_none(), "a second module of one name");
        self.names.push(name);
        self.imports.push(imports.iter().map(|&(module, public, all, meta)| Import { module, public, all, meta }).collect::<Vec<_>>().into());
        self.is_module.push(is_module);
        self.graph_gen = next_module_id();
        m
    }
    /// A module standing in for module `m`, of its name, imports and kind, which every import of `m` names from here
    /// on: `m`'s constants and entries stay `m`'s, and no importer sees them. Its index is returned.
    pub fn stand_in(&mut self, m: u32) -> u32 {
        self.edit_closures().retain(|_, closure| !closure.contains(m));
        self.headers = Default::default();
        let n = self.imports.len() as u32;
        let name = self.names[m as usize];
        self.names.push(name);
        self.by_name.insert(name, n);
        let imports = self.imports[m as usize].clone();
        let is_module = self.is_module[m as usize];
        self.imports.push(imports);
        self.is_module.push(is_module);
        for imports in self.imports.iter_mut() {
            if !imports.iter().any(|i| i.module == m) { continue; }
            for i in imports.iter_mut() {
                if i.module == m { i.module = n; }
            }
        }
        self.graph_gen = next_module_id();
        n
    }
    /// Undo a failed [`Modules::stand_in`] created at `stand_in` for `ours`, discarding constants noted
    /// from `start` on and any adoptions made for `stand_in`, and restoring `ours` as owner and import target.
    pub fn rollback_stand_in(&mut self, stand_in: u32, ours: u32, start: usize) {
        assert_eq!(stand_in as usize + 1, self.imports.len(), "stand-in rollback must undo the latest stand-in");
        let name = self.names[stand_in as usize];
        self.by_module.remove(&stand_in);
        let mut emptied = Vec::new();
        for (&idx, owners) in self.adopted.iter_mut() {
            owners.retain(|(owner, _)| *owner != stand_in);
            if owners.is_empty() {
                emptied.push(idx);
            }
        }
        for idx in emptied {
            self.adopted.remove(&idx);
            clear_adopted_bit(&mut self.adopted_bits, idx as usize);
        }
        self.server.remove(&stand_in);
        self.lossy_stand_ins.remove(&stand_in);
        if !self.adopted_exact_ty.is_empty() {
            self.adopted_exact_ty.retain(|&(_, adopter), _| adopter != stand_in);
        }
        for i in start..self.of_const.len() {
            if self.of_const[i] == stand_in {
                self.of_const[i] = crate::info::ALWAYS;
                self.form[i] = Exported::Absent;
            }
        }
        self.names.pop();
        self.imports.pop();
        self.is_module.pop();
        self.by_name.insert(name, ours);
        for imports in self.imports.iter_mut() {
            if !imports.iter().any(|i| i.module == stand_in) { continue; }
            for i in imports.iter_mut() {
                if i.module == stand_in { i.module = ours; }
            }
        }
        self.edit_closures().retain(|_, closure| !closure.contains(stand_in));
        self.headers = Default::default();
        self.current = Some(ours);
        self.state_gen = next_module_id();
        self.graph_gen = next_module_id();
    }
    /// Roll back constants and adoptions added for module `m` from env index `start` onward.
    pub fn rollback_module_consts(&mut self, m: u32, start: usize) {
        self.by_module.remove(&m);
        self.lossy_stand_ins.remove(&m);
        if !self.adopted_exact_ty.is_empty() {
            self.adopted_exact_ty.retain(|&(_, adopter), _| adopter != m);
        }
        let mut emptied = Vec::new();
        for (&idx, owners) in self.adopted.iter_mut() {
            owners.retain(|(owner, _)| *owner != m);
            if owners.is_empty() {
                emptied.push(idx);
            }
        }
        for idx in emptied {
            self.adopted.remove(&idx);
            clear_adopted_bit(&mut self.adopted_bits, idx as usize);
        }
        for i in start..self.of_const.len() {
            if self.of_const[i] == m {
                self.of_const[i] = crate::info::ALWAYS;
                self.form[i] = Exported::Absent;
            }
        }
        self.state_gen = next_module_id();
    }
    /// Whether module `m` stands in for an earlier module of its name (`stand_in`).
    pub fn is_stand_in(&self, m: u32) -> bool {
        let target = self.names[m as usize];
        self.names.iter().take(m as usize).any(|&n| n == target)
    }
    /// Note the environment's `i`-th constant, `c`, just added, as a constant of module `m` that importers not
    /// seeing `m`'s private part see as `export` says.
    #[inline(always)]
    pub(crate) fn seen_stamp(&self) -> u64 {
        (self.state_gen << 24) ^ u64::from(self.current.unwrap_or(u32::MAX))
    }
    pub fn push_const(&mut self, m: u32, i: usize, _c: &Const, export: Exported) {
        assert!(i >= self.of_const.len(), "constants noted out of order");
        self.reserve_constants(i);
        self.of_const.push(m);
        self.by_module.push(m, i as u32);
        self.form.push(export);
        self.state_gen = next_module_id();
    }
    /// Note a lazy artifact-backed constant `i` of module `m` without decoding its `Const` (its axiom view is
    /// materialized on first read).
    pub(crate) fn push_lazy_const(&mut self, m: u32, i: usize, export: Exported) {
        assert!(i >= self.of_const.len(), "constants noted out of order");
        self.reserve_constants(i);
        self.of_const.push(m);
        self.by_module.push(m, i as u32);
        self.form.push(export);
        self.state_gen = next_module_id();
    }
    /// The environment's `i`-th constant, `c`, just added, is the `old`-th constant's module's in its place, exported
    /// as that one is: the `old`-th is none of the module's constants.
    pub fn replace_const(&mut self, old: usize, i: usize, c: &Const) {
        let m = self.of_const[old];
        let export = *self.form.get(old).expect("a noted constant");
        self.push_const(m, i, c, export);
        self.by_module.remove_const(m, old);
    }
    /// Slots allocated on other environment branches have no declaration in this branch.
    pub(crate) fn reserve_constants(&mut self, len: usize) {
        if self.of_const.len() < len {
            while self.of_const.len() < len {
                self.of_const.push(crate::info::ALWAYS);
                self.form.push(Exported::Absent);
            }
            self.state_gen = next_module_id();
        }
    }
    /// The name of module `m`.
    pub fn name(&self, m: u32) -> Name {
        self.names[m as usize]
    }
    /// Set module `m`'s export view of the environment's `i`-th constant, `c`. Realization replay updates that
    /// owner's view; independently realizing modules retain their own views, which import merges.
    pub fn adopt(&mut self, m: u32, i: usize, c: &Const, export: Exported) {
        if self.of_const[i] == m {
            self.form[i] = export;
        } else {
            let owners = self.adopted.entry(i as u32).or_default();
            if let Some((_, form)) = owners.iter_mut().find(|(owner, _)| *owner == m) {
                *form = export;
            } else {
                owners.push((m, export));
            }
            set_adopted_bit(&mut self.adopted_bits, i);
            if self.is_lossy(self.of_const[i]) && !self.is_lossy(m) {
                self.adopted_exact_ty.entry((i as u32, m)).or_insert(c.ty);
            } else if !self.adopted_exact_ty.is_empty() {
                self.adopted_exact_ty.remove(&(i as u32, m));
            }
        }
        self.state_gen = next_module_id();
    }
    /// Update module `m`'s export form for constant `i` without altering any recorded exact adopter signature.
    pub(crate) fn set_export(&mut self, m: u32, i: usize, export: Exported) {
        if self.of_const[i] == m {
            self.form[i] = export;
        } else {
            let owners = self.adopted.entry(i as u32).or_default();
            if let Some((_, form)) = owners.iter_mut().find(|(owner, _)| *owner == m) {
                *form = export;
            } else {
                owners.push((m, export));
            }
            set_adopted_bit(&mut self.adopted_bits, i);
        }
        self.state_gen = next_module_id();
    }
    /// Lazy variant of [`Modules::adopt`] that defers axiom-view creation until first read.
    pub(crate) fn adopt_lazy(&mut self, m: u32, i: usize, export: Exported) {
        if self.of_const[i] == m {
            self.form[i] = export;
        } else {
            let owners = self.adopted.entry(i as u32).or_default();
            if let Some((_, form)) = owners.iter_mut().find(|(owner, _)| *owner == m) {
                *form = export;
            } else {
                owners.push((m, export));
            }
            set_adopted_bit(&mut self.adopted_bits, i);
        }
        self.state_gen = next_module_id();
    }
    /// Remove module `m`'s adopted view of constant `i`, preserving the other owners' views.
    pub(crate) fn remove_adoption(&mut self, m: u32, i: usize) -> bool {
        let key = i as u32;
        let Some(owners) = self.adopted.get(&key) else { return false };
        let Some(position) = owners.iter().position(|(owner, _)| *owner == m) else { return false };
        if owners.len() == 1 {
            self.adopted.remove(&key);
            clear_adopted_bit(&mut self.adopted_bits, i);
        } else {
            self.adopted.get_mut(&key).unwrap().remove(position);
        }
        if !self.adopted_exact_ty.is_empty() {
            self.adopted_exact_ty.remove(&(key, m));
        }
        self.state_gen = next_module_id();
        true
    }

    /// Whether module `m` is a `module` file.
    pub fn is_module(&self, m: u32) -> bool {
        self.is_module[m as usize]
    }
    /// Module `m`'s direct imports, retaining their order and flags.
    /// Module `m`'s direct imports, by index.
    pub fn import_indices(&self, m: u32) -> Vec<u32> {
        self.imports[m as usize].iter().map(|i| i.module).collect()
    }
    pub fn direct_imports(&self, m: u32) -> (bool, Vec<(Name, bool, bool, bool)>) {
        (self.is_module[m as usize], self.imports[m as usize].iter().map(|i| (self.names[i.module as usize], i.public, i.all, i.meta)).collect())
    }
    /// Module `m`'s header (`ModuleHeader`).
    pub fn header(&self, m: u32) -> ModuleHeader {
        let (is_module, imports) = self.direct_imports(m);
        ModuleHeader {
            is_module,
            imports,
            modules: self.effective_imports(m).into_iter().map(|e| (self.names[e.module as usize], e)).collect(),
        }
    }
    /// Whether module `m` imports at the server level ([`Modules::set_server_level`]).
    pub fn server_level(&self, m: u32) -> bool {
        self.server.contains(&m)
    }
    /// Module `m` imports at the server level when `server` holds (see [`Modules::effective_imports`]).
    pub fn set_server_level(&mut self, m: u32, server: bool) {
        if self.server.contains(&m) == server { return; }
        if server { self.server.insert(m); } else { self.server.remove(&m); }
        self.headers = Default::default();
    }
    /// The modules Lean's `importModulesCore` loads for module `m`'s imports, at the level Lean's frontend imports
    /// at (`processHeaderCore`: private for a file that is not a `module`, else server when `Elab.inServer` is set,
    /// else exported), in the order it gives them (`header.modules`).
    pub fn effective_imports(&self, m: u32) -> Vec<EffectiveImport> {
        let private_level = !self.is_module[m as usize];
        let above_exported = private_level || self.server.contains(&m);
        let mut out: Vec<EffectiveImport> = Vec::new();
        // Imports use dense module numbers. Index directly as edges revisit the
        // same imports and upgrade their flags in the original traversal order.
        let mut at = vec![u32::MAX; self.imports.len()];
        self.import_go(m, true, !private_level, true, false, private_level, above_exported, &mut out, &mut at);
        out
    }
    /// `importModulesCore`'s `go` at a level that is the private one (`private_level`) or above the exported one
    /// (`above_exported`).
    #[allow(clippy::too_many_arguments)]
    fn import_go(&self, from: u32, import_all: bool, is_exported: bool, needs_data: bool, needs_ir_trans: bool,
        private_level: bool, above_exported: bool, out: &mut Vec<EffectiveImport>, at: &mut [u32]) {
        for &i in &self.imports[from as usize] {
            let needs_data = needs_data && (i.public || import_all);
            let import_all = private_level || import_all && i.all;
            let is_exported = is_exported && i.public;
            let needs_ir_trans = needs_ir_trans || needs_data && i.meta;
            let needs_ir = needs_ir_trans || import_all || above_exported;
            if !needs_data && !needs_ir {
                continue;
            }
            let ir_phases = if import_all {
                IrPhases::All
            } else if needs_ir_trans {
                IrPhases::Comptime
            } else {
                IrPhases::Runtime
            };
            let k = at[i.module as usize];
            if k != u32::MAX {
                let k = k as usize;
                // Already imported: bump its flags, and its closure's when they change.
                let e = out[k];
                let bumped = EffectiveImport {
                    import_all: import_all || e.import_all,
                    is_exported: is_exported || e.is_exported,
                    has_data: needs_data || e.has_data,
                    needs_ir_trans: needs_ir_trans || e.needs_ir_trans,
                    ir_phases: if ir_phases == e.ir_phases { ir_phases } else { IrPhases::All },
                    ..e
                };
                if (bumped.import_all, bumped.is_exported, bumped.needs_ir_trans, bumped.has_data, bumped.ir_phases)
                    != (e.import_all, e.is_exported, e.needs_ir_trans, e.has_data, e.ir_phases)
                {
                    out[k] = bumped;
                    // Lean's `goRec` closes over this import's own flags, not the bumped ones.
                    self.import_go(i.module, import_all, is_exported, needs_data, needs_ir_trans, private_level, above_exported, out, at);
                }
                continue;
            }
            let e = EffectiveImport { module: i.module, import_all, is_exported, is_meta: i.meta, ir_phases, has_data: needs_data, needs_ir_trans };
            // Its imports come first; Lean numbers a module after them.
            self.import_go(i.module, import_all, is_exported, needs_data, needs_ir_trans, private_level, above_exported, out, at);
            at[i.module as usize] = out.len() as u32;
            out.push(e);
        }
    }
    pub fn index(&self, module: Name) -> Option<u32> {
        self.by_name.get(&module).copied()
    }
    /// The modules whose data `v` sees, each with whether `v` sees its private part (always for a module that is not
    /// a `module` file, whose exported part is all of it).
    pub fn view(&self, v: &ModuleSet) -> Vec<(Name, bool)> {
        (0..self.names.len() as u32)
            .filter(|&m| v.contains(m))
            .map(|m| (self.names[m as usize], v.private(m) || !self.is_module[m as usize]))
            .collect()
    }
    /// The modules module `m`'s environment has, in the order Lean's import adds them and their entries
    /// (`importModulesCore`'s `header.modules`, `effective_imports`), `m` last.
    pub fn header_modules(&self, m: u32) -> Arc<[u32]> {
        if let Some((last, order)) = &*self.headers.lock().unwrap() && *last == m {
            return order.clone();
        }
        let mut order: Vec<u32> = self.effective_imports(m).iter().map(|e| e.module).collect();
        order.push(m);
        let order: Arc<[u32]> = order.into();
        *self.headers.lock().unwrap() = Some((m, order.clone()));
        order
    }
    /// The modules of `v` in module `m`'s `header_modules` order, each with whether `v` sees its private part.
    pub fn import_order(&self, m: u32, v: &ModuleSet) -> Vec<(Name, bool)> {
        self.header_modules(m).iter().filter(|&&x| v.contains(x)).map(|&x| (self.names[x as usize], v.private(x) || !self.is_module[x as usize])).collect()
    }
    /// The position of each module in module `m`'s `header_modules` order, `u32::MAX` for a module `m`'s import does
    /// not load.
    pub fn import_rank(&self, m: u32) -> Vec<u32> {
        let mut rank = vec![u32::MAX; self.imports.len()];
        for (k, &x) in self.header_modules(m).iter().enumerate() {
            rank[x as usize] = k as u32;
        }
        rank
    }
    /// Whether a declaration seeing `v` sees an entry module `m` added; `private_only` says whether Lean exports the
    /// entry only at the private level, which takes `m`'s private part.
    #[inline]
    pub fn sees_entry(&self, v: &ModuleSet, m: u32, private_only: impl FnOnce() -> bool) -> bool {
        let access = v.access(m);
        access != 0 && (access & 2 != 0 || !self.is_module[m as usize] || !private_only())
    }
    /// Whether the constant has its original form in the current public environment. An independently
    /// realizing owner can expose it; private imports and `import all` do not re-export their declarations.
    pub fn exposed(&self, i: usize, view: Option<&ModuleSet>) -> bool {
        self.public_form(i, view) == Exported::AsIs
    }
    /// Whether the constant exists in the current public environment, including an axiom view.
    pub fn contains_public(&self, i: usize, view: Option<&ModuleSet>) -> bool {
        self.public_form(i, view) != Exported::Absent
    }

    #[inline(always)]
    pub(crate) fn has_adopted(&self, i: usize) -> bool {
        self.adopted_bits.get(i >> 6).is_some_and(|&w| (w & (1u64 << (i & 63))) != 0)
    }

    pub(crate) fn public_form(&self, i: usize, view: Option<&ModuleSet>) -> Exported {
        let public = |m: u32, f: Exported| {
            if m == crate::info::ALWAYS || view.is_some_and(|v| !has(&v.exported, m)) {
                Exported::Absent
            } else if self.is_module[m as usize] {
                f
            } else {
                Exported::AsIs
            }
        };
        let mut form = public(self.of_const[i], self.form[i]);
        if form != Exported::AsIs && self.has_adopted(i) {
            for &(m, exported) in self.adopted.get(&(i as u32)).into_iter().flatten() {
                match public(m, exported) {
                    Exported::AsIs => return Exported::AsIs,
                    Exported::Axiom => form = Exported::Axiom,
                    Exported::Absent => {}
                }
            }
        }
        form
    }
    /// All owners in the installed directory, including adoptions. Slots allocated in another
    /// realization can be outside the directory or reserved without an owner.
    pub(crate) fn installed_holders(&self, i: usize) -> impl Iterator<Item = u32> + '_ {
        self.of_const.get(i).into_iter().flat_map(move |_| self.holders(None, i))
            .filter(|&m| m != crate::info::ALWAYS)
    }
    /// The module of the `i`-th constant.
    #[inline]
    pub fn of_const(&self, i: usize) -> u32 {
        self.of_const[i]
    }
    /// The owner and adopters whose loaded module data contains constant `i`. A private
    /// realization contributes to `const2ModIdx` only when the import loads its private part.
    pub fn holders<'a>(&'a self, v: Option<&'a ModuleSet>, i: usize) -> impl Iterator<Item = u32> + 'a {
        let adopted = self.has_adopted(i).then(|| &self.adopted[&(i as u32)]);
        std::iter::once((self.of_const[i], self.form[i]))
            .chain(adopted.into_iter().flatten().copied())
            .filter_map(move |(m, form)| {
                let present = v.is_none_or(|v| v.contains(m)
                    && (form != Exported::Absent || v.private(m) || !self.is_module(m)));
                present.then_some(m)
            })
    }
    /// The owner and adopters whose exported module data contains constant `i` (`base.public` in
    /// Lean's `importModulesCore`).
    pub fn public_holders<'a>(&'a self, v: Option<&'a ModuleSet>, i: usize) -> impl Iterator<Item = u32> + 'a {
        let adopted = self.has_adopted(i).then(|| &self.adopted[&(i as u32)]);
        std::iter::once((self.of_const[i], self.form[i]))
            .chain(adopted.into_iter().flatten().copied())
            .filter_map(move |(m, form)| {
                let present = m != crate::info::ALWAYS
                    && v.is_none_or(|v| has(&v.exported, m))
                    && (form != Exported::Absent || !self.is_module(m));
                present.then_some(m)
            })
    }
    /// How module `m` exports constant `i`, including a constant it adopts from another module.
    pub fn exported_form(&self, m: u32, i: usize) -> Option<Exported> {
        let form = if self.of_const.get(i) == Some(&m) {
            self.form[i]
        } else {
            self.adopted.get(&(i as u32))?.iter().find(|(a, _)| *a == m)?.1
        };
        Some(if self.is_module[m as usize] { form } else { Exported::AsIs })
    }
    /// How module `m`'s `.olean` part of level `private` holds its `i`-th constant: itself at the private level
    /// (`Some(false)`); at an exported one, as the module exports it (`Some(true)` its axiom form, `None` nothing for a
    /// private declaration).
    pub fn part_form(&self, m: u32, i: usize, private: bool) -> Option<bool> {
        if private || !self.is_module[m as usize] { return Some(false); }
        match self.exported_form(m, i)? {
            Exported::AsIs => Some(false),
            Exported::Axiom => Some(true),
            Exported::Absent => None,
        }
    }
    /// Whether the `i`-th constant is already exported as `Exported::AsIs` (or by a non-`module` file) by any module
    /// in `loaded`. Used when validating duplicate theorem realizations behind private imports so an already-public
    /// realization can be adopted without leaking a module-private theorem body.
    pub fn exported_as_is_in(&self, loaded: &ModuleSet, i: usize) -> bool {
        let owner = self.of_const[i];
        if loaded.contains(owner) && (self.form[i] == Exported::AsIs || !self.is_module[owner as usize]) {
            return true;
        }
        if !self.has_adopted(i) {
            return false;
        }
        self.adopted.get(&(i as u32)).is_some_and(|adopters| {
            adopters
                .iter()
                .any(|&(m, form)| loaded.contains(m) && (form == Exported::AsIs || !self.is_module[m as usize]))
        })
    }

    /// Cheap pre-check whether constant slot `i` has any holder (owner or adopter) other than `current` that is
    /// both ranked in `rank` and visible in `v`, without decoding the constant record.
    pub(crate) fn has_ranked_visible_holder(&self, v: &ModuleSet, rank: &[u32], current: u32, i: usize) -> bool {
        let holder_visible = |h: u32, form: Exported| {
            if h == current || rank.get(h as usize).copied().unwrap_or(u32::MAX) == u32::MAX {
                return false;
            }
            match v.access(h) {
                0 => false,
                3 => true,
                _ => !self.is_module[h as usize] || form != Exported::Absent,
            }
        };
        if holder_visible(self.of_const[i], self.form[i]) {
            return true;
        }
        self.has_adopted(i) && self.adopted.get(&(i as u32)).is_some_and(|adopters| {
            adopters.iter().any(|&(a, f)| holder_visible(a, f))
        })
    }

    /// Each module in `v` that exposes constant `i` (its owner and any adopters), with the view `v` sees through
    /// that module, whether that module's copy is lossy, and its type (preserving an adopter's exact lossless type
    /// when a lossless module adopted a lossy owner's slot).
    pub(crate) fn seen_holders<'a>(
        &'a self,
        v: &ModuleSet,
        i: usize,
        c: &'a Const,
    ) -> Vec<(u32, &'a Const, bool, crate::expr::Expr)> {
        let mut out = Vec::new();
        let owner = self.of_const[i];
        let owner_lossy = self.is_lossy(owner);
        if let Some(seen) = self.seen_through(v, owner, || self.form[i], i, c) {
            out.push((owner, seen, owner_lossy, seen.ty));
        }
        if self.has_adopted(i) {
            for &(adopter, form) in self.adopted.get(&(i as u32)).into_iter().flatten() {
                if let Some(seen) = self.seen_through(v, adopter, || form, i, c) {
                    let adopter_lossy = self.is_lossy(adopter);
                    let (lossy, ty) = if !owner_lossy {
                        (adopter_lossy, seen.ty)
                    } else if !adopter_lossy
                        && let Some(&exact) = self.adopted_exact_ty.get(&(i as u32, adopter))
                    {
                        (false, exact)
                    } else {
                        (true, seen.ty)
                    };
                    out.push((adopter, seen, lossy, ty));
                }
            }
        }
        out
    }

    /// The `i`-th constant `c` as a declaration seeing `v` sees it: itself, its axiom form, or nothing.
    #[inline]
    pub fn as_seen<'a>(&'a self, v: &ModuleSet, i: usize, c: &'a Const) -> Option<&'a Const> {
        let m = self.of_const[i];
        let seen = self.seen_through(v, m, || self.form[i], i, c);
        if !self.has_adopted(i) || seen.is_some_and(|k| !matches!(k.kind, Kind::Axiom)) {
            return seen;
        }
        self.seen_with_adopters(v, i, c, seen)
    }

    /// The form [`Modules::as_seen`] gives the `i`-th constant for a declaration seeing `v`, without the constant:
    /// `Some(false)` itself, `Some(true)` its axiom form, `None` not at all; `is_axiom` says whether the constant is an
    /// axiom, which `as_seen` reads to decide whether a form it found ends its search.
    pub fn seen_as(&self, v: &ModuleSet, i: usize, is_axiom: impl Fn() -> bool) -> Option<bool> {
        let through = |m: u32, form: Exported| match v.access(m) {
            0 => None,
            3 => Some(false),
            _ => match form {
                Exported::AsIs => Some(false),
                _ if !self.is_module[m as usize] => Some(false),
                Exported::Axiom => Some(true),
                Exported::Absent => None,
            },
        };
        let mut seen = through(self.of_const[i], self.form[i]);
        if !self.has_adopted(i) {
            return seen;
        }
        let Some(adopters) = self.adopted.get(&(i as u32)) else {
            return seen;
        };
        if seen == Some(false) && !is_axiom() {
            return seen;
        }
        for &(a, f) in adopters {
            if let Some(axiom) = through(a, f) {
                if !axiom && !is_axiom() {
                    return Some(false);
                }
                seen = Some(axiom);
            }
        }
        seen
    }
    /// The axiom form of the `i`-th constant, `c`, as [`Modules::as_seen`] gives it.
    pub(crate) fn axiom_form<'a>(&'a self, i: usize, c: &'a Const) -> Option<&'a Const> {
        self.axioms.get(&(i as u32), c)
    }
    fn seen_with_adopters<'a>(&'a self, v: &ModuleSet, i: usize, c: &'a Const, mut seen: Option<&'a Const>) -> Option<&'a Const> {
        for &(a, f) in self.adopted.get(&(i as u32)).into_iter().flatten() {
            if let Some(k) = self.seen_through(v, a, || f, i, c) {
                // An independent realization can make a declaration visible when its first owner hides it, or
                // retain its theorem form where another import has an axiom view (Lean's `subsumesInfo`).
                if !matches!(k.kind, Kind::Axiom) {
                    return Some(k);
                }
                seen = Some(k);
            }
        }
        seen
    }
    /// The `i`-th constant `c` as a declaration seeing `v` sees it through module `m`, which exports it as `form`.
    fn seen_through<'a>(&'a self, v: &ModuleSet, m: u32, form: impl FnOnce() -> Exported, i: usize, c: &'a Const) -> Option<&'a Const> {
        match v.access(m) {
            0 => return None,
            3 => return Some(c),
            _ => {}
        }
        match form() {
            Exported::AsIs => Some(c),
            _ if !self.is_module[m as usize] => Some(c),
            Exported::Axiom => Some(self.axioms.get(&(i as u32), c).expect("an axiom export's constant")),
            Exported::Absent => None,
        }
    }
    /// Number of cached import closures (diagnostic).
    pub fn closures_len(&self) -> usize { self.closures.lock().unwrap().len() }
    /// Drop cached import closures (for example after startup planning).
    pub fn clear_closures(&self) { self.closures.lock().unwrap().clear(); }
    /// Isolate deferred axiom-view materialization and closure cache in a forked lane to avoid CoW.
    pub fn layer_for_lane(&mut self) {
        self.axioms.layer_for_lane();
        self.by_name.freeze_for_lane();
        self.by_module.extra.freeze_for_lane();
        std::mem::forget(std::mem::take(&mut self.closures));
        std::mem::forget(std::mem::take(&mut self.headers));
    }
    /// The declaration view of a file, including the declarations added by the file itself.
    pub fn visible(&self, m: u32) -> ModuleSet {
        let access = if self.is_module(m) { ImportAccess::All } else { ImportAccess::Legacy };
        self.import_closure(m, access, true)
    }
    /// Legacy files import every private part. In a module, only paths of `import all`
    /// edges expose bodies. Visit just those edges, including upgrades along a second path.
    pub(crate) fn body_visibility(&self, root: u32) -> (bool, Vec<u32>) {
        if !self.is_module(root) { return (true, Vec::new()); }
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![root];
        let mut private = Vec::new();
        while let Some(m) = stack.pop() {
            for edge in &self.imports[m as usize] {
                if ImportAccess::All.through(edge) == Some(ImportAccess::All)
                    && edge.module != root && seen.insert(edge.module)
                {
                    private.push(edge.module);
                    stack.push(edge.module);
                }
            }
        }
        (false, private)
    }

    /// Like [`Modules::visible`], without retaining the result in `self.closures` (used during startup planning).
    pub fn visible_uncached(&self, m: u32) -> ModuleSet {
        let access = if self.is_module(m) { ImportAccess::All } else { ImportAccess::Legacy };
        if let Some(s) = self.closures.lock().unwrap().get(&(m, access, true)) { return s.clone(); }
        self.compute_closure(m, access, true)
    }
    /// The modules `m`'s environment has: its whole import closure, which Lean's import loads whatever each import's
    /// visibility, as the kernel's view of `m` does.
    pub fn loaded(&self, m: u32) -> ModuleSet {
        self.import_closure(m, ImportAccess::Legacy, false)
    }
    fn import_closure(&self, m: u32, level: ImportAccess, exported: bool) -> ModuleSet {
        const MAX_CLOSURES: usize = 256;
        let key = (m, level, exported);
        if let Some(s) = self.closures.lock().unwrap().get(&key) { return s.clone(); }
        let s = self.compute_closure(m, level, exported);
        let mut cache = self.closures.lock().unwrap();
        if cache.len() >= MAX_CLOSURES { cache.clear(); }
        cache.insert(key, s.clone());
        s
    }
    fn compute_closure(&self, m: u32, level: ImportAccess, exported: bool) -> ModuleSet {
        #[inline]
        fn state_bit(lvl: ImportAccess, exp: bool) -> u8 {
            match (lvl, exp) {
                (ImportAccess::Exported, false) => 1 << 0,
                (ImportAccess::Exported, true) => 1 << 1,
                (ImportAccess::All, false) => 1 << 2,
                (ImportAccess::All, true) => 1 << 3,
                (ImportAccess::Legacy, false) => 1 << 4,
                (ImportAccess::Legacy, true) => 1 << 5,
            }
        }
        let n = self.imports.len();
        let mut seen = vec![0u8; n];
        let mut touched = Vec::new();
        let mut stack = Vec::new();
        let bit = state_bit(level, exported);
        seen[m as usize] = bit;
        touched.push(m);
        stack.push((m, level, exported));
        while let Some((u, lvl, exp)) = stack.pop() {
            for i in &self.imports[u as usize] {
                let Some(child_lvl) = lvl.through(i) else { continue };
                let child_exp = exp && lvl != ImportAccess::Legacy && i.public;
                let b = state_bit(child_lvl, child_exp);
                let slot = &mut seen[i.module as usize];
                if *slot & b != 0 { continue; }
                if *slot == 0 { touched.push(i.module); }
                *slot |= b;
                stack.push((i.module, child_lvl, child_exp));
            }
        }
        let max_u = touched.iter().copied().max().unwrap_or(m) as usize;
        let mut access = vec![0u64; max_u / 32 + 1];
        let mut public = Vec::new();
        if exported {
            let max_pub = touched.iter().copied()
                .filter(|&u| seen[u as usize] & ((1 << 1) | (1 << 3) | (1 << 5)) != 0)
                .max().unwrap_or(m) as usize;
            public.resize(max_pub / 64 + 1, 0);
        }
        for u in touched {
            let mask = seen[u as usize];
            let val: u64 = if mask & ((1 << 2) | (1 << 3) | (1 << 4) | (1 << 5)) != 0 { 3 } else { 1 };
            access[u as usize / 32] |= val << (2 * (u % 32));
            if exported && mask & ((1 << 1) | (1 << 3) | (1 << 5)) != 0 {
                set(&mut public, u);
            }
        }
        ModuleSet { access: access.into(), exported: public.into(), id: next_module_id() }
    }
}


/// Exact per-module visibility projections over a dependency prefix `0..limit`, computed once in one topological pass.
pub struct DepVisibility {
    limit: usize,
    words: usize,
    is_module: Vec<bool>,
    all_vis: Vec<u64>,
    all_priv: Vec<u64>,
    legacy_vis: Vec<u64>,
}

impl DepVisibility {
    /// `(visible_bits, private_bits)` slices over `0..limit` for module `m`, matching `Modules::visible(m)`.
    #[inline]
    pub fn slices(&self, m: u32) -> (&[u64], &[u64]) {
        let base = m as usize * self.words;
        let end = base + self.words;
        if self.is_module[m as usize] {
            (&self.all_vis[base..end], &self.all_priv[base..end])
        } else {
            (&self.legacy_vis[base..end], &self.legacy_vis[base..end])
        }
    }

    #[inline]
    pub fn contains(&self, m: u32, x: u32) -> bool {
        let idx = x as usize;
        if idx >= self.limit { return false; }
        let (vis, _) = self.slices(m);
        (vis[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    #[inline]
    pub fn private(&self, m: u32, x: u32) -> bool {
        let idx = x as usize;
        if idx >= self.limit { return false; }
        let (_, priv_bits) = self.slices(m);
        (priv_bits[idx >> 6] & (1u64 << (idx & 63))) != 0
    }
}

/// Compact `(visible && !private)` visibility mask for a chosen set of target modules `targets[0..K]`,
/// computed in one topological pass (`O(E * ceil(K / 64))`) using `ceil(K / 64)` words per module.
pub struct TargetVisibility {
    words: usize,
    is_module: Vec<bool>,
    axiom_mask: Vec<u64>,
}

impl TargetVisibility {
    /// Bitmask over `0..K` where bit `j` is set iff module `m` is a `module` file that sees
    /// `targets[j]` in `Modules::visible(m)` without private access (`contains && !private`).
    #[inline]
    pub fn mask(&self, m: u32) -> &[u64] {
        let idx = m as usize;
        if self.words == 0 || !self.is_module.get(idx).copied().unwrap_or(false) {
            return &[];
        }
        let base = idx * self.words;
        &self.axiom_mask[base..base + self.words]
    }
}

/// Memoized dependency-prefix order for legacy (`!is_module`) modules, matching `effective_imports` up to the first
/// non-image module.
pub struct LegacyPrefixCache {
    limit: usize,
    /// Full post-order DFS for dependency modules `< limit` whose entire closure is inside `is_image`.
    /// `None` if not yet computed; `Some((order, stopped))` where `stopped == true` means a non-image node was hit.
    entries: Vec<Option<(Vec<u32>, bool)>>,
}

impl LegacyPrefixCache {
    pub fn new(num_modules: usize, limit: usize) -> Self {
        Self { limit, entries: vec![None; num_modules] }
    }

    fn compute_or_get(&mut self, modules: &Modules, u: u32, is_image: &dyn Fn(u32) -> bool) -> &(Vec<u32>, bool) {
        if self.entries[u as usize].is_none() {
            let mut order = Vec::new();
            let mut seen = vec![0u64; self.limit.div_ceil(64)];
            let mut stopped = false;
            for &i in &modules.imports[u as usize] {
                let c = i.module;
                if (c as usize) < self.limit && (seen[c as usize >> 6] & (1u64 << (c & 63))) != 0 {
                    continue;
                }
                let (child_order, child_stopped) = {
                    let entry = self.compute_or_get(modules, c, is_image);
                    (entry.0.clone(), entry.1)
                };
                for x in child_order {
                    let xi = x as usize;
                    let mask = 1u64 << (xi & 63);
                    if seen[xi >> 6] & mask == 0 {
                        seen[xi >> 6] |= mask;
                        order.push(x);
                    }
                }
                if child_stopped {
                    stopped = true;
                    break;
                }
            }
            if !stopped {
                if (u as usize) < self.limit && is_image(u) {
                    let ui = u as usize;
                    let mask = 1u64 << (ui & 63);
                    if seen[ui >> 6] & mask == 0 {
                        order.push(u);
                    }
                } else {
                    stopped = true;
                }
            }
            self.entries[u as usize] = Some((order, stopped));
        }
        self.entries[u as usize].as_ref().expect("computed entry")
    }
}

impl Modules {
    /// Exact visibility projections over dependency modules `0..limit` for every module in `self`,
    /// computed in one topological pass (`O(E * ceil(limit / 64))`).
    pub fn len(&self) -> usize { self.imports.len() }

    #[inline]
    pub fn graph_gen(&self) -> u64 { self.graph_gen }

    fn topo_post_order(&self) -> Vec<usize> {
        let n = self.imports.len();
        let mut order = Vec::with_capacity(n);
        let mut state = vec![0u8; n];
        let mut stack = Vec::new();
        for start in 0..n {
            if state[start] != 0 { continue; }
            state[start] = 1;
            stack.push((start, 0usize));
            while let Some((u, idx)) = stack.last_mut() {
                let u = *u;
                if *idx < self.imports[u].len() {
                    let c = self.imports[u][*idx].module as usize;
                    *idx += 1;
                    if state[c] == 0 {
                        state[c] = 1;
                        stack.push((c, 0));
                    }
                } else {
                    state[u] = 2;
                    order.push(u);
                    stack.pop();
                }
            }
        }
        order
    }

    pub fn dep_visibility(&self, limit: usize) -> DepVisibility {
        let n = self.imports.len();
        let limit = limit.min(n);
        let words = limit.div_ceil(64);
        let total = n * words;
        let mut exp_vis = vec![0u64; total];
        let mut all_vis = vec![0u64; total];
        let mut all_priv = vec![0u64; total];
        let mut legacy_vis = vec![0u64; total];
        for u in self.topo_post_order() {
            let ub = u * words;
            if u < limit {
                let w = u >> 6;
                let bit = 1u64 << (u & 63);
                exp_vis[ub + w] |= bit;
                all_vis[ub + w] |= bit;
                all_priv[ub + w] |= bit;
                legacy_vis[ub + w] |= bit;
            }
            for imp in &self.imports[u] {
                let cb = imp.module as usize * words;
                if cb == ub { continue; }
                // Legacy traverses every edge.
                for k in 0..words {
                    legacy_vis[ub + k] |= legacy_vis[cb + k];
                }
                if imp.public {
                    for k in 0..words {
                        exp_vis[ub + k] |= exp_vis[cb + k];
                    }
                }
                if imp.all {
                    for k in 0..words {
                        all_vis[ub + k] |= all_vis[cb + k];
                        all_priv[ub + k] |= all_priv[cb + k];
                    }
                } else {
                    for k in 0..words {
                        all_vis[ub + k] |= exp_vis[cb + k];
                    }
                }
            }
        }
        DepVisibility {
            limit,
            words,
            is_module: self.is_module.iter().copied().collect(),
            all_vis,
            all_priv,
            legacy_vis,
        }
    }

    /// Exact `(visible && !private)` projection for `targets[0..K]` across all modules in one topological pass.
    pub fn target_axiom_visibility(&self, targets: &[u32]) -> TargetVisibility {
        if targets.is_empty() {
            return TargetVisibility { words: 0, is_module: Vec::new(), axiom_mask: Vec::new() };
        }
        let n = self.imports.len();
        let words = targets.len().div_ceil(64);
        let total = n * words;
        let mut exp_vis = vec![0u64; total];
        let mut all_vis = vec![0u64; total];
        let mut all_priv = vec![0u64; total];
        for (j, &t) in targets.iter().enumerate() {
            let ti = t as usize;
            if ti < n {
                let tb = ti * words;
                let w = j >> 6;
                let bit = 1u64 << (j & 63);
                exp_vis[tb + w] |= bit;
                all_vis[tb + w] |= bit;
                all_priv[tb + w] |= bit;
            }
        }
        for u in self.topo_post_order() {
            let ub = u * words;
            for imp in &self.imports[u] {
                let cb = imp.module as usize * words;
                if cb == ub { continue; }
                if imp.public {
                    for k in 0..words {
                        exp_vis[ub + k] |= exp_vis[cb + k];
                    }
                }
                if imp.all {
                    for k in 0..words {
                        all_vis[ub + k] |= all_vis[cb + k];
                        all_priv[ub + k] |= all_priv[cb + k];
                    }
                } else {
                    for k in 0..words {
                        all_vis[ub + k] |= exp_vis[cb + k];
                    }
                }
            }
        }
        for i in 0..total {
            all_vis[i] &= !all_priv[i];
        }
        TargetVisibility {
            words,
            is_module: self.is_module.iter().copied().collect(),
            axiom_mask: all_vis,
        }
    }

    /// The leading prefix of `import_order(m, &visible(m))` (excluding `m` itself) consisting of modules `< limit`
    /// satisfying `is_image(x)`, returning `(x, private)` pairs. Exact match to `import_order` + `map_while`.
    pub fn dep_import_prefix(
        &self,
        m: u32,
        vis: &DepVisibility,
        limit: usize,
        is_image: &dyn Fn(u32) -> bool,
        cache: &mut LegacyPrefixCache,
    ) -> Vec<(u32, bool)> {
        if !self.is_module[m as usize] {
            let mut out = Vec::new();
            let mut seen = vec![0u64; limit.div_ceil(64)];
            for &i in &self.imports[m as usize] {
                let c = i.module;
                if (c as usize) < limit && (seen[c as usize >> 6] & (1u64 << (c & 63))) != 0 {
                    continue;
                }
                let (child_order, child_stopped) = {
                    let entry = cache.compute_or_get(self, c, is_image);
                    (entry.0.clone(), entry.1)
                };
                for x in child_order {
                    let xi = x as usize;
                    let mask = 1u64 << (xi & 63);
                    if seen[xi >> 6] & mask == 0 {
                        seen[xi >> 6] |= mask;
                        out.push((x, true));
                    }
                }
                if child_stopped {
                    break;
                }
            }
            out
        } else {
            self.effective_imports(m)
                .into_iter()
                .filter(|e| e.has_data && e.module != m)
                .map_while(|e| {
                    if (e.module as usize) < limit && is_image(e.module) {
                        Some((e.module, vis.private(m, e.module) || !self.is_module[e.module as usize]))
                    } else {
                        None
                    }
                })
                .collect()
        }
    }
}
