//! A proof worker's Lean runtime, linked to the command thread's initialized imports.
#![forbid(unsafe_code)]
use super::{IMPORTS, Meta, MetaHost, env, lend};
use crate::elab::Elab;
use crate::meta::Meta as NativeMeta;
use lean_rt::images::Images;
use lean_rt::interp::{InitializedConstants, SharedImports, Trap};
use rustc_hash::FxHashMap;

pub(in crate::elab) struct ProofRuntime {
    path: String,
    images: Images,
    expected_extensions: FxHashMap<usize, String>,
    initialized: InitializedConstants,
    imports_directory: SharedImports<MetaHost<NativeMeta>>,
    active_image_scope: Option<std::sync::Arc<[bool]>>,
    imports: Option<Vec<String>>,
}

impl ProofRuntime {
    /// Capture the immutable program and initialized import values while the command runtime is entered.
    pub(in crate::elab) fn capture(e: &mut Elab<NativeMeta>) -> Result<Self, String> {
        let path = super::runtime_search_path().ok_or("no Lean runtime search path")?;
        let mut meta = Meta::<NativeMeta>::enter(e).ok_or("no Lean meta layer")?;
        let rt = &mut meta.rt;
        let expected_extensions = env::extension_names(rt).map_err(|Trap(error)| error)?;
        Ok(Self {
            path,
            images: rt.host.im.clone(),
            expected_extensions,
            initialized: rt.initialized_constants(),
            imports_directory: rt.shared_imports(),
            active_image_scope: rt.host.active_image_scope.clone(),
            imports: IMPORTS.with(|imports| imports.borrow().clone()),
        })
    }

    /// Install one runtime on the proof thread before constructing its elaborator.
    pub(in crate::elab) fn install(self) -> Result<lend::WorkerRuntimeLifetime, String> {
        IMPORTS.with(|value| value.replace(self.imports));
        let mut meta = Meta::<NativeMeta>::from_initialized_images(
            &self.path,
            self.images,
            self.initialized,
            self.imports_directory,
            self.active_image_scope,
        );
        let actual = env::extension_names(&mut meta.rt).map_err(|Trap(error)| error)?;
        if actual != self.expected_extensions {
            return Err("proof runtime's extension indices differ".into());
        }
        Ok(lend::install_worker_runtime(meta))
    }
}

#[cfg(test)]
mod tests {
    use super::ProofRuntime;

    #[test]
    fn proof_runtime_packet_crosses_threads() {
        fn assert_send<T: Send>() {}
        assert_send::<ProofRuntime>();
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn initialized_runtime_enters_on_a_proof_thread() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::env::{Env, Store};
                use crate::info::Info;
                use crate::meta::Meta as NativeMeta;

                super::super::set_imports(&["Lean".into()]);
                let fresh = || {
                    Elab::new(NativeMeta::new(
                        Store::empty(),
                        Env::new(Vec::new()),
                        Info::default(),
                    ))
                };
                let mut main = fresh();
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let imports = {
                    let layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    layer.rt.host.im.modules().as_ptr() as usize
                };
                let worker = ProofWorker::start_native(runtime, fresh).unwrap();
                let result = worker
                    .submit(move |e| {
                        let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                        assert_eq!(layer.rt.host.im.modules().as_ptr() as usize, imports);
                        super::env::extension_names(&mut layer.rt).unwrap().len()
                    })
                    .unwrap();
                assert_ne!(result.recv().unwrap(), 0);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Lazy value roots ([`super::super::lazy_value`]) are read the same in the runtime that made them and in another:
    /// natively (`to_expr`) and by Lean's observation (`case`, `proj`, `Expr.data`), one root first read where it was
    /// made, another first read by the receiver. They cross under a persistent parent: a shared task's persistent result
    /// crosses without a walk at all, and its roots are read by the same paths, which no harness here runs with two
    /// runtimes sharing a task. A third root is frozen as an info tree holds it (`Conv::lean_expr`). The receiver maps the
    /// root's artifact at an index of its own, behind a decoy section at the producer's index whose node there holds
    /// another term.
    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT and a matching LeapMeta toolchain image"]
    fn lazy_value_roots_read_natively_and_by_lean_and_cross_to_the_proof_worker() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::expr::E;
                use crate::meta::Meta as NativeMeta;
                use super::super::{handles, lazy_value, proof_graph::BranchLeanGraph};
                use super::super::lend::Lend as _;

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                // Constants sections of one definition each, `T.v : Nat := Nat.succ Nat.zero` and, as a decoy of the same
                // shape, `T.v : Nat := Nat.pred Nat.zero`.
                let section = |main: &mut Elab<NativeMeta>, head: &str| {
                    let (nat, f, zero, v) = (main.m.st.names.of("Nat"), main.m.st.names.of(head),
                        main.m.st.names.of("Nat.zero"), main.m.st.names.of("T.v"));
                    let ty = main.m.st.cnst(nat, &[]);
                    let (f, a) = (main.m.st.cnst(f, &[]), main.m.st.cnst(zero, &[]));
                    let value = main.m.st.app(f, a);
                    let c = crate::env::Const { name: v, lparams: vec![], ty, unsafe_: false, kind: crate::env::Kind::Def {
                        value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false } };
                    (crate::build::const_section::write(&main.m.st, &[&c], &crate::env::Env::new(Vec::new())), f, a)
                };
                let (bytes, f, a) = section(&mut main, "Nat.succ");
                let (decoy, _, _) = section(&mut main, "Nat.pred");
                let dir = std::env::temp_dir().join(format!("lazy-value-test-{}", std::process::id()));
                std::fs::create_dir_all(&dir).unwrap();
                let (path, decoy_path) = (dir.join("value.section"), dir.join("decoy.section"));
                std::fs::write(&path, &bytes).unwrap();
                std::fs::write(&decoy_path, &decoy).unwrap();
                let (hash, len, decoy_len) = ([42u8; 32], bytes.len(), decoy.len());
                let m = main.m.env.add_mapped_module(crate::env::MappedModule::deferred(path.clone(), 0, len, hash));
                let node = main.m.env.decode_shell(&main.m.st, (m, 0)).1.expect("a definition's value node");
                let graph = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    let root = lazy_value::make(&mut layer.rt.host, (m, node), lazy_value::DEFINITION);
                    let untouched = lazy_value::make(&mut layer.rt.host, (m, node), lazy_value::DEFINITION);
                    // Native use: the decoded term.
                    let e = handles::to_expr(&mut layer.rt.host, root.borrow()).unwrap();
                    assert_eq!(layer.rt.elab().m.st.get(e), E::App(f, a));
                    // Lean's observation: the genuine `Expr`, its fields the term's and its data a handle's of it.
                    assert_eq!(handles::case_tag(&mut layer.rt, root.borrow()).unwrap(), handles::tags::APP);
                    let fun = handles::proj(&mut layer.rt, root.borrow(), 0).unwrap();
                    assert_eq!(handles::to_expr(&mut layer.rt.host, fun).unwrap(), f);
                    let handle = handles::expr(&mut layer.rt.host, e);
                    assert_eq!(handles::expr_data(&mut layer.rt, root.borrow()).unwrap(),
                        handles::expr_data(&mut layer.rt, handle.borrow()).unwrap());
                    // A frozen info tree's: a fresh root converted by `Conv::lean_expr`, Lean's own application of
                    // `Nat.succ` to `Nat.zero`.
                    let fresh = lazy_value::make(&mut layer.rt.host, (m, node), lazy_value::DEFINITION);
                    let fresh = fresh.borrow().downcast::<lean_rt::views::Expr>().unwrap().to_owned();
                    let frozen = super::super::info::frozen_term(&mut layer.rt, fresh).unwrap().erase();
                    assert!(!frozen.borrow().is_external());
                    assert_eq!(frozen.borrow().tag() as usize, handles::tags::APP);
                    assert_eq!(handles::to_expr(&mut layer.rt.host, frozen.borrow().field(0)).unwrap(), f);
                    assert_eq!(handles::to_expr(&mut layer.rt.host, frozen.borrow().field(1)).unwrap(), a);
                    // Under a persistent parent, as a value the proof worker receives.
                    let parent = lean_rt::obj::Obj::ctor(0, [root.clone(), untouched.clone()], 0);
                    parent.mark_persistent();
                    BranchLeanGraph::capture(&mut layer.rt, &[parent.borrow()], &rustc_hash::FxHashSet::default()).unwrap()
                };
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let worker = ProofWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot))).unwrap();
                let received = worker
                    .submit(move |e| {
                        // The decoy at the producer's index, whose node there is `Nat.pred Nat.zero`; the root's artifact
                        // after it.
                        let d = e.m.env.add_mapped_module(crate::env::MappedModule::deferred(decoy_path, 0, decoy_len, [7u8; 32]));
                        assert_eq!(d, m);
                        assert_eq!(e.m.env.decode_shell(&e.m.st, (d, 0)).1, Some(node));
                        let there = e.m.env.add_mapped_module(crate::env::MappedModule::deferred(path, 0, len, hash));
                        assert_ne!(there, m);
                        let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                        let copied = graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        let parent = copied[0].borrow();
                        // The untouched root: first Lean's observation, then native use.
                        let untouched = parent.field(1);
                        let tag = handles::case_tag(&mut layer.rt, untouched).unwrap();
                        let fun = handles::proj(&mut layer.rt, untouched, 0).unwrap();
                        let fun = handles::to_expr(&mut layer.rt.host, fun).unwrap();
                        let t1 = handles::to_expr(&mut layer.rt.host, untouched).unwrap();
                        // The root read in the producer: native use, then Lean's observation.
                        let t0 = handles::to_expr(&mut layer.rt.host, parent.field(0)).unwrap();
                        let fun0 = handles::proj(&mut layer.rt, parent.field(0), 0).unwrap();
                        let fun0 = handles::to_expr(&mut layer.rt.host, fun0).unwrap();
                        drop(layer);
                        let name = |x| match e.m.st.get(x) { E::Const(n, _) => e.m.st.names.display(n), n => format!("{n:?}") };
                        let app = |t| match e.m.st.get(t) { E::App(f, a) => (name(f), name(a)), n => panic!("an application, not {n:?}") };
                        (tag, name(fun), app(t1), app(t0), name(fun0))
                    })
                    .unwrap()
                    .recv()
                    .unwrap();
                let succ_zero = ("Nat.succ".to_string(), "Nat.zero".to_string());
                assert_eq!(received, (super::super::handles::tags::APP, "Nat.succ".to_string(), succ_zero.clone(), succ_zero,
                    "Nat.succ".to_string()));
                std::fs::remove_dir_all(&dir).unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A lazy value read inside a declaration that already made the same closed term, one neither the image nor the
    /// dependency set has, is the declaration's term: the same id, not a second one that `==` tells apart (omega's atoms
    /// of a goal's term and of a lemma's statement over an unfolded value). Read again, and after the declaration's
    /// terms are dropped, it is the value's term.
    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT and a matching LeapMeta toolchain image"]
    fn a_lazy_value_read_in_a_declaration_is_its_own_term() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::Elab;
                use crate::meta::Meta as NativeMeta;
                use super::super::{handles, lazy_value};
                use super::super::lend::Lend as _;

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                // `T.w : Nat := Nat.pred (Nat.succ (Nat.pred Nat.zero))`, its value a term of the declaration.
                let st = &mut main.m.st;
                let (nat, succ, pred, zero, w) = (st.names.of("Nat"), st.names.of("Nat.succ"), st.names.of("Nat.pred"),
                    st.names.of("Nat.zero"), st.names.of("T.w"));
                let ty = st.cnst(nat, &[]);
                let (succ, pred, zero) = (st.cnst(succ, &[]), st.cnst(pred, &[]), st.cnst(zero, &[]));
                let inner = st.app(pred, zero);
                let inner = st.app(succ, inner);
                let value = st.app(pred, inner);
                let c = crate::env::Const { name: w, lparams: vec![], ty, unsafe_: false, kind: crate::env::Kind::Def {
                    value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false } };
                let bytes = crate::build::const_section::write(&main.m.st, &[&c], &crate::env::Env::new(Vec::new()));
                let dir = std::env::temp_dir().join(format!("lazy-value-local-{}", std::process::id()));
                std::fs::create_dir_all(&dir).unwrap();
                let path = dir.join("value.section");
                std::fs::write(&path, &bytes).unwrap();
                let m = main.m.env.add_mapped_module(crate::env::MappedModule::deferred(path, 0, bytes.len(), [43u8; 32]));
                let node = main.m.env.decode_shell(&main.m.st, (m, 0)).1.expect("a definition's value node");
                let root = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    let root = lazy_value::make(&mut layer.rt.host, (m, node), lazy_value::DEFINITION);
                    let e = handles::to_expr(&mut layer.rt.host, root.borrow()).unwrap();
                    assert_eq!(e, value, "the declaration's own term, not a second id of it");
                    assert_eq!(handles::to_expr(&mut layer.rt.host, root.borrow()).unwrap(), value);
                    root
                };
                // The declaration's terms dropped: the root's term is decoded again, not the dropped one.
                main.m.st.ex.rewind();
                {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    let e = handles::to_expr(&mut layer.rt.host, root.borrow()).unwrap();
                    let st = &layer.rt.elab().m.st;
                    let head = |t| match st.get(t) { crate::expr::E::App(f, _) => match st.get(f) {
                        crate::expr::E::Const(n, _) => st.names.display(n), n => format!("{n:?}") }, n => format!("{n:?}") };
                    assert_eq!(head(e), "Nat.pred");
                }
                std::fs::remove_dir_all(&dir).unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT and a matching LeapMeta toolchain image"]
    fn local_context_round_trip_over_mapped_imports() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::branch_terms::{BranchTerms, TermRoots};
                use crate::core::Core;
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::expr::{BI, E};
                use crate::meta::{MKind, Meta as NativeMeta, branch::BranchContext};

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                let imported = main.m.env.len();
                assert_ne!(imported, 0);
                let name = main.m.st.names.of("proof.worker.local");
                let nat = main.m.st.names.of("Nat");
                let ty = main.m.st.cnst(nat, &[]);
                let local = main.m.push_local(name, ty, None, BI::Default, false);
                let fvar_id = main.m.fvar_id(local);
                let goal = main.m.new_mvar_in(ty, main.m.lctx(), MKind::Natural, name);
                let E::MVar(goal_id) = main.m.st.get(goal) else {
                    unreachable!()
                };
                main.m.assign(goal_id, local);
                let packet = BranchContext::capture(
                    &main.m,
                    TermRoots {
                        names: vec![name],
                        levels: Vec::new(),
                        exprs: vec![goal],
                    },
                );
                let graph = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    let handle = super::super::handles::expr(&mut layer.rt.host, goal);
                    let pure = lean_rt::obj::Obj::ctor(0, [lean_rt::obj::Obj::scalar(12)], 0);
                    pure.mark_persistent();
                    let root = lean_rt::obj::Obj::ctor(0, [handle, pure.clone()], 0);
                    let address = root.borrow().field(0).addr();
                    let packet = super::super::proof_graph::BranchLeanGraph::capture(
                        &mut layer.rt, &[root.borrow()], &rustc_hash::FxHashSet::default(),
                    ).unwrap();
                    let repeated = super::super::proof_graph::BranchLeanGraph::capture(
                        &mut layer.rt, &[root.borrow()], &rustc_hash::FxHashSet::default(),
                    ).unwrap();
                    assert!(repeated.reuses(pure.borrow()));
                    let lasting_handle = super::super::handles::expr(&mut layer.rt.host, ty);
                    let lasting = lean_rt::obj::Obj::ctor(0, [lasting_handle], 0);
                    lasting.mark_persistent();
                    let lasting_address = lasting.borrow().field(0).addr();
                    let lasting_packet = super::super::proof_graph::BranchLeanGraph::capture(
                        &mut layer.rt, &[lasting.borrow()], &rustc_hash::FxHashSet::default(),
                    ).unwrap();
                    (packet, repeated, address, pure.borrow().addr(), lasting_packet, lasting_address)
                };
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let worker =
                    ProofWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot)))
                        .unwrap();
                let result = worker
                    .submit(move |e| {
                        assert_eq!(e.m.env.len(), imported);
                        let roots = packet.replay(&mut e.m);
                        assert_eq!(e.m.st.names.display(roots.names[0]), "proof.worker.local");
                        assert_eq!(e.m.massign[goal_id as usize], Some(e.m.st.fvar(fvar_id)));
                        let (graph, repeated_graph, source_handle, pure, lasting_graph, lasting_handle) = graph;
                        let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                        let copied = graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        let child = copied[0].borrow().field(0);
                        assert_ne!(child.addr(), source_handle);
                        let repeated = repeated_graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        assert_eq!(repeated[0].borrow().field(1).addr(), pure);
                        assert_ne!(repeated[0].borrow().field(0).addr(), source_handle);
                        let (_, copied_id) = super::super::handles::handle_id(child).unwrap();
                        let lasting = lasting_graph.replay(&mut layer.rt, &rustc_hash::FxHashMap::default());
                        let lasting_child = lasting[0].borrow().field(0);
                        assert_ne!(lasting_child.addr(), lasting_handle);
                        let (_, lasting_id) = super::super::handles::handle_id(lasting_child).unwrap();
                        drop(layer);
                        assert_eq!(e.m.st.get(crate::expr::Expr(copied_id)), E::MVar(goal_id));
                        assert!(matches!(e.m.st.get(crate::expr::Expr(lasting_id)), E::Const(_, _)));
                        BranchTerms::capture(&e.m.st, &roots)
                    })
                    .unwrap()
                    .recv()
                    .unwrap();
                let roots = result.replay(&mut main.m.st);
                assert_eq!(
                    main.m.st.names.display(roots.names[0]),
                    "proof.worker.local"
                );
                assert_eq!(main.m.st.get(roots.exprs[0]), E::MVar(goal_id));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT and a matching LeapMeta toolchain image"]
    fn extension_states_install_with_a_checked_environment() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, proof_worker::ProofWorker};
                use crate::meta::Meta as NativeMeta;
                use crate::name::Name;

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                let states = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    super::env::BranchExtensionStates::capture(&mut layer.rt).unwrap()
                };
                let runtime = ProofRuntime::capture(&mut main).unwrap();
                let worker = ProofWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot))).unwrap();
                worker.submit(move |e| {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                    states.install(&mut layer.rt).unwrap();
                    let environment = super::env::environment(&mut layer.rt, Name::ANON).unwrap();
                    assert!(environment.ref_handle().field(2).task_result_owned().is_some());
                }).unwrap().recv().unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
