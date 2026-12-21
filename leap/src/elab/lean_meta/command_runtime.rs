//! A command worker's Lean runtime over the command thread's import images.
#![forbid(unsafe_code)]
use super::{IMPORTS, Meta, MetaHost, env, lend};
use crate::elab::{Elab, command_worker::{CommandWorker, Ticket}};
use crate::meta::realize::{EnvironmentReader, PublishedEnvironment};
use lean_rt::obj::{Obj, Ref};
use super::options;
use crate::core::Core;
use crate::meta::Meta as NativeMeta;
use lean_rt::containers::SendObjs;
use lean_rt::images::Images;
use std::sync::mpsc::{Sender, Receiver, channel};
use lean_rt::interp::Trap;
use rustc_hash::FxHashMap;
use std::sync::{Arc, atomic::{AtomicUsize, Ordering}};

pub(in crate::elab) struct CommandRuntime {
    path: String,
    images: Images,
    artifacts: env::BuildImports,
    build_modules: crate::shared::Shared<rustc_hash::FxHashSet<String>>,
    dependencies: crate::shared::Shared<FxHashMap<String, super::DependencyImage>>,
    expected_extensions: FxHashMap<usize, String>,
    initialized_images: std::sync::Arc<Vec<(usize, Vec<u32>)>>,
    startup_roots: Option<Vec<String>>,
    imports_directory: lean_rt::interp::SharedImports<MetaHost<NativeMeta>>,
    replay_imports: super::ReplayImports,
    shared_refs: std::sync::Arc<lean_rt::interp::SharedRefState>,
    active_image_scope: Option<std::sync::Arc<[bool]>>,
    imports: Option<Vec<String>>,
}

impl CommandRuntime {
    pub(in crate::elab) fn shared_refs(&self) -> std::sync::Arc<lean_rt::interp::SharedRefState> {
        std::sync::Arc::clone(&self.shared_refs)
    }

    /// Capture the import images and completed import initializer sequence at a command boundary.
    pub(in crate::elab) fn capture(e: &mut Elab<NativeMeta>) -> Result<Self, String> {
        let path = super::runtime_search_path().ok_or("no Lean runtime search path")?;
        let mut meta = Meta::<NativeMeta>::enter(e).ok_or("no Lean meta layer")?;
        let rt = &mut meta.rt;
        let expected_extensions = env::extension_names(rt).map_err(|Trap(error)| error)?;
        let startup_roots = super::STARTUP_ROOTS.with(|value| value.borrow().clone());
        let pending = rt.host.pending_inits.clone();
        let private: Vec<u32> = super::frontend_cells().filter_map(|name| rt.find_str(name)).collect();
        let values = rt.initialized_constants(&private);
        let cells = rt.initialized_ref_cells(&values)?;
        let shared_refs = lean_rt::interp::SharedRefState::new(cells, rt.host.initialized_images.len());
        let replay_imports = super::ReplayImports {
            shared_refs: std::sync::Arc::clone(&shared_refs), private, values,
            startup: rt.initialized_startup.clone(),
            pending,
            regular: rt.host.imported_regular_inits.clone(),
            imported_fns_len: rt.host.imported_fns_len,
            pending_at_start: rt.host.pending_at_start,
        };
        Ok(Self {
            path,
            images: rt.host.im.clone(),
            artifacts: rt.host.exts.artifacts.clone(),
            build_modules: super::BUILD_MODULES.with(|b| b.borrow().clone()),
            dependencies: super::DEPENDENCY_IMAGES.with(|d| d.borrow().clone()),
            expected_extensions,
            initialized_images: rt.host.initialized_images.clone(),
            startup_roots,
            imports_directory: rt.shared_imports(),
            replay_imports, shared_refs,
            active_image_scope: rt.host.active_image_scope.clone(),
            imports: IMPORTS.with(|imports| imports.borrow().clone()),
        })
    }

    /// All readers use the same initializer roots and one write gate. Run
    /// the transitive cell scan once while the owner still has exclusive access.
    fn sibling(&self, rt: &lean_rt::interp::Rt<MetaHost<NativeMeta>>) -> Self {
        Self {
            path: self.path.clone(), images: self.images.clone(), artifacts: self.artifacts.clone(),
            build_modules: self.build_modules.clone(), dependencies: self.dependencies.clone(),
            expected_extensions: self.expected_extensions.clone(),
            initialized_images: self.initialized_images.clone(), startup_roots: self.startup_roots.clone(),
            imports_directory: rt.shared_imports(), replay_imports: self.replay_imports.clone(),
            shared_refs: self.shared_refs.clone(), active_image_scope: self.active_image_scope.clone(),
            imports: self.imports.clone(),
        }
    }

    /// Install one runtime on the reader thread before constructing its elaborator.
    pub(in crate::elab) fn install(self) -> Result<lend::WorkerRuntimeLifetime, String> {
        super::BUILD_MODULES.set(self.build_modules);
        super::DEPENDENCY_IMAGES.set(self.dependencies);
        IMPORTS.with(|value| value.replace(self.imports));
        super::STARTUP_ROOTS.with(|value| *value.borrow_mut() = self.startup_roots);
        super::DIRECT_IMPORTS.with(|value| *value.borrow_mut() = None);
        let mut meta = Meta::<NativeMeta>::from_replayed_images(
            &self.path, self.images, self.imports_directory, self.replay_imports, self.active_image_scope,
        );
        if !meta.rt.host.initializer_failures.is_empty() {
            return Err(format!("command reader initializer failed: {}", meta.rt.host.initializer_failures.join("; ")));
        }
        meta.rt.host.exts.artifacts = self.artifacts;
        meta.rt.host.initialized_images = self.initialized_images;
        let actual = env::extension_names(&mut meta.rt).map_err(|Trap(error)| error)?;
        // Import initializers can append registrations during startup.
        // Every slot the owner published must retain the same meaning.
        for (index, name) in self.expected_extensions {
            if actual.get(&index) != Some(&name) {
                return Err(format!("command reader expected extension {name} at index {index}, found {:?}", actual.get(&index)));
            }
        }
        meta.rt.tasks.set_active(false);
        Ok(lend::install_worker_runtime(meta))
    }
}

/// The same Lean strings appear both in info contexts and in the active
/// frontend. File name observations are keyed by identity, not contents.
pub(super) struct Source(lean_rt::containers::SendObjs);

impl Source {
    pub(super) fn capture(rt: &lean_rt::interp::Rt<MetaHost<NativeMeta>>) -> Result<Self, String> {
        let file = rt.host.file_name_obj.as_ref().ok_or("command has no source file")?;
        let values = vec![file.clone().erase(), rt.host.source.clone().erase()];
        lean_rt::containers::SendObjs::try_new(values).map(Self).map_err(str::to_owned)
    }

    pub(super) fn install(self, rt: &mut lean_rt::interp::Rt<MetaHost<NativeMeta>>) -> Result<(), String> {
        let values = self.0.as_slice();
        super::install_source_file(rt, values[0].clone().downcast()?, values[1].clone().downcast()?)
            .map_err(|Trap(t)| t)
    }
}

/// Effects recorded outside the elaborator. Each worker returns the
/// operations it observed, including from tasks forced by the reader.
#[derive(Default)]
pub(super) struct Observations {
    io: Option<Box<lean_rt::prims::io::Observed>>,
    file_name: bool,
    file_log: super::FileNameObservations,
    externs: Vec<u32>,
}

impl Observations {
    pub(super) fn take(rt: &mut lean_rt::interp::Rt<MetaHost<NativeMeta>>) -> Self {
        let io = rt.io.take_observed().filter(|o| !o.is_empty()).map(Box::new);
        let file_name = rt.file_name_observed();
        if file_name { rt.set_file_name_observed(false); }
        let file_log = std::mem::take(&mut rt.host.file_name_log).reader_observations();
        Self { io, file_name, file_log, externs: rt.externs_reached.drain().collect() }
    }

    pub(super) fn merge(self, rt: &mut lean_rt::interp::Rt<MetaHost<NativeMeta>>) {
        if let Some(io) = self.io && let Some(module) = rt.io.observed.as_mut() {
            module.extend_from(*io);
        }
        rt.host.file_name_log.observations.extend(self.file_log);
        if self.file_name { rt.set_file_name_observed(true); }
        // Shared imports give externs the same function numbers.
        rt.externs_reached.extend(self.externs);
    }
}

/// File state belongs to the command's input. A saved environment can
/// demand the same job from an elaborator with no active source file.
pub(super) struct File {
    module: crate::name::Name,
    module_file: bool,
    in_file: bool,
    text: Arc<str>,
    lines: crate::shared::Shared<Vec<u32>>,
    project_options: crate::shared::Shared<Vec<(String, String)>>,
    kinds: crate::elab::Kinds,
}

impl File {
    fn capture(e: &Elab<NativeMeta>) -> Self {
        Self {
            module: e.module, module_file: e.module_file, in_file: e.in_file,
            text: e.file_text.clone(), lines: e.file_lines.clone(),
            project_options: e.project_options.clone(), kinds: e.k.clone(),
        }
    }

    pub(super) fn install(&self, e: &mut Elab<NativeMeta>) {
        e.module = self.module;
        e.module_file = self.module_file;
        e.in_file = self.in_file;
        e.file_text = self.text.clone();
        e.file_lines = self.lines.clone();
        e.project_options = self.project_options.clone();
    }
}

struct Reader {
    verify: bool,
    released: Receiver<SendObjs>,
    file: Arc<File>,
    source: Option<Source>,
    setup: Option<String>,
    engine: EnvironmentReader,
}

struct Worker {
    release: Sender<SendObjs>,
    thread: CommandWorker<Reader>,
    outstanding: Arc<AtomicUsize>,
}

struct JobCount(Arc<AtomicUsize>);

impl Drop for JobCount {
    fn drop(&mut self) { self.0.fetch_sub(1, Ordering::Relaxed); }
}

/// The owner thread alone can release its runtime's gate.
pub(crate) struct Lane {
    pub(in crate::elab) verify: bool,
    workers: Vec<Worker>,
    pub(super) file: Arc<File>,
    shared_refs: Arc<lean_rt::interp::SharedRefState>,
    owner: std::marker::PhantomData<std::rc::Rc<()>>,
}


/// All roots of one job are walked together so a shared node gets one
/// binding, including when it occurs in both a message and a declaration.
pub(super) struct Version {
    environment: PublishedEnvironment,
    image: env::reader::Image,
    observe: bool,
    initialized_images: Arc<Vec<(usize, Vec<u32>)>>,
}

impl Version {
    pub(super) fn capture<C: Core>(
        rt: &mut lean_rt::interp::Rt<MetaHost<C>>,
        frozen: Ref<'_>,
        roots: &mut env::reader::Roots,
    ) -> Result<Self, String> {
        rt.prepare_shared_refs()?;
        if rt.shared_ref_state().is_some_and(|(state, _)| state.image_count() != rt.host.initialized_images.len()) {
            return Err("import initialization changed after the reader started".into());
        }
        let environment = env::reader::publish_environment(rt, frozen)?;
        let image = env::reader::Image::capture(rt, roots)?;
        Ok(Self { environment, image, observe: rt.io.is_observing_active(),
            initialized_images: Arc::clone(&rt.host.initialized_images) })
    }
    /// Complete admission while the owner still holds the original
    /// command inputs. Nothing can be queued before its roots are guarded.
    pub(super) fn prepare<C: Core>(self, rt: &mut lean_rt::interp::Rt<MetaHost<C>>) -> Result<Prepared, String> {
        rt.prepare_shared_refs()?;
        self.image.register_local_initialized(rt)?;
        let (state, _) = rt.shared_ref_state().expect("owner reader gate");
        let job = state.begin_job().ok_or("command reader retired")?;
        Ok(Prepared(self, job))
    }
}

/// Includes queued work in the owner's wait before an initialized cell
/// can change. A job that has not started still owns its command version.
pub(super) struct Prepared(Version, lean_rt::interp::SharedRefJob);

#[derive(Debug)]
pub(crate) enum Decline {
    Capture(String),
    Retired(String),
    Unexpected(String),
}

impl From<String> for Decline {
    fn from(reason: String) -> Self { Self::Unexpected(reason) }
}

impl From<&'static str> for Decline {
    fn from(reason: &'static str) -> Self { Self::Unexpected(reason.into()) }
}

impl std::fmt::Display for Decline {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Capture(reason) => write!(f, "capture refused: {reason}"),
            Self::Retired(reason) => write!(f, "reader retired: {reason}"),
            Self::Unexpected(reason) => write!(f, "reader failed: {reason}"),
        }
    }
}

/// Every job reports the effects observed while evaluating its version,
/// including jobs whose Lean computation failed.
pub(super) struct Reply<T>(Ticket<(Observations, Result<T, Decline>)>, Sender<SendObjs>);

impl<T> Reply<T> {
    pub(super) fn ready(&mut self) -> bool { self.0.ready() }
    pub(super) fn release(&self) -> Sender<SendObjs> { self.1.clone() }

    /// Read a result without committing the task's observations. A kernel
    /// request inside a later command can precede source-order publication.
    pub(super) fn peek(&mut self) -> Result<&T, String> {
        let (_, result) = lean_rt::interp::wait_for_command(|| self.0.peek()).map_err(Clone::clone)?;
        result.as_ref().map_err(ToString::to_string)
    }

    pub(super) fn wait(self, e: &mut Elab<NativeMeta>) -> Result<(Observations, T), Decline> {
        let mut ticket = self.0;
        let parked = !ticket.ready();
        if parked {
            let mut layer = Meta::<NativeMeta>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.tasks.set_active(false);
        }
        let finished = ticket.wait();
        if parked {
            let mut layer = Meta::<NativeMeta>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.tasks.set_active(true);
        }
        let (observations, result) = finished.map_err(Decline::Unexpected)?;
        Ok((observations, result?))
    }

    pub(super) fn finish(self, e: &mut Elab<NativeMeta>) -> Result<T, Decline> {
        let (observations, result) = self.wait(e)?;
        let mut layer = Meta::<NativeMeta>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
        observations.merge(&mut layer.rt);
        Ok(result)
    }
}

impl Lane {
    pub(crate) fn retired(&self) -> bool { self.shared_refs.retired() }

    pub(crate) fn start(e: &mut Elab<NativeMeta>) -> Result<Self, Decline> {
        Self::pool(e, 1, true)
    }

    pub(crate) fn pool(e: &mut Elab<NativeMeta>, width: usize, verify: bool) -> Result<Self, Decline> {
        assert!(width > 0);
        let runtime = CommandRuntime::capture(e).map_err(Decline::Capture)?;
        let shared_refs = runtime.shared_refs();
        let file = Arc::new(File::capture(e));
        let mut layer = Meta::<NativeMeta>::enter(e).ok_or("no command runtime")?;
        let rt = &mut layer.rt;
        let mut starts = Vec::with_capacity(width);
        for _ in 1..width {
            starts.push(runtime.sibling(rt));
        }
        starts.push(runtime);
        let active = rt.tasks.is_active();
        rt.tasks.set_active(false);
        let started = starts.into_iter().map(|runtime| -> Result<_, Decline> {
            let file = Arc::clone(&file);
            let source = Some(Source::capture(rt).map_err(Decline::Capture)?);
            let setup = rt.host.file_setup.as_ref().map(|(s, _)| s.clone());
            let (release, released) = channel();
            let start = CommandWorker::launch_native(runtime, move || Reader {
                file, source, setup, engine: Default::default(), released, verify,
            })?;
            Ok((start, release))
        }).collect::<Result<Vec<_>, _>>().and_then(|starts| {
            starts.into_iter().map(|(start, release)| {
                Ok(Worker { thread: start.wait()?, outstanding: Arc::default(), release })
            }).collect::<Result<Vec<_>, Decline>>()
        });
        rt.tasks.set_active(active);
        let workers = started?;
        rt.set_shared_refs(Arc::clone(&shared_refs), lean_rt::interp::SharedRefRole::Owner);
        Ok(Self { verify, workers, file, shared_refs, owner: std::marker::PhantomData })
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        input: Prepared,
        work: impl FnOnce(&mut Elab<NativeMeta>, Vec<Obj>) -> Result<T, Decline> + Send + 'static,
    ) -> Result<Reply<T>, Decline> {
        self.submit_then(input, work, |_| {})
    }

    /// Publish the proof value only after the runtime has checked the
    /// job's effects. A caught trap can invalidate even a successful task.
    pub(super) fn submit_then<T: Send + 'static>(
        &self,
        input: Prepared,
        work: impl FnOnce(&mut Elab<NativeMeta>, Vec<Obj>) -> Result<T, Decline> + Send + 'static,
        finish: impl FnOnce(&mut Result<T, Decline>) + Send + 'static,
    ) -> Result<Reply<T>, Decline> {
        let worker = self.workers.iter().min_by_key(|w| w.outstanding.load(Ordering::Relaxed))
            .expect("live command reader");
        worker.outstanding.fetch_add(1, Ordering::Relaxed);
        let count = JobCount(Arc::clone(&worker.outstanding));
        worker.thread.submit(move |reader| {
            let _count = count;
            let (observed, mut result) = reader.run(input, work);
            finish(&mut result);
            (observed, result)
        }).map(|ticket| Reply(ticket, worker.release.clone())).map_err(Decline::Unexpected)
    }
}

impl Drop for Lane {
    fn drop(&mut self) {
        let mut layer = Meta::<NativeMeta>::enter_alone().expect("owner command runtime");
        let active = layer.rt.tasks.is_active();
        layer.rt.tasks.set_active(false);
        self.shared_refs.retire_and_wait();
        self.workers.clear();
        layer.rt.host.proofs = Default::default();
        layer.rt.clear_shared_refs();
        layer.rt.tasks.set_active(active);
    }
}

impl Reader {
    fn run<T>(
        &mut self,
        Prepared(input, job): Prepared,
        work: impl FnOnce(&mut Elab<NativeMeta>, Vec<Obj>) -> Result<T, Decline>,
    ) -> (Observations, Result<T, Decline>) {
        {
            let mut layer = Meta::<NativeMeta>::enter_alone().expect("reader runtime");
            let (state, _) = layer.rt.shared_ref_state().expect("command reader gate");
            if let Some(reason) = state.interruption() {
                return (Observations::default(), Err(Decline::Retired(reason.into())));
            }
            layer.rt.tasks.set_active(true);
        }
        // The small-object free lists are thread-local. Reclaim a finished
        // proof's shared roots in the runtime that allocated them.
        self.released.try_iter().for_each(drop);
        let mut e = Elab::with_kinds(self.engine.enter(input.environment), self.file.kinds.clone());
        self.file.install(&mut e);
        let run = || -> Result<Vec<Obj>, String> {
            let values = {
                let mut layer = Meta::<NativeMeta>::enter(&mut e).ok_or("no command runtime")?;
                if let Some(source) = self.source.take() {
                    source.install(&mut layer.rt)?;
                    if let Some(s) = &self.setup {
                        options::prepare_import(&mut layer.rt, s).map_err(|Trap(t)| t)?;
                    }
                }
                if input.observe { layer.rt.io.start_observing(None); }
                if !Arc::ptr_eq(&input.initialized_images, &layer.rt.host.initialized_images) {
                    return Err("command reader import initialization changed".into());
                }
                input.image.install(&mut layer.rt)?
            };
            Ok(values)
        };
        let mut output = run().map_err(Decline::Unexpected).and_then(|values| {
            work(&mut e, values)
        });
        // A tactic can branch on an immediate kernel verdict (for
        // example, `fail_if_success decide +kernel`). Only the owning
        // runtime has the ordered kernel. Discard the whole attempt,
        // even if Lean caught the error or otherwise returned success.
        if e.m.kernel_missed { job.interrupt("command needs a kernel query"); }
        // A dependent proof may have been awaiting a result that cannot
        // cross runtimes. Invalidate it before waking it. Only the job
        // that interrupted the pool can report the original refusal.
        let refused = matches!(output, Err(Decline::Capture(_))) && job.interrupt("result capture refused");
        let observations = {
            let mut layer = Meta::<NativeMeta>::enter(&mut e).expect("reader runtime");
            // The producer can still own the same trees. A sweep on each
            // side would see the other runtime holding the final reference.
            env::reader::finish(&mut layer.rt);
            Observations::take(&mut layer.rt)
        };
        super::forget_terms::<NativeMeta>();
        {
            let mut layer = Meta::<NativeMeta>::enter(&mut e).expect("reader runtime");
            let rt = &mut layer.rt;
            let mut handles = std::mem::take(&mut rt.host.hs);
            handles.retire_reader_private(rt.host.elab_ref().m.st_ref());
            rt.host.hs = handles;
        }
        if self.verify {
            let layer = Meta::<NativeMeta>::enter(&mut e).expect("reader runtime");
            env::reader::verify(&layer.rt);
        }
        self.engine.release(e.m);
        {
            let mut layer = Meta::<NativeMeta>::enter_alone().expect("reader runtime");
            let (state, _) = layer.rt.shared_ref_state().expect("command reader gate");
            if let Some(reason) = state.interruption() {
                if self.verify { eprintln!("command reader retired: {reason}"); }
                if !refused {
                    output = Err(Decline::Retired(reason.into()));
                }
            }
            job.finish(output.is_ok());
            layer.rt.tasks.set_active(false);
            return (observations, output);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::CommandRuntime;

    #[test]
    fn command_runtime_packet_crosses_threads() {
        fn assert_send<T: Send>() {}
        assert_send::<CommandRuntime>();
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn command_runtimes_share_imports_and_own_their_frontend_cells() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, command_worker::CommandWorker};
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
                fn cells(e: &mut Elab<NativeMeta>) -> Vec<usize> {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                    let rt = &mut layer.rt;
                    super::super::frontend_cells().map(|name| {
                        let f = rt.find_str(name).expect(name);
                        let value = rt.call_objs(f, Vec::new()).unwrap();
                        value.borrow().as_any_ref().expect(name).addr()
                    }).collect()
                }
                let owner_cells = cells(&mut main);
                let runtime = CommandRuntime::capture(&mut main).unwrap();
                let imports = {
                    let layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    layer.rt.host.im.modules().as_ptr() as usize
                };
                let worker = CommandWorker::start_native(runtime, fresh).unwrap();
                let result = worker
                    .submit(move |e| {
                        for ((name, owner), local) in super::super::frontend_cells().zip(owner_cells).zip(cells(e)) {
                            assert_ne!(owner, local, "shared frontend reference {name}");
                        }
                        let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                        assert_eq!(layer.rt.host.im.modules().as_ptr() as usize, imports);
                        super::env::extension_names(&mut layer.rt).unwrap().len()
                    })
                    .unwrap();
                assert_ne!(result.wait().unwrap(), 0);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn a_proof_resumed_from_an_empty_scope_restores_the_lean_command_on_error() {
        use super::{File, Meta, NativeMeta, env};
        use super::super::{COMMAND_POS_REF, lend::Lend, proof_worker};
        use crate::elab::Elab;
        use crate::env::{Env, Store};
        use lean_rt::{interp::Trap, obj::Obj, typed::Erased, view::Nat};

        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut main = Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            let module = main.m.st.names.of("ProofContext");
            main.module = module;
            main.in_file = true;
            main.file_text = "import Lean\n".into();
            main.file_lines.push(12);
            main.project_options.push(("pp.universes".into(), "true".into()));
            let file = File::capture(&main);
            main.m.st.set_checkpoint();
            let mut layer = Meta::<NativeMeta>::enter(&mut main).unwrap();
            let rt = &mut layer.rt;
            super::super::set_source_file(rt, "ProofContext.lean",
                super::super::persistent_source("import Lean\n")).unwrap();
            let frozen = env::freeze_current(rt, module).unwrap();
            env::with_command_context(rt, frozen.borrow(), |_, _| {}, |rt| {
                assert!(!rt.elab().in_file);
                assert_eq!(rt.elab().command_pos, 0);
                drop(lean_rt::calls::set_command_pos(rt, Obj::<Nat>::small(71), Erased)?);
                let result = proof_worker::with_owner_context(rt, &file, frozen.borrow(), &Default::default(), |rt| {
                    let e = rt.elab();
                    assert!(e.in_file);
                    assert_eq!(&*e.file_text, "import Lean\n");
                    assert_eq!(&**e.file_lines, &[0, 12]);
                    assert_eq!(e.project_options.last().unwrap().0, "pp.universes");
                    drop(lean_rt::calls::set_command_pos(rt, Obj::<Nat>::small(12), Erased)?);
                    Err::<(), _>(Trap("proof stopped".into()))
                });
                assert_eq!(result.unwrap_err(), "proof stopped");
                let f = rt.find_str(COMMAND_POS_REF).unwrap();
                let cell = rt.call_objs(f, Vec::new())?;
                assert_eq!(cell.borrow().as_any_ref().unwrap().get_owned().borrow().unbox(), 71);
                assert!(!rt.elab().in_file);
                Ok(())
            }, |_, _| {}).unwrap();
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn refused_result_interrupts_the_reader_before_naming_a_proof_ready() {
        use super::{Decline, Lane, Meta, NativeMeta, Version, env};
        use crate::elab::Elab;
        use crate::env::{Env, Store};
        use lean_rt::obj::Obj;
        use std::sync::Arc;

        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut main = Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            let module = main.m.st.names.of("RefusedResult");
            main.module = module;
            main.m.st.set_checkpoint();
            {
                let mut layer = Meta::<NativeMeta>::enter(&mut main).unwrap();
                super::super::set_source_file(&mut layer.rt, "RefusedResult.lean",
                    super::super::persistent_source("import Lean")).unwrap();
            }
            let lane = Lane::pool(&mut main, 1, true).unwrap();
            // Both inputs are admitted before the first reader can refuse.
            let [first, next] = std::array::from_fn(|_| {
                let mut layer = Meta::<NativeMeta>::enter(&mut main).unwrap();
                let rt = &mut layer.rt;
                let frozen = env::freeze_current(rt, module).unwrap();
                let mut roots = env::reader::Roots::default();
                roots.add(frozen.borrow());
                Version::capture(rt, frozen.borrow(), &mut roots).unwrap().prepare(rt).unwrap()
            });
            let gate = Arc::clone(&lane.shared_refs);
            let result = lane.submit_then(first, |e, values| {
                let mut layer = Meta::<NativeMeta>::enter(e).unwrap();
                let cell = Obj::new_cell(Obj::scalar(0));
                let mut output = env::reader::Roots::default();
                output.add(cell.borrow());
                env::reader::Returned::capture(&mut layer.rt, &output, &values, 0)
                    .map(drop).map_err(Decline::Capture)
            }, move |response| {
                assert!(matches!(response, Err(Decline::Capture(_))));
                assert_eq!(gate.interruption(), Some("result capture refused"));
            }).unwrap();
            let skipped = lane.submit(next, |_, _| Ok(())).unwrap();
            assert!(matches!(result.finish(&mut main), Err(Decline::Capture(_))));
            assert!(matches!(skipped.finish(&mut main), Err(Decline::Retired(_))));
        }).unwrap().join().unwrap();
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
    fn lazy_value_roots_read_natively_and_by_lean_and_cross_to_the_command_worker() {
        std::thread::Builder::new()
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(|| {
                use crate::elab::{Elab, command_worker::CommandWorker};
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
                    // Freezing an imported term keeps its root without decoding
                    // the value. Lean and native code observe the same application.
                    let fresh = lazy_value::make(&mut layer.rt.host, (m, node), lazy_value::DEFINITION);
                    let fresh = fresh.borrow().downcast::<lean_rt::views::Expr>().unwrap().to_owned();
                    let before = layer.rt.host.exts.lazy_values.decoded;
                    let frozen = super::super::info::frozen_term(&mut layer.rt, fresh.clone()).unwrap().erase();
                    assert!(frozen.borrow().same(fresh.borrow().erase()));
                    assert_eq!(layer.rt.host.exts.lazy_values.decoded, before);
                    assert_eq!(handles::case_tag(&mut layer.rt, frozen.borrow()).unwrap(), handles::tags::APP);
                    for (i, term) in [f, a].into_iter().enumerate() {
                        let child = handles::proj(&mut layer.rt, frozen.borrow(), i).unwrap();
                        assert_eq!(handles::to_expr(&mut layer.rt.host, child).unwrap(), term);
                    }
                    // Under a persistent parent, as a value the command worker receives.
                    let parent = lean_rt::obj::Obj::ctor(0, [root.clone(), untouched.clone()], 0);
                    parent.mark_persistent();
                    BranchLeanGraph::capture(&mut layer.rt, &[parent.borrow()], &rustc_hash::FxHashSet::default()).unwrap()
                };
                let runtime = CommandRuntime::capture(&mut main).unwrap();
                let worker = CommandWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot))).unwrap();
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
                    .wait()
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
                use crate::elab::{Elab, command_worker::CommandWorker};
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
                let runtime = CommandRuntime::capture(&mut main).unwrap();
                let worker =
                    CommandWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot)))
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
                    .wait()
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
                use crate::elab::{Elab, command_worker::CommandWorker};
                use crate::meta::Meta as NativeMeta;
                use crate::name::Name;

                let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
                super::super::set_imports(&["Lean".into()]);
                let mut main = Elab::new(crate::load(&snapshot));
                let states = {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                    super::env::BranchExtensionStates::capture(&mut layer.rt).unwrap()
                };
                let runtime = CommandRuntime::capture(&mut main).unwrap();
                let worker = CommandWorker::start_native(runtime, move || Elab::new(crate::load(&snapshot))).unwrap();
                worker.submit(move |e| {
                    let mut layer = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                    states.install(&mut layer.rt).unwrap();
                    let environment = super::env::environment(&mut layer.rt, Name::ANON).unwrap();
                    assert!(environment.ref_handle().field(2).task_result_owned().is_some());
                }).unwrap().wait().unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
