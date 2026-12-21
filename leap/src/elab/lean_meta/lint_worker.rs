//! A reader for the frontend's asynchronous command linters.
//!
//! The input is published at the command boundary. Dispatch follows the
//! kernel receipt, since a refusal contributes to the input message log.
//! The command thread owns the module syntax and code-quality log. Results
//! are appended in source order before an in-place or module linter runs.
#![forbid(unsafe_code)]
use super::{CommandRuntime, Elab, LintFrame, Meta, MetaHost, PendingCommandLint, env, info, options};
use super::command_runtime::{Observations, Source};
use crate::elab::{
    command_state::PublishedCommand, command_worker::CommandWorker, log::{MessageLog, RenderedLog},
    lean_meta::{LeanMessageLog, LeanSnapshotTasks},
};
use crate::meta::{Meta as Native, realize::{EnvironmentReader, PublishedEnvironment}};
use crate::name::Name;
use lean_rt::containers::SendObjs;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{Any, Obj};
use lean_rt::view::{Array, StRef};
use std::sync::Arc;
use crate::elab::command_worker::Ticket;

type Runtime = Rt<MetaHost<Native>>;
type Result<T> = std::result::Result<T, String>;
type Cell = Obj<StRef<Any>>;

#[derive(Debug)]
pub(crate) enum Decline {
    Capture(String),
    Retired(String),
    Unexpected(String),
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


struct File {
    module: Name,
    module_file: bool,
    source: Option<Source>,
    text: Arc<str>,
    lines: Vec<u32>,
    project_options: Vec<(String, String)>,
    setup: Option<String>,
    kinds: crate::elab::Kinds,
}

struct Reader {
    file: File,
    engine: EnvironmentReader,
}

pub(crate) struct Lane {
    worker: Option<CommandWorker<Reader>>,
    shared_refs: Arc<lean_rt::interp::SharedRefState>,
}

/// The worker needs the current message log and the snapshot tasks before
/// the linter adds its own tasks. A pending kernel failure stays with the
/// owner, whose declaration slots determine where its messages go.
struct LogRoots {
    messages: Option<usize>,
    tasks: Option<usize>,
    reported_errors: bool,
}

impl LogRoots {
    fn capture(log: &MessageLog, roots: &mut env::reader::Roots) -> Result<Self> {
        if log.len() != 0 || !log.pending_kernel_markers.is_empty() || !log.suppressed_kernel_refusals.is_empty() {
            return Err("diagnostic input needs the command runtime".into());
        }
        Ok(Self {
            messages: log.lean.as_ref().map(|l| roots.add(l.0.borrow().erase())),
            tasks: log.snapshot_tasks.as_ref().map(|t| roots.tasks(t.0.borrow())).transpose()?,
            reported_errors: log.reported_errors,
        })
    }

    fn read(self, values: &[Obj]) -> Result<MessageLog> {
        let mut log = MessageLog::default();
        if let Some(i) = self.messages {
            log.lean = Some(LeanMessageLog(values[i].clone().downcast()?));
        }
        if let Some(i) = self.tasks {
            log.snapshot_tasks = Some(LeanSnapshotTasks(values[i].clone().downcast()?));
        }
        log.reported_errors = self.reported_errors;
        Ok(log)
    }
}

pub(crate) struct Input {
    environment: PublishedEnvironment,
    command: PublishedCommand,
    options: options::PublishedOptions,
    image: env::reader::Image,
    initialized_images: Arc<Vec<(usize, Vec<u32>)>>,
    info: info::InfoRoots,
    frozen: usize,
    messages: LogRoots,
    task_logs: Vec<(usize, LogRoots)>,
    observe: bool,
}

impl Input {
    pub(crate) fn capture(e: &mut Elab<Native>, lint: &PendingCommandLint) -> Result<Self> {
        let Some(command) = lint.command.publish() else {
            return Err("pending realization diagnostics".into());
        };
        let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
        let rt = &mut layer.rt;
        if rt.shared_refs_retired() { return Err("initialized references changed".into()); }
        if rt.shared_ref_state().is_some_and(|(state, _)| state.image_count() != rt.host.initialized_images.len()) {
            return Err("import initialization changed after the reader started".into());
        }
        if super::has_stateful_linters(rt) {
            return Err("stateful linters need the preceding command".into());
        }
        let mut roots = env::reader::Roots::default();
        let frozen = roots.add(lint.frozen_env.borrow());
        let info = lint.info.roots(&mut roots);
        let messages = LogRoots::capture(&lint.messages, &mut roots)?;
        let task_logs = lint.task_logs.iter().map(|t| {
            Ok((t.lean_before, LogRoots::capture(&t.log, &mut roots)?))
        }).collect::<Result<_>>()?;
        let options = lint.saved_options.publish(rt).map_err(|Trap(t)| t)?;
        let environment = env::reader::publish_environment(rt, lint.frozen_env.borrow())?;
        let image = env::reader::Image::capture(rt, &roots)?;
        let initialized_images = Arc::clone(&rt.host.initialized_images);
        let observe = rt.io.is_observing_active();
        Ok(Self { environment, command, options, image, initialized_images, info, frozen, messages, task_logs, observe })
    }
}

fn cell(rt: &mut Runtime, i: usize) -> Result<Cell> {
    let name = super::FRONTEND_LINTER_REFS[i];
    let f = rt.find_str(name).ok_or_else(|| format!("unknown frontend reference {name}"))?;
    let value = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
    Ok(value.borrow().as_any_ref().ok_or_else(|| format!("bad frontend reference {name}"))?.to_owned())
}

fn append(rt: &mut Runtime, cell: &Cell, values: impl Iterator<Item=Obj>) -> Result<()> {
    cell.borrow().modify(rt, |array| {
        let array = array.downcast::<Array<Any>>().expect("frontend array");
        (values.fold(array, |a, v| a.push(v)).erase(), ())
    }).map_err(|Trap(t)| t)
}

struct Output {
    log: RenderedLog,
    quality: SendObjs,
}

impl Output {
    fn finish(e: &mut Elab<Native>, messages: MessageLog, mut extra: Vec<String>) -> Result<Self> {
        let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
        let rt = &mut layer.rt;
        let empty = || Obj::<Array<Any>>::empty().erase();
        cell(rt, 0)?.borrow().swap(rt, empty()).map_err(|Trap(t)| t)?;
        let tasks = cell(rt, 2)?.borrow().swap(rt, empty()).map_err(|Trap(t)| t)?;
        let mut entries = Vec::new();
        for t in tasks.borrow().as_array().expect("code quality tasks").iter() {
            // A failed snapshot can leave its promise without a producer.
            // Keep the command's diagnostics and any completed entries, but
            // never wait for the missing result in a failed module.
            let value = if extra.is_empty() {
                lean_rt::calls::task_get(rt, lean_rt::typed::Erased, t.to_owned()).map(Some)
            } else {
                lean_rt::tasks::try_result(t).map(|v| v.map(|value| value.to_owned()))
            };
            match value {
                Ok(Some(value)) => entries.push(value),
                Ok(None) => {}
                Err(Trap(t)) => extra.push(format!("code quality task: {t}")),
            }
        }
        let quality = SendObjs::try_new(entries).map_err(str::to_owned)?;
        Ok(Self { log: Elab::<Native>::render_log(messages, extra), quality })
    }
}

pub(crate) struct Reply {
    // The last release returns the info tree cells to the allocator that
    // created them. Reader threads only borrow these immutable subtrees.
    info: info::CommandInfo,
    result: Ticket<(Observations, std::result::Result<Output, Decline>)>,
}

impl Reply {
    pub(crate) fn ready(&mut self) -> bool { self.result.ready() }

    pub(crate) fn finish(self, e: &mut Elab<Native>) -> std::result::Result<RenderedLog, Decline> {
        let mut result = self.result;
        let parked = !result.ready();
        if parked {
            let mut layer = Meta::<Native>::enter(e)
                .ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.tasks.set_active(false);
        }
        let finished = result.wait();
        if parked {
            let mut layer = Meta::<Native>::enter(e)
                .ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.tasks.set_active(true);
        }
        let (observations, output) = finished.map_err(Decline::Unexpected)?;
        let output = output?;
        let mut layer = Meta::<Native>::enter(e)
            .ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
        let rt = &mut layer.rt;
        observations.merge(rt);
        let commands = cell(rt, 0).map_err(Decline::Unexpected)?;
        let quality = cell(rt, 2).map_err(Decline::Unexpected)?;
        let owner = rt.tasks.owner_id();
        append(rt, &commands, std::iter::once(self.info.stx.erase())).map_err(Decline::Unexpected)?;
        append(rt, &quality, output.quality.as_slice().iter().map(|v| Obj::completed_task(v.clone(), owner)))
            .map_err(Decline::Unexpected)?;
        Ok(output.log)
    }
}

impl Lane {
    pub(crate) fn retired(&self) -> bool { self.shared_refs.retired() }

    pub(crate) fn start(e: &mut Elab<Native>) -> std::result::Result<Self, Decline> {
        let runtime = CommandRuntime::capture(e).map_err(Decline::Capture)?;
        let (source, setup) = {
            let layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            (Source::capture(&layer.rt).map_err(Decline::Capture)?, layer.rt.host.file_setup.as_ref().map(|(s, _)| s.clone()))
        };
        let file = File {
            module: e.module, module_file: e.module_file,
            source: Some(source), text: e.file_text.clone(), lines: e.file_lines.clone(),
            project_options: e.project_options.clone(), setup, kinds: e.k.clone(),
        };
        {
            let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.tasks.set_active(false);
        }
        let shared_refs = runtime.shared_refs();
        let started = CommandWorker::start_native(runtime, move || Reader {
            file, engine: Default::default(),
        });
        {
            let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.tasks.set_active(true);
        }
        let started = started.map_err(Decline::Unexpected)?;
        {
            let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            layer.rt.set_shared_refs(Arc::clone(&shared_refs), lean_rt::interp::SharedRefRole::Owner);
        }
        Ok(Self { worker: Some(started), shared_refs })
    }

    pub(crate) fn submit(&self, e: &mut Elab<Native>, input: Input, pending: PendingCommandLint) -> std::result::Result<Reply, Decline> {
        {
            let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
            input.image.register_local_initialized(&mut layer.rt).map_err(Decline::Capture)?;
        }
        let info = pending.info;
        let frame = pending.frame;
        let result = self.worker.as_ref().expect("live reader").submit(move |reader| reader.run(input, frame))
            .map_err(Decline::Unexpected)?;
        Ok(Reply { info, result })
    }
}

impl Drop for Lane {
    fn drop(&mut self) {
        let mut layer = Meta::<Native>::enter_alone().expect("owner command runtime");
        let active = layer.rt.tasks.is_active();
        layer.rt.tasks.set_active(false);
        self.shared_refs.retire_and_wait();
        drop(self.worker.take());
        layer.rt.clear_shared_refs();
        layer.rt.tasks.set_active(active);
    }
}

impl Reader {
    fn run(&mut self, input: Input, frame: LintFrame) -> (Observations, std::result::Result<Output, Decline>) {
        let job = {
            let mut layer = Meta::<Native>::enter_alone().expect("reader runtime");
            layer.rt.tasks.set_active(true);
            let (state, _) = layer.rt.shared_ref_state().expect("command reader gate");
            let Some(job) = state.begin_job() else {
                layer.rt.tasks.set_active(false);
                return (Observations::default(), Err(Decline::Retired("command reader retired".into())));
            };
            job
        };
        let mut e = Elab::with_kinds(self.engine.enter(input.environment), self.file.kinds.clone());
        let f = &mut self.file;
        e.module = f.module;
        e.module_file = f.module_file;
        e.in_file = true;
        e.file_text = f.text.clone();
        std::mem::swap(&mut e.file_lines, &mut f.lines);
        std::mem::swap(&mut e.project_options, &mut f.project_options);
        let run = || -> Result<Output> {
            {
                let layer = Meta::<Native>::enter(&mut e).ok_or("no command runtime")?;
                if layer.rt.shared_refs_retired() { return Err("initialized references changed".into()); }
            }
            let values = {
                let mut layer = Meta::<Native>::enter(&mut e).ok_or("no command runtime")?;
                if let Some(source) = f.source.take() {
                    source.install(&mut layer.rt)?;
                    if let Some(s) = &f.setup {
                        options::prepare_import(&mut layer.rt, s).map_err(|Trap(t)| t)?;
                    }
                }
                if input.observe { layer.rt.io.start_observing(None); }
                if !Arc::ptr_eq(&input.initialized_images, &layer.rt.host.initialized_images) {
                    return Err("command reader import initialization changed".into());
                }
                input.image.install(&mut layer.rt)?
            };
            let task_logs = input.task_logs.into_iter().map(|(lean_before, log)| {
                Ok(crate::elab::TaskLog { lean_before, log: log.read(&values)? })
            }).collect::<Result<_>>()?;
            let pending = PendingCommandLint {
                command: input.command.into_local(),
                frozen_env: values[input.frozen].clone(),
                info: input.info.read(&values)?,
                frame,
                saved_options: input.options.install(),
                messages: input.messages.read(&values)?,
                task_logs,
                decl_kernel: Default::default(),
            };
            drop(values);
            let (log, extra) = e.run_deferred_lint(pending, vec![], false).map_err(|x| e.failure_text(x))?;
            Output::finish(&mut e, log, extra)
        };
        let mut output = run();
        let observations = {
            let mut layer = Meta::<Native>::enter(&mut e).expect("reader runtime");
            // The producer can still own the same trees. A sweep on each
            // side would see the other runtime holding the final reference.
            env::reader::finish(&mut layer.rt);
            Observations::take(&mut layer.rt)
        };
        std::mem::swap(&mut e.file_lines, &mut f.lines);
        std::mem::swap(&mut e.project_options, &mut f.project_options);
        super::forget_terms::<Native>();
        if std::env::var("LEAP_TEST_LINT_MODE").as_deref() == Ok("worker") {
            let layer = Meta::<Native>::enter(&mut e).expect("reader runtime");
            env::reader::verify(&layer.rt);
        }
        self.engine.release(e.m);
        {
            let mut layer = Meta::<Native>::enter_alone().expect("reader runtime");
            let (state, _) = layer.rt.shared_ref_state().expect("command reader gate");
            let retired = state.retired();
            if retired { output = Err("initialized references changed during the reader job".into()); }
            let output = output.map_err(|reason| {
                if retired { Decline::Retired(reason) } else { Decline::Unexpected(reason) }
            });
            job.finish(output.is_ok());
            layer.rt.tasks.set_active(false);
            return (observations, output);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn failed_snapshot_preserves_messages_and_completed_quality_tasks() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::env::{Env, Store};
            use crate::info::Info;
            super::super::set_imports(&["Lean".into()]);
            let mut e = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            let unresolved = {
                let mut layer = Meta::<Native>::enter(&mut e).unwrap();
                let rt = &mut layer.rt;
                let promise = lean_rt::tasks::new_promise(rt);
                let quality = cell(rt, 2).unwrap();
                let done = Obj::completed_task(Obj::<Array<Any>>::empty().erase(), rt.tasks.owner_id());
                append(rt, &quality, [promise.borrow().task().to_owned(), done].into_iter()).unwrap();
                promise
            };
            e.log_parse_error(0, None, "earlier error".to_owned()).unwrap();
            let (messages, extra, ()) = e.finish_command_log(|_| ());
            assert!(extra.is_empty());
            e.reserve_deferred_messages();
            let output = Output::finish(&mut e, messages, vec!["failed snapshot".into()]).unwrap();
            assert!(!unresolved.borrow().is_resolved());
            assert_eq!(output.quality.as_slice().len(), 1);
            let errors = e.record_deferred_command_messages(output.log);
            assert!(errors.first().is_some_and(|s| s.contains("earlier error")));
            assert_eq!(errors.last().unwrap(), "failed snapshot");
            assert!(e.take_module_messages().iter().any(|s| s.contains("earlier error")));
        }).unwrap().join().unwrap();
    }
}
