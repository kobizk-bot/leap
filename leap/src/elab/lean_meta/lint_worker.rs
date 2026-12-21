//! A reader for the frontend's asynchronous command linters.
//!
//! The input is published at the command boundary. Dispatch follows the
//! kernel receipt, since a refusal contributes to the input message log.
//! The command thread owns the module syntax and code-quality log. Results
//! are appended in source order before an in-place or module linter runs.
#![forbid(unsafe_code)]
use super::{Elab, Lane, Meta, MetaHost, PendingCommandLint, command_runtime, env, info, options};
use crate::elab::{
    command_state::PublishedCommand, log::{MessageLog, RenderedLog},
    lean_meta::{LeanMessageLog, LeanSnapshotTasks},
};
use crate::meta::Meta as Native;
use lean_rt::containers::SendObjs;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{Any, Obj};
use lean_rt::view::{Array, StRef};

type Runtime = Rt<MetaHost<Native>>;
type Result<T> = std::result::Result<T, String>;
type Cell = Obj<StRef<Any>>;

pub(crate) use command_runtime::Decline;

/// The worker needs the current message log and the snapshot tasks before
/// the linter adds its own tasks. A pending kernel failure stays with the
/// owner, whose declaration slots determine where its messages go.
#[derive(Clone, Copy)]
pub(super) struct LogRoots {
    messages: Option<usize>,
    tasks: Option<usize>,
    reported_errors: bool,
}

impl LogRoots {
    pub(super) fn capture(log: &MessageLog, roots: &mut env::reader::Roots) -> Result<Self> {
        if log.len() != 0 || !log.pending_kernel_markers.is_empty() || !log.suppressed_kernel_refusals.is_empty() {
            return Err("diagnostic input needs the command runtime".into());
        }
        Ok(Self {
            messages: log.lean.as_ref().map(|l| roots.add(l.0.borrow().erase())),
            tasks: log.snapshot_tasks.as_ref().map(|t| roots.tasks(t.0.borrow())).transpose()?,
            reported_errors: log.reported_errors,
        })
    }

    /// A proof task inherits reported errors and the Lean log from its
    /// header. Native diagnostics and older tasks stay with their owner.
    pub(super) fn proof_parent(log: &MessageLog, roots: &mut env::reader::Roots) -> Self {
        Self {
            messages: log.lean.as_ref().map(|l| roots.add(l.0.borrow().erase())),
            tasks: None,
            reported_errors: log.has_errors(),
        }
    }

    pub(super) fn proof_output(log: &MessageLog, roots: &mut env::reader::Roots) -> Result<Self> {
        Ok(Self {
            messages: None,
            tasks: log.snapshot_tasks.as_ref().map(|t| roots.tasks(t.0.borrow())).transpose()?,
            reported_errors: log.reported_errors,
        })
    }

    pub(super) fn read(self, values: &[Obj]) -> Result<MessageLog> {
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
    version: command_runtime::Version,
    command: PublishedCommand,
    options: options::PublishedOptions,
    info: info::InfoRoots,
    frozen: usize,
    messages: LogRoots,
    task_logs: Vec<(usize, LogRoots)>,
}

impl Input {
    pub(crate) fn capture(e: &mut Elab<Native>, lint: &PendingCommandLint) -> Result<Self> {
        let Some(command) = lint.command.publish() else {
            return Err("pending realization diagnostics".into());
        };
        let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
        let rt = &mut layer.rt;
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
        let version = command_runtime::Version::capture(rt, lint.frozen_env.borrow(), &mut roots)?;
        Ok(Self { version, command, options, info, frozen, messages, task_logs })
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
    result: command_runtime::Reply<Output>,
}

impl Reply {
    pub(crate) fn ready(&mut self) -> bool { self.result.ready() }

    pub(crate) fn finish(self, e: &mut Elab<Native>) -> std::result::Result<RenderedLog, Decline> {
        let output = self.result.finish(e)?;
        let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
        let rt = &mut layer.rt;
        let commands = cell(rt, 0).map_err(Decline::Unexpected)?;
        let quality = cell(rt, 2).map_err(Decline::Unexpected)?;
        let owner = rt.tasks.owner_id();
        append(rt, &commands, std::iter::once(self.info.stx.erase())).map_err(Decline::Unexpected)?;
        append(rt, &quality, output.quality.as_slice().iter().map(|v| Obj::completed_task(v.clone(), owner))).map_err(Decline::Unexpected)?;
        Ok(output.log)
    }
}

impl Input {
    pub(crate) fn submit(self, e: &mut Elab<Native>, lane: &Lane, pending: PendingCommandLint) -> std::result::Result<Reply, Decline> {
        let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Decline::Unexpected("no command runtime".into()))?;
        let info = pending.info;
        let frame = pending.frame;
        let input = self.version.prepare(&mut layer.rt).map_err(Decline::Capture)?;
        let result = lane.submit(input, move |e, values| {
            (|| -> Result<Output> {
            let task_logs = self.task_logs.into_iter().map(|(lean_before, log)| {
                Ok(crate::elab::TaskLog { lean_before, log: log.read(&values)? })
            }).collect::<Result<_>>()?;
            let pending = PendingCommandLint {
                command: self.command.into_local(),
                frozen_env: values[self.frozen].clone(),
                info: self.info.read(&values)?,
                frame,
                saved_options: self.options.install(),
                messages: self.messages.read(&values)?,
                task_logs,
                decl_kernel: Default::default(),
            };
            drop(values);
            let (log, extra) = e.run_deferred_lint(pending, vec![], false).map_err(|x| e.failure_text(x))?;
            Output::finish(e, log, extra)
            })().map_err(Decline::Unexpected)
        })?;
        Ok(Reply { info, result })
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
