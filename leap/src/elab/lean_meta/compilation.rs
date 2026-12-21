//! The compiler consumes the environment of the declaration group. Its
//! checked extension writes and snapshot tasks belong to that command.
//! Its final checks and diagnostics run after the reply, in the same scope.
#![forbid(unsafe_code)]
use super::{COMPILER_CELLS, Elab, Meta, MetaHost, command_runtime, env, frame, lend::Lend, lint_worker::LogRoots, options};
use crate::core::Core;
use crate::elab::{command_state::PublishedCommand, hygiene};
use crate::meta::Meta as Native;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{Any, Obj};
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Nat, Prod, StRef};
use lean_rt::views::{FrameSpec, Name, Syntax, TreeImpl, TreeImplView};

type Runtime<C> = Rt<MetaHost<C>>;
type Result<T> = std::result::Result<T, String>;

/// A command frame keeps its quotation scope and name generator. Its
/// metavariable checkpoint belongs to the runtime executing it, including
/// when a reader yields the command back to the owner.
fn enter_frame<C: Core>(rt: &mut Runtime<C>, spec: Obj<FrameSpec>) -> lean_rt::interp::R<Obj<FrameSpec>> {
    let mut frame = spec.into_mut();
    frame.set_mctx(super::state::initial(rt, &[])?);
    Ok(frame.into_obj())
}

type Caches = TreeImpl<Name, Any>;
type History = Prod<Name, Caches>;

/// The occurrence count affects the name generator even for ordinary
/// definitions. Only realization groups read earlier closed-term caches,
/// and those always compile on the owner (see `compile_groups`). A reader
/// accumulates just this batch's entries in an empty map.
struct Cells<T> {
    history: T,
    counts: T,
}

fn cell<C: Core>(rt: &mut Runtime<C>, name: &str) -> Result<Obj<StRef<Any>>> {
    let f = rt.find_str(name).ok_or_else(|| format!("unknown compiler reference {name}"))?;
    let value = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
    Ok(value.borrow().as_any_ref().ok_or_else(|| format!("bad compiler reference {name}"))?.to_owned())
}

impl Cells<Obj> {
    fn current<C: Core>(rt: &mut Runtime<C>) -> Result<Self> {
        let [history, counts] = COMPILER_CELLS;
        Ok(Self {
            history: cell(rt, history)?.borrow().get_owned(),
            counts: cell(rt, counts)?.borrow().get_owned(),
        })
    }

    fn install<C: Core>(self, rt: &mut Runtime<C>) -> Result<()> {
        for (name, value) in COMPILER_CELLS.into_iter().zip([self.history, self.counts]) {
            cell(rt, name)?.borrow().swap(rt, value).map_err(|Trap(t)| t)?;
        }
        Ok(())
    }

    fn publish(&self, roots: &mut env::reader::Roots) -> Cells<usize> {
        Cells { history: roots.add(self.history.borrow()), counts: roots.add(self.counts.borrow()) }
    }
}

impl Cells<usize> {
    fn merge(self, rt: &mut Runtime<Native>, previous: Obj, values: &[Obj]) -> Result<Cells<Obj>> {
        let delta = values[self.history].borrow().downcast::<History>()?;
        let old = previous.borrow().downcast::<History>()?;
        // The returned caches can contain declaration-local expression
        // handles. Promote only the additions, before extending the history.
        super::handles::make_lasting(&mut rt.host, delta.erase(), lean_rt::obj::Ref::scalar(0))
            .map_err(|Trap(t)| t)?;
        let history = if matches!(delta.snd().view(), TreeImplView::Leaf) {
            previous
        } else if !old.fst().eq(delta.fst()) {
            delta.to_owned().erase()
        } else {
            let mut map = old.snd().to_owned();
            let mut work = vec![delta.snd()];
            while let Some(node) = work.pop() {
                if let TreeImplView::Inner(entry) = node.view() {
                    map = lean_rt::calls::insert_realization_context(rt, Erased, map,
                        entry.k().to_owned(), entry.v().to_owned()).map_err(|Trap(t)| t)?;
                    work.extend([entry.l(), entry.r()]);
                }
            }
            Obj::pair(old.fst().to_owned(), map).erase()
        };
        Ok(Cells { history, counts: values[self.counts].clone() })
    }
}

struct Input {
    command: PublishedCommand,
    spec: usize,
    frozen: usize,
    opts: crate::meta::Opts,
    options: options::PublishedOptions,
    action: usize,
    counts: usize,
    messages: LogRoots,
    position: u32,
    scope: u64,
    quotation: hygiene::SavedQuotScope,
}

/// A compiler exception can commit records and log a diagnostic. Report it
/// to the enclosing declaration only after installing those effects.
#[derive(Default)]
pub(super) struct Status {
    threw: bool,
}

impl Status {
    fn run<C: Core>(
        &mut self, rt: &mut Runtime<C>, spec: Obj<FrameSpec>, action: &Obj,
    ) -> lean_rt::interp::R<Obj<IoResult<super::CommandOut>>> {
        let result = lean_rt::calls::run_compile_command(rt, spec, action.clone(), Erased)?;
        let Some(pair) = result.borrow().ok() else { return Ok(result.rethrow()); };
        self.threw = pair.fst().unbox() != 0;
        Ok(Obj::<IoResult<super::CommandOut>>::ok(pair.snd().to_owned()))
    }

    pub(super) fn finish<C: Core>(self, e: &mut Elab<C>) -> crate::meta::R<()> {
        if self.threw {
            e.publish_command_entries();
            e.retain_meta_traces()?;
            return Err(crate::meta::Ex::abort());
        }
        Ok(())
    }
}

struct Output {
    status: Status,
    values: env::reader::Returned,
    changes: env::CheckedChanges,
    cells: Cells<usize>,
    tasks: Option<usize>,
    had_err_or_sorry: bool,
}

pub(crate) struct Pending {
    before: env::State,
    base: env::ExtensionStates,
    cells: Cells<Obj>,
    inputs: Vec<env::State>,
    result: command_runtime::Reply<Output>,
    spec: Obj<FrameSpec>,
    action: Obj,
    verify: bool,
}

impl Input {
    fn capture<C: Core>(
        rt: &mut Runtime<C>, spec: &Obj<FrameSpec>, action: &Obj, cells: &Cells<Obj>,
    ) -> std::result::Result<(Self, command_runtime::Prepared, Vec<env::State>), command_runtime::Decline> {
        use command_runtime::Decline;
        let opts = *rt.elab().m.opts();
        let options = options::SavedOptions::capture().publish(rt).map_err(|Trap(t)| t)?;
        let command = rt.elab().command.publish().ok_or_else(|| Decline::Capture("pending realization diagnostics".into()))?;
        let module = rt.elab().module;
        let frozen = env::freeze_current(rt, module).map_err(|Trap(t)| t)?;
        let mut frame = spec.clone().into_mut();
        frame.set_env(frozen.clone());
        let mut roots = env::reader::Roots::default();
        let spec = roots.add(frame.into_obj().borrow().erase());
        let action = roots.add(action.borrow());
        let messages = LogRoots::capture(&rt.elab().messages, &mut roots).map_err(Decline::Capture)?;
        let counts = roots.add(cells.counts.borrow());
        let position = rt.elab().command_pos;
        let scope = rt.elab().command_scope;
        let quotation = hygiene::save_quot_scope();
        let environment = roots.add(frozen.borrow());
        let version = command_runtime::Version::capture(rt, frozen.borrow(), &mut roots)
            .and_then(|v| v.prepare(rt)).map_err(Decline::Capture)?;
        Ok((Self { command, spec, frozen: environment, opts, options, action, counts, messages, position, scope, quotation },
            version, roots.into_values()))
    }

    fn run(self, e: &mut Elab<Native>, values: Vec<Obj>) -> std::result::Result<Output, command_runtime::Decline> {
        let spec = values[self.spec].clone().downcast::<FrameSpec>()?;
        let action = values[self.action].clone();
        e.command = self.command.into_local();
        e.command_pos = self.position;
        e.command_scope = self.scope;
        e.messages = self.messages.read(&values)?;
        e.m.opts = self.opts;
        let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
        let rt = &mut layer.rt;
        let position = Obj::<Nat>::small(self.position as usize);
        drop(lean_rt::calls::set_command_pos(rt, position, Erased).map_err(|Trap(t)| t)?);
        let saved_cells = Cells::current(rt)?;
        let run = || -> std::result::Result<Output, command_runtime::Decline> {
            Cells {
                history: Obj::pair(Obj::<Name>::anonymous_impl(), Obj::<Caches>::leaf()).erase(),
                counts: values[self.counts].clone(),
            }.install(rt)?;
            env::with_reader_context(rt, values[self.frozen].borrow(), |rt| {
                Ok(hygiene::with_quot_scope(self.quotation, || self.options.install().with(|| {
                    compile(rt, spec, action, &values, self.frozen)
                })))
            }).map_err(|Trap(t)| command_runtime::Decline::Unexpected(t))?
        };
        let result = run();
        saved_cells.install(rt)?;
        result
    }
}

fn compile(
    rt: &mut Runtime<Native>, spec: Obj<FrameSpec>, action: Obj, inputs: &[Obj], frozen: usize,
) -> std::result::Result<Output, command_runtime::Decline> {
    use command_runtime::Decline;
    let mut meta = Meta::<Native>::enter(rt.elab()).ok_or("no compiler runtime")?;
    let mut roots = env::reader::Roots::default();
    let effects = |e: &Elab<Native>| {
        (e.effects.consts.len(), e.effects.entries.len(), e.command.realized_consts.len(),
            e.m.env().len(), e.info.trees.len(), e.info.lazy.len(), e.effects.parser.len(), e.realized_undo.len())
    };
    let before = effects(meta.rt.elab());
    let mut status = Status::default();
    let changes = meta.run_lean_command_impl(
        |rt| enter_frame(rt, spec),
        |rt, spec| status.run(rt, spec, &action),
        |rt, before, after, _| {
            env::CheckedChanges::capture(rt, before.ref_handle(), after, &mut roots).map_err(|Trap(t)| t)
        },
    )?.ok_or("compileDecls: unsupported syntax")?;
    let rt = &mut meta.rt;
    // A compiler plugin may demand a realization or add declarations.
    // These have their own journal and kernel work on the owner.
    if effects(rt.elab()) != before {
        return Err(Decline::Capture("compiler changed the elaborator state".into()));
    }
    let cells = Cells::current(rt)?.publish(&mut roots);
    // The isolated log includes the parent command's reported messages.
    // Finish the task here, just as on the owner. Only its new snapshot
    // and children cross back, never the parent's native log entries.
    let e = rt.elab();
    let mut task = std::mem::take(&mut e.messages);
    if !task.pending_kernel_markers.is_empty() || !task.suppressed_kernel_refusals.is_empty() {
        return Err(Decline::Capture("compiler messages need the kernel".into()));
    }
    e.record_task_status(&mut task);
    e.append_native_snapshot_task(task, None).map_err(|x| e.failure_text(x))?;
    let had_err_or_sorry = e.task_had_err_or_sorry;
    let tasks = e.messages.snapshot_tasks.as_ref().filter(|t| !t.is_empty())
        .map(|t| roots.tasks(t.0.borrow())).transpose().map_err(Decline::Capture)?;
    let values = env::reader::Returned::capture(rt, &roots, inputs, frozen).map_err(Decline::Capture)?;
    Ok(Output { status, changes, cells, tasks, had_err_or_sorry, values })
}

impl Pending {
    pub(crate) fn finish(self, e: &mut Elab<Native>) -> crate::meta::R<()> {
        use crate::meta::Ex;
        let release = self.result.release();
        // An earlier linter may have run a realization on the owner.
        // Commit the reader's observations only with its compiler writes.
        let result = self.result.wait(e).and_then(|(observations, output)| {
            let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
            let rt = &mut layer.rt;
            let current = Cells::current(rt)?;
            if !self.cells.history.borrow().same(current.history.borrow())
                || !self.cells.counts.borrow().same(current.counts.borrow())
                || !output.changes.applies_to(rt, &self.base)
            {
                return Err(command_runtime::Decline::Capture("compiler inputs changed".into()));
            }
            observations.merge(rt);
            Ok(output)
        });
        let output = match result {
            Ok(output) => output,
            Err(reason) => {
                if self.verify { eprintln!("compiler owner: {reason}"); }
                let mut status = Status::default();
                e.with_exporting(false, |e| e.with_scopes_restored(|e| e.in_task_log(|e| {
                    let mut meta = Meta::<Native>::enter(e).ok_or("no command runtime")
                        .map_err(crate::meta::Ex::error)?;
                    let records = meta.run_lean_command_impl(
                        |rt| enter_frame(rt, self.spec),
                        |rt, spec| status.run(rt, spec, &self.action),
                        |rt, before, after, parser| super::take_up_environment(rt, before, after, Some(parser)),
                    ).map_err(crate::meta::Ex::error)?.ok_or("compileDecls: unsupported syntax")
                        .map_err(crate::meta::Ex::error)?;
                    drop(meta);
                    e.take_records(records)
                })))?;
                if self.verify && let command_runtime::Decline::Unexpected(reason) = reason {
                    return Err(Ex::error(format!("compiler reader failed: {reason}")));
                }
                return status.finish(e);
            }
        };
        let mut layer = Meta::<Native>::enter(e).ok_or_else(|| Ex::error("no command runtime"))?;
        let rt = &mut layer.rt;
        let (values, shared) = output.values.install(rt, &self.inputs).map_err(Ex::error)?;
        let tasks = output.tasks.map(|i| values[i].clone().downcast().map(super::LeanSnapshotTasks))
            .transpose().map_err(Ex::error)?;
        let cells = output.cells.merge(rt, self.cells.history, &values).map_err(Ex::error)?;
        let after = output.changes.apply(rt, &self.before, &values).map_err(|Trap(t)| Ex::error(t))?;
        let records = super::take_up_environment(rt, &self.before, after.ref_handle(), None).map_err(Ex::error)?;
        cells.install(rt).map_err(Ex::error)?;
        drop(layer);
        drop(values);
        let _ = release.send(shared);
        e.take_records(records)?;
        e.task_had_err_or_sorry |= output.had_err_or_sorry;
        if let Some(tasks) = tasks {
            e.append_extra_snapshot_tasks((0..tasks.len()).map(|i| tasks.get_owned(i)).collect())?;
        }
        output.status.finish(e)
    }
}

/// Construct the command frame once, including its scope and unique name
/// allocation. An input bound to the owner uses that same frame locally.
pub(super) fn run<C: Core>(
    meta: &mut Meta<C>, action: Obj, status: &mut Status, at: super::CompileAt<'_>,
) -> Result<Option<Vec<super::LeanRecord>>> {
    let run = |rt: &mut Runtime<C>, spec: Obj<FrameSpec>| {
        status.run(rt, spec, &action)
    };
    let (lane, pending) = match at {
        super::CompileAt::CommandEnd { reader, pending } if !reader.retired() => (reader, pending),
        _ => return meta.run_lean_command(Obj::<Syntax>::missing(), run),
    };
    let rt = &mut meta.rt;
    let e = rt.elab();
    e.command.scope.sync(&mut e.m);
    let spec = frame::spec(rt, frame::FrameIn {
        lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<Syntax>::missing(), command: true,
    }).map_err(|Trap(t)| t)?;
    let cells = Cells::current(rt)?;
    let submit = Input::capture(rt, &spec, &action, &cells).and_then(|(input, version, inputs)| {
        let result = lane.submit(version, move |e, values| input.run(e, values))?;
        Ok((inputs, result))
    });
    let (inputs, result) = match submit {
        Ok(job) => job,
        Err(reason) => {
            if lane.verify { eprintln!("compiler owner: {reason}"); }
            let fallback = meta.run_lean_command_impl(
                |_| Ok(spec), run,
                |rt, before, after, parser| super::take_up_environment(rt, before, after, Some(parser)),
            );
            if fallback.is_ok() && lane.verify && let command_runtime::Decline::Unexpected(reason) = reason {
                return Err(format!("compiler reader failed: {reason}"));
            }
            return fallback;
        }
    };
    // The owner built a frame but did not run the action.
    // Close the producing checkpoint before another callback.
    super::state::restore_base(rt);
    rt.host.sync.clear();
    let before = env::State::of(spec.borrow().env());
    *pending = Some(Pending {
        before, base: rt.host.exts.base.clone(), cells, inputs, result, spec, action, verify: lane.verify,
    });
    Ok(Some(Vec::new()))
}
