//! The compiler consumes the environment of the declaration group. Its
//! checked extension writes and snapshot tasks belong to that command,
//! even if the command thread has already advanced to its next phase.
#![forbid(unsafe_code)]
use super::{COMPILER_CELLS, Elab, Meta, MetaHost, command_runtime, env, frame, lend::Lend, lint_worker::LogRoots};
use crate::core::Core;
use crate::elab::{command_state::PublishedCommand, hygiene};
use crate::meta::Meta as Native;
use crate::name::Name;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{Any, Obj};
use lean_rt::typed::Erased;
use lean_rt::view::{Nat, StRef};
use lean_rt::views::{FrameSpec, Syntax};

type Runtime<C> = Rt<MetaHost<C>>;
type Result<T> = std::result::Result<T, String>;

/// State shared by successive compiler invocations: the closed-term
/// cache at declaration time and occurrences of each declaration group.
struct Cells([usize; COMPILER_CELLS.len()]);

fn cell<C: Core>(rt: &mut Runtime<C>, name: &str) -> Result<Obj<StRef<Any>>> {
    let f = rt.find_str(name).ok_or_else(|| format!("unknown compiler reference {name}"))?;
    let value = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
    Ok(value.borrow().as_any_ref().ok_or_else(|| format!("bad compiler reference {name}"))?.to_owned())
}

impl Cells {
    fn capture<C: Core>(rt: &mut Runtime<C>, roots: &mut env::reader::Roots) -> Result<Self> {
        let mut slots = [0; COMPILER_CELLS.len()];
        for (slot, name) in slots.iter_mut().zip(COMPILER_CELLS) {
            let object = cell(rt, name)?.borrow().get_owned();
            *slot = roots.add(object.borrow());
        }
        Ok(Self(slots))
    }

    fn install<C: Core>(self, rt: &mut Runtime<C>, values: &[Obj]) -> Result<()> {
        for (slot, name) in self.0.into_iter().zip(COMPILER_CELLS) {
            cell(rt, name)?.borrow().swap(rt, values[slot].clone()).map_err(|Trap(t)| t)?;
        }
        Ok(())
    }

    fn current<C: Core>(rt: &mut Runtime<C>) -> Result<Vec<Obj>> {
        COMPILER_CELLS.iter().map(|name| Ok(cell(rt, name)?.borrow().get_owned())).collect()
    }

    fn restore<C: Core>(rt: &mut Runtime<C>, values: Vec<Obj>) -> Result<()> {
        for (name, value) in COMPILER_CELLS.into_iter().zip(values) {
            cell(rt, name)?.borrow().swap(rt, value).map_err(|Trap(t)| t)?;
        }
        Ok(())
    }
}

struct Input {
    command: PublishedCommand,
    spec: usize,
    action: usize,
    cells: Cells,
    messages: LogRoots,
    position: u32,
    scope: u64,
    quotation: hygiene::SavedQuotScope,
}

struct Output {
    values: env::reader::Returned,
    changes: env::CheckedChanges,
    cells: Cells,
    messages: LogRoots,
}

pub(crate) struct Pending {
    before: env::State,
    inputs: Vec<env::State>,
    result: command_runtime::Reply<Output>,
    spec: Obj<FrameSpec>,
    action: Obj,
    quotation: hygiene::HandlerQuotation,
    pub(in crate::elab) class_checks: Vec<(Name, crate::syntax::Syntax)>,
}

impl Input {
    fn capture<C: Core>(
        rt: &mut Runtime<C>, spec: &Obj<FrameSpec>, action: &Obj,
    ) -> Result<(Self, command_runtime::Version, Vec<env::State>)> {
        let command = rt.elab().command.publish().ok_or("pending realization diagnostics")?;
        let module = rt.elab().module;
        let frozen = env::freeze_current(rt, module).map_err(|Trap(t)| t)?;
        let mut frame = spec.clone().into_mut();
        frame.set_env(frozen.clone());
        let mut roots = env::reader::Roots::default();
        let spec = roots.add(frame.into_obj().borrow().erase());
        let action = roots.add(action.borrow());
        let messages = LogRoots::capture(&rt.elab().messages, &mut roots)?;
        let cells = Cells::capture(rt, &mut roots)?;
        let position = rt.elab().command_pos;
        let scope = rt.elab().command_scope;
        let quotation = hygiene::save_quot_scope();
        let version = command_runtime::Version::capture(rt, frozen.borrow(), &roots)?;
        Ok((Self { command, spec, action, cells, messages, position, scope, quotation }, version, roots.into_values()))
    }

    fn run(self, e: &mut Elab<Native>, values: Vec<Obj>) -> std::result::Result<Output, command_runtime::Decline> {
        let spec = values[self.spec].clone().downcast::<FrameSpec>()?;
        let action = values[self.action].clone();
        let frozen = spec.borrow().env().to_owned();
        let messages = self.messages.read(&values)?;
        let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
        let position = Obj::<Nat>::small(self.position as usize);
        lean_rt::calls::set_command_pos(&mut layer.rt, position, Erased).map_err(|Trap(t)| t)?;
        let saved_cells = Cells::current(&mut layer.rt)?;
        if let Err(error) = self.cells.install(&mut layer.rt, &values) {
            Cells::restore(&mut layer.rt, saved_cells)?;
            return Err(error.into());
        }
        let result = env::with_command_context(
            &mut layer.rt,
            frozen.borrow(),
            |e, outer| {
                e.command = self.command.into_local();
                e.command_pos = self.position;
                e.command_scope = self.scope;
                e.in_file = outer.in_file;
                e.file_text = outer.file_text.clone();
                std::mem::swap(&mut e.file_lines, &mut outer.file_lines);
                std::mem::swap(&mut e.project_options, &mut outer.project_options);
                e.messages = messages;
            },
            |e| hygiene::with_quot_scope(self.quotation, || {
                let mut meta = Meta::<Native>::enter(e).ok_or("no compiler runtime")?;
                let mut roots = env::reader::Roots::default();
                let before = {
                    let e = meta.rt.elab();
                    (e.effects.consts.len(), e.effects.entries.len(), e.command.realized_consts.len(),
                        e.m.env().len(), e.info.trees.len())
                };
                let changes = meta.run_lean_command_impl(
                    |_| Ok(spec),
                    |rt, spec| lean_rt::calls::run_command(rt, spec, action.clone(), Obj::<Syntax>::missing(), Erased),
                    |rt, before, after, _| {
                        env::CheckedChanges::capture(rt, before.ref_handle(), after, &mut roots).map_err(|Trap(t)| t)
                    },
                ).map_err(command_runtime::Decline::Unexpected)?.ok_or_else(|| command_runtime::Decline::Unexpected("compileDecls: unsupported syntax".into()))?;
                let rt = &mut meta.rt;
                let e = rt.elab();
                let after = (e.effects.consts.len(), e.effects.entries.len(), e.command.realized_consts.len(),
                    e.m.env().len(), e.info.trees.len());
                if after != before {
                    return Err(command_runtime::Decline::Capture("compiler reader added declarations, realizations, entries or info trees".into()));
                }
                let cells = Cells::capture(rt, &mut roots)?;
                let messages = LogRoots::capture(&rt.elab().messages, &mut roots)?;
                let values = env::reader::Returned::capture(rt, &roots, &values)
                    .map_err(command_runtime::Decline::Capture)?;
                Ok(Output { changes, cells, messages, values })
            }),
            |e, outer| {
                std::mem::swap(&mut e.file_lines, &mut outer.file_lines);
                std::mem::swap(&mut e.project_options, &mut outer.project_options);
            },
        ).map_err(|Trap(t)| command_runtime::Decline::Unexpected(t));
        Cells::restore(&mut layer.rt, saved_cells)?;
        result?
    }
}

impl Pending {
    pub(crate) fn finish(self, e: &mut Elab<Native>) -> Result<()> {
        let checks = self.class_checks;
        let quotation = self.quotation;
        let run_checks = |e: &mut Elab<Native>| -> Result<()> {
            for (decl, reference) in checks {
                e.with_ref(&reference, |me| me.check_class_definition(decl))
                    .map_err(|x| e.failure_text(x))?;
            }
            Ok(())
        };
        let output = match self.result.finish(e) {
            Ok(output) => output,
            Err(reason) => {
                if std::env::var("LEAP_TEST_LINT_MODE").as_deref() == Ok("worker") {
                    eprintln!("compiler owner: {reason}");
                }
                let fallback = e.with_handler_quotation(quotation, |e| e.with_exporting(false, |e| e.with_scopes_restored(|e| e.in_completed_command_task_log(|e| {
                    let mut meta = Meta::<Native>::enter(e).ok_or("no command runtime")
                        .map_err(crate::meta::Ex::error)?;
                    let records = meta.run_lean_command_impl(
                        |_| Ok(self.spec),
                        |rt, spec| lean_rt::calls::run_command(rt, spec, self.action.clone(), Obj::<Syntax>::missing(), Erased),
                        |rt, before, after, parser| super::take_up_environment(rt, before, after, Some(parser)),
                    ).map_err(crate::meta::Ex::error)?.ok_or("compileDecls: unsupported syntax")
                        .map_err(crate::meta::Ex::error)?;
                    drop(meta);
                    e.take_records(records)
                })))).map_err(|x| e.failure_text(x));
                fallback?;
                run_checks(e)?;
                if std::env::var("LEAP_TEST_LINT_MODE").as_deref() == Ok("worker")
                    && let command_runtime::Decline::Unexpected(reason) = reason
                {
                    return Err(format!("compiler reader failed: {reason}"));
                }
                return Ok(());
            }
        };
        let mut layer = Meta::<Native>::enter(e).ok_or("no command runtime")?;
        let rt = &mut layer.rt;
        let values = output.values.install(rt, &self.inputs)?;
        let messages = output.messages.read(&values)?;
        for &slot in &output.cells.0 {
            super::handles::make_lasting(&mut rt.host, values[slot].borrow(), lean_rt::obj::Ref::scalar(0))
                .map_err(|Trap(t)| t)?;
        }
        let after = output.changes.apply(rt, &self.before, &values).map_err(|Trap(t)| t)?;
        let records = super::take_up_environment(rt, &self.before, after.ref_handle(), None)?;
        output.cells.install(rt, &values)?;
        drop(layer);
        e.take_records(records).map_err(|x| e.failure_text(x))?;
        e.append_native_snapshot_task(messages, None).map_err(|x| e.failure_text(x))?;
        run_checks(e)
    }
}

/// Construct the command frame once, including its scope and unique name
/// allocation. An input bound to the owner uses that same frame locally.
pub(super) fn run<C: Core>(
    meta: &mut Meta<C>, action: Obj, publish: bool,
) -> Result<Option<Vec<super::LeanRecord>>> {
    let run = |rt: &mut Runtime<C>, spec: Obj<FrameSpec>| {
        lean_rt::calls::run_command(rt, spec, action.clone(), Obj::<Syntax>::missing(), Erased)
    };
    let Some(lane) = publish.then(|| meta.rt.elab().command_reader.clone()).flatten().filter(|lane| !lane.retired()) else {
        return meta.run_lean_command(Obj::<Syntax>::missing(), run);
    };
    let rt = &mut meta.rt;
    let e = rt.elab();
    e.command.scope.sync(&mut e.m);
    let quotation = e.handler_quotation();
    let spec = frame::spec(rt, frame::FrameIn {
        lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<Syntax>::missing(), command: true,
    }).map_err(|Trap(t)| t)?;
    match Input::capture(rt, &spec, &action) {
        Ok((input, version, inputs)) => {
            let before = env::State::of(spec.borrow().env());
            let result = match lane.submit(rt, version, move |e, values| input.run(e, values)) {
                Ok(result) => result,
                Err(reason) => {
                    if std::env::var("LEAP_TEST_LINT_MODE").as_deref() == Ok("worker") {
                        eprintln!("compiler owner: {reason}");
                    }
                    let fallback = meta.run_lean_command_impl(
                        |_| Ok(spec), run,
                        |rt, before, after, parser| super::take_up_environment(rt, before, after, Some(parser)),
                    );
                    if fallback.is_ok() && std::env::var("LEAP_TEST_LINT_MODE").as_deref() == Ok("worker")
                        && let command_runtime::Decline::Unexpected(reason) = reason
                    {
                        return Err(format!("compiler reader failed: {reason}"));
                    }
                    return fallback;
                }
            };
            let e = rt.elab();
            assert!(e.compilation.is_none());
            e.compilation = Some(Pending { before, inputs, result, spec, action: action.clone(), quotation, class_checks: Vec::new() });
            Ok(Some(Vec::new()))
        }
        Err(reason) => {
            if std::env::var("LEAP_TEST_LINT_MODE").as_deref() == Ok("worker") {
                eprintln!("compiler owner: {reason}");
            }
            meta.run_lean_command_impl(
                |_| Ok(spec), run,
                |rt, before, after, parser| super::take_up_environment(rt, before, after, Some(parser)),
            )
        }
    }
}
