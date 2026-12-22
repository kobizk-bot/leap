//! A callback sees its caller's persistent Lean message log, including edits and captures.
//! Native checkpoints retain that same value and the rendered diagnostics for the module.
#![forbid(unsafe_code)]
use super::*;
use crate::elab::log::{Message, MessageLog, Severity};
use crate::expr::Expr;
use lean_rt::interp::R as RuntimeResult;
use std::rc::{Rc, Weak};
use lean_rt::view::{Array, Nat, Prod, Str};
use lean_rt::views as lean;
use lean_rt::typed::Erased;

/// A Lean `Message`.
type LeanMsg = lean::BaseMessage<lean::MessageData>;

/// The frontend reports the completed tree between the command and its snapshot tasks.
pub(in crate::elab) struct InfoReport {
    action: Obj,
    environment: Rc<LiveEnvironment>,
}

/// A Lean `SnapshotTask SnapshotTree` object.
pub(in crate::elab) type SnapshotTaskObj = Obj<Any>;
/// A Lean `IO.Ref (Std.HashSet Nat)` tracking matched kernel-check marker IDs.
pub(in crate::elab) type MatchedMarkersRef = Obj<lean_rt::view::StRef<lean::HashMapRaw<Nat, Any>>>;
/// Lean's snapshot tasks (`Array (SnapshotTask SnapshotTree)`).
type Tasks = Array<Any>;
/// The file a diagnostic is formatted for: its name and `FileMap`.
pub(super) type DiagnosticFile = Prod<Str, lean::FileMap>;

pub(super) fn initial_file<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<DiagnosticFile>> {
    lean_rt::calls::diagnostic_file(rt, Erased)
}

/// An exception owns its suspended computation and, once observed, the message it produced.
#[derive(Clone)]
pub(crate) struct StructuredMessage(Rc<std::cell::RefCell<Diagnostic>>);

enum Diagnostic {
    Native(Rc<crate::meta::projection::DiagnosticReader>, crate::meta::Msg),
    Deferred(Rc<Deferred>),
    Pending(Rc<Captured>),
    Ready(Obj<lean::MessageData>),
    /// An exception's `MessageData` Lean code threw, with the live environment it was thrown in, in which it is
    /// formatted, as Lean's message keeps its environment value. `LiveThrown` holds the raw Lean object while the
    /// current declaration's handles are live and only copies out declaration-local handles if the exception is
    /// observed or survives to declaration teardown (`freeze`).
    LiveThrown(Obj<lean::MessageData>, Rc<LiveEnvironment>),
    Thrown(Obj<lean::MessageData>, Rc<LiveEnvironment>),
    Invalid(String),
}

/// A diagnostic keeps its source reference in the representation the caller already has.
/// A trace tree shares its caller's Lean syntax across all its nodes and messages.
#[derive(Clone)]
pub(super) enum DiagnosticRef {
    Native(crate::syntax::Syntax),
    Lean(Obj<lean::Syntax>),
}

impl From<&crate::syntax::Syntax> for DiagnosticRef {
    fn from(reference: &crate::syntax::Syntax) -> Self { Self::Native(reference.clone()) }
}

impl From<Ref<'_, lean::Syntax>> for DiagnosticRef {
    fn from(reference: Ref<'_, lean::Syntax>) -> Self { Self::Lean(reference.to_owned()) }
}

/// A native reader and action retained without projecting their terms into Lean.
struct Deferred {
    environment: env::DiagnosticEnvironmentInput,
    options: options::ScopeOptions,
    inherited: options::SavedOptions,
    opens: std::sync::Arc<Vec<crate::elab::OpenDecl>>,
    recursive_locals: Rc<Vec<(u32, crate::name::Name)>>,
    namespace: crate::name::Name,
    module: crate::name::Name,
    exporting: bool,
    reference: DiagnosticRef,
    file: Obj<DiagnosticFile>,
    context: Rc<crate::meta::projection::DiagnosticReader>,
    action: NativeAction,
}

pub(super) enum NativeAction {
    Text(Box<str>),
    Throw(crate::meta::Msg),
    Ambiguity(Vec<crate::meta::ErrMsg>),
    Rewrite {
        cause: crate::meta::ErrMsg,
        function: &'static str,
        roots: Vec<Expr>,
    },
    Hint(crate::meta::ErrMsg, crate::meta::DiagnosticHint),
}

impl NativeAction {
    /// Whether the action shows Lean `MessageData` that Lean code made rather than the engine.
    fn shows_lean_data(&self) -> bool {
        let mut lean = false;
        let mut check = |e: &crate::meta::ErrMsg| lean |= e.structure().is_some_and(StructuredMessage::is_lean_data);
        match self {
            Self::Throw(crate::meta::Msg::Data { data, .. }) => {
                if data.has_lean_universe_context() { return true; }
                data.for_each_captured(&mut check);
            }
            Self::Hint(message, hint) => {
                if hint.text.has_lean_universe_context() { return true; }
                check(message);
                hint.text.for_each_captured(&mut check);
            }
            Self::Text(_) | Self::Throw(_) | Self::Ambiguity(_) | Self::Rewrite { .. } => {}
        }
        lean
    }

    fn roots(&self, st: &mut crate::env::Store) -> std::borrow::Cow<'_, [Expr]> {
        match self {
            Self::Throw(msg) => msg.roots(st),
            Self::Rewrite { roots, .. } => std::borrow::Cow::Borrowed(roots),
            Self::Hint(_, hint) => {
                let mut roots = Vec::new();
                hint.text.roots(st, &mut roots);
                std::borrow::Cow::Owned(roots)
            }
            _ => std::borrow::Cow::Borrowed(&[]),
        }
    }

    fn lower<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Action> {
        Ok(match self {
            Self::Text(text) => Action::Throw(boundary::throw_action(rt, text, &crate::meta::Msg::Text)?),
            Self::Throw(msg) => Action::Throw(boundary::throw_action(rt, "", msg)?),
            Self::Ambiguity(messages) => Action::Ambiguity(messages.clone()),
            Self::Rewrite { cause, function, roots } => boundary::wrap_diagnostic(rt, cause, function, roots)?,
            Self::Hint(message, hint) => Action::Throw(boundary::hint_action(rt, message, hint)?),
        })
    }
}

/// Weak references keep discarded diagnostics out of declaration teardown.
#[derive(Default)]
pub(in crate::elab) struct Captures(Vec<Weak<std::cell::RefCell<Diagnostic>>>);

impl Captures {
    pub(super) fn has_live(&mut self) -> bool {
        while self.0.last().is_some_and(|m| m.strong_count() == 0) { self.0.pop(); }
        !self.0.is_empty()
    }

    fn record(&mut self, msg: &StructuredMessage) {
        self.has_live();
        if self.0.len() == self.0.capacity() && self.0.len() >= 64 {
            self.0.retain(|m| m.strong_count() > 0);
        }
        self.0.push(Rc::downgrade(&msg.0));
    }
}

pub(super) fn freeze<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let captures = std::mem::take(&mut rt.elab().pending_diagnostics);
    for msg in captures.0.into_iter().filter_map(|m| m.upgrade()).map(StructuredMessage) {
        if let Err(Trap(error)) = msg.materialize(rt, &mut state::TraceProjection::default()) {
            *msg.0.borrow_mut() = Diagnostic::Invalid(error);
        }
    }
}

/// Lean values containing engine terms own their declaration-local handles. The file map,
/// options, names and positioned syntax consist entirely of ordinary immutable Lean data.
struct Captured {
    file: Obj<DiagnosticFile>,
    environment: env::State,
    options: Obj<lean::Options>,
    traces: Obj<lean_rt::view::List<lean::Name>>,
    namespace: Obj<lean::Name>,
    opens: Obj<lean_rt::view::List<lean::OpenDecl>>,
    reference: Obj<lean::Syntax>,
    lctx: Obj<lean::LocalContext>,
    insts: Obj<Array<lean::LocalInstance>>,
    mctx: Obj<lean::MetavarContext>,
    config: u64,
    exporting: bool,
    action: Action,
}

pub(super) enum Action {
    Throw(env::State),
    Ambiguity(Vec<crate::meta::ErrMsg>),
    Rewrite {
        cause: StructuredMessage,
        function: &'static str,
        arguments: Vec<env::State>,
    },
}

impl Action {
    fn retain<C: Core>(self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Self> {
        let mut keep = |value: env::State| env::retain_value(rt, value.ref_handle()).map(env::State::from);
        Ok(match self {
            Self::Throw(action) => Self::Throw(keep(action)?),
            Self::Ambiguity(causes) => Self::Ambiguity(causes),
            Self::Rewrite { cause, function, arguments } => Self::Rewrite {
                cause, function, arguments: arguments.into_iter().map(keep).collect::<RuntimeResult<_>>()?,
            },
        })
    }

    fn prepare<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
        match self {
            Self::Throw(action) => Ok(action.clone()),
            Self::Ambiguity(causes) => boundary::ambiguity_action(rt, causes),
            Self::Rewrite { cause, function, arguments } => {
                let cause = env::State::from(cause.data(rt)?);
                let action = boundary::meta_action(rt, "Leap.raiseDiagnostic", &mut vec![cause])?;
                let mut fixed = vec![action];
                fixed.extend(arguments.iter().cloned());
                boundary::meta_action(rt, function, &mut fixed)
            }
        }
    }
}

impl Captured {
    fn force<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, action: &env::State) -> RuntimeResult<Obj<Prod<lean::MessageData, Array<lean::InfoTree>>>> {
        let out = lean_rt::calls::force_diagnostic(rt, self.file.clone(), self.environment.ref_handle().to_owned(), self.options.borrow(),
            self.traces.borrow(), self.namespace.clone(), self.opens.clone(), self.reference.clone(), self.lctx.clone(),
            self.insts.clone(), self.mctx.clone(), self.config, self.exporting, action.ref_handle().to_owned(), Erased)?;
        let out = io_value(rt, out, "a diagnostic")?;
        env::retain_value(rt, out.borrow())
    }
}

impl StructuredMessage {
    pub(crate) fn native(ctx: crate::meta::projection::DiagnosticReader, msg: crate::meta::Msg) -> Self {
        Self(Rc::new(std::cell::RefCell::new(Diagnostic::Native(Rc::new(ctx), msg))))
    }

    pub(super) fn native_throw(&self) -> Option<(Rc<crate::meta::projection::DiagnosticReader>, crate::meta::Msg)> {
        let current = self.0.borrow();
        let Diagnostic::Native(ctx, msg) = &*current else { return None };
        Some((ctx.clone(), msg.clone()))
    }

    /// Complete the reader at the native Meta to Elab boundary. The inference telescope and
    /// the reachable assignments come from the exception even if inference has unwound.
    pub(super) fn bind<C: Core>(
        &self, rt: &mut Rt<MetaHost<C>>, reference: impl Into<DiagnosticRef>,
    ) -> RuntimeResult<()> {
        let Some((context, msg)) = self.native_throw() else { return Ok(()) };
        let pending = Self::reader(rt, reference.into(), context, NativeAction::Throw(msg))?;
        *self.0.borrow_mut() = Diagnostic::Deferred(Rc::new(pending));
        rt.elab().pending_diagnostics.record(self);
        Ok(())
    }

    /// Whether the message is Lean code's `MessageData`, formatted in the context of the message that shows it.
    fn is_lean_data(&self) -> bool {
        matches!(&*self.0.borrow(), Diagnostic::Ready(_) | Diagnostic::LiveThrown(..) | Diagnostic::Thrown(..))
    }

    pub(super) fn needs_reader(&self) -> bool {
        matches!(&*self.0.borrow(), Diagnostic::Native(..))
    }

    pub(super) fn retained<C: Core>(rt: &mut Rt<MetaHost<C>>, data: Ref<'_, lean::MessageData>) -> RuntimeResult<Self> {
        let data = env::retain_value(rt, data)?;
        Ok(Self(Rc::new(std::cell::RefCell::new(Diagnostic::Ready(data)))))
    }

    /// The `MessageData` (borrowed) of an exception Lean code threw, in the live environment it was thrown in.
    /// Kept live without copying declaration-local handles so discarded backtracking exceptions (`first`, `try`,
    /// `repeat'`) pay O(1); materialized into `Thrown` only if observed or surviving declaration teardown.
    pub(super) fn thrown<C: Core>(rt: &mut Rt<MetaHost<C>>, data: Ref<'_, lean::MessageData>) -> RuntimeResult<Self> {
        let data = data.to_owned();
        let environment = Rc::new(LiveEnvironment::capture(&mut rt.host.exts));
        let msg = Self(Rc::new(std::cell::RefCell::new(Diagnostic::LiveThrown(data, environment))));
        rt.elab().pending_diagnostics.record(&msg);
        Ok(msg)
    }

    /// The live environment a thrown exception's message is formatted in.
    pub(super) fn environment(&self) -> Option<Rc<LiveEnvironment>> {
        match &*self.0.borrow() {
            Diagnostic::LiveThrown(_, environment) | Diagnostic::Thrown(_, environment) => Some(environment.clone()),
            _ => None,
        }
    }

    /// The message's text (`Leap.messageDataText`), in the environment it was thrown in; a formatter that fails leaves
    /// its error as the text, as for a logged message.
    pub(super) fn text<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> String {
        let formatted = (|| {
            let data = self.data(rt)?;
            let format = |rt: &mut Rt<MetaHost<C>>| lean_rt::calls::message_data_text(rt, data, Erased);
            let text = match self.environment() {
                Some(environment) => environment.with(rt, format),
                None => format(rt),
            };
            Ok(text?.borrow().as_str().to_owned())
        })();
        formatted.unwrap_or_else(|Trap(error)| error)
    }

    pub(super) fn capture<C: Core>(
        rt: &mut Rt<MetaHost<C>>, reference: crate::syntax::Syntax, action: NativeAction,
    ) -> RuntimeResult<Self> {
        let context = Rc::new(rt.elab().m.diagnostic_reader());
        let deferred = Self::reader(rt, DiagnosticRef::Native(reference), context, action)?;
        let message = Self(Rc::new(std::cell::RefCell::new(Diagnostic::Deferred(Rc::new(deferred)))));
        rt.elab().pending_diagnostics.record(&message);
        Ok(message)
    }

    fn reader<C: Core>(
        rt: &mut Rt<MetaHost<C>>, reference: DiagnosticRef,
        context: Rc<crate::meta::projection::DiagnosticReader>, action: NativeAction,
    ) -> RuntimeResult<Deferred> {
        let e = rt.elab();
        let module = e.module;
        let (namespace, exporting) = (e.command.scope.ns, e.exporting());
        let options = e.command.scope.options.clone();
        let opens = e.command.scope.opens.clone();
        let recursive_locals = e.aux_rec_decls.clone();
        let inherited = options::SavedOptions::capture();
        let environment = env::capture_diagnostic_environment(rt, module)?;
        let file = rt.host.diagnostic_file.clone().expect("the diagnostic file, set when the layer loads");
        if let NativeAction::Rewrite { cause, .. } = &action
            && let Some(cause) = cause.structure()
        {
            cause.bind(rt, reference.clone())?;
        }
        Ok(Deferred {
            module, options, opens, recursive_locals, namespace, exporting, inherited, environment, file,
            reference, context, action,
        })
    }

    fn materialize<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, projection: &mut state::TraceProjection) -> RuntimeResult<()> {
        let live_thrown = match &*self.0.borrow() {
            Diagnostic::LiveThrown(data, environment) => Some((data.clone(), environment.clone())),
            _ => None,
        };
        if let Some((data, environment)) = live_thrown {
            let owned = env::retain_value(rt, data.borrow())?;
            *self.0.borrow_mut() = Diagnostic::Thrown(owned, environment);
            return Ok(());
        }
        let deferred = match &*self.0.borrow() {
            Diagnostic::Deferred(deferred) => deferred.clone(),
            _ => return Ok(()),
        };
        // Lean's `MessageData` in the message names metavariables of Lean's whole context, in which Lean formats it
        // (`addMessageContext`): the context has every metavariable Lean code has a name for.
        let named = deferred.action.shows_lean_data().then(|| {
            let hs = &rt.host.hs;
            (hs.mvar_bindings().values().copied().collect::<Vec<_>>(), hs.lmvar_bindings().values().copied().collect::<Vec<_>>())
        });
        let m = &mut rt.elab().m;
        let mut roots = deferred.action.roots(m.st()).into_owned();
        if let Some((exprs, levels)) = named {
            let st = m.st();
            roots.extend(exprs.into_iter().map(|j| st.mvar(j)));
            roots.extend(levels.into_iter().map(|j| { let l = st.lv.mvar(j); st.sort(l) }));
        }
        let ctx = m.project_diagnostic(&deferred.context, &roots);
        let recursive_locals = std::mem::replace(&mut rt.elab().aux_rec_decls, deferred.recursive_locals.clone());
        let context = (|| {
            Ok::<_, Trap>((
                projection.capture(rt, ctx.variables)?,
                state::lean_insts(rt, ctx.local)?,
                state::lean_lctx(rt, ctx.local)?,
            ))
        })();
        rt.elab().aux_rec_decls = recursive_locals;
        let (mctx, insts, lctx) = context?;
        let options = deferred.inherited.with(|| options::caller_scope(rt, &deferred.options))?;
        let environment = env::own_diagnostic_environment(rt, deferred.environment.clone(), deferred.module, &ctx.auxiliary)?;
        let namespace = syntax::lean_name_owned(&mut rt.host, deferred.namespace);
        let opens = super::scopes::open_decls(&mut rt.host, &deferred.opens);
        let reference = match &deferred.reference {
            DiagnosticRef::Native(syntax) => syntax::to_lean_owned(&mut rt.host, syntax),
            DiagnosticRef::Lean(reference) => reference.clone(),
        };
        let pending = Captured {
            file: deferred.file.clone(),
            environment,
            options,
            traces: trace_classes(),
            namespace,
            opens,
            reference,
            lctx: env::retain_value(rt, lctx.borrow())?,
            insts: env::retain_value(rt, insts.borrow())?,
            mctx,
            config: ctx.config,
            exporting: deferred.exporting,
            action: deferred.action.lower(rt)?.retain(rt)?,
        };
        *self.0.borrow_mut() = Diagnostic::Pending(Rc::new(pending));
        Ok(())
    }

    pub(super) fn data<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<lean::MessageData>> {
        self.in_projection(rt, &mut state::TraceProjection::default())
    }

    pub(super) fn in_projection<C: Core>(
        &self, rt: &mut Rt<MetaHost<C>>, projection: &mut state::TraceProjection,
    ) -> RuntimeResult<Obj<lean::MessageData>> {
        if self.needs_reader() {
            let reference = rt.elab().get_ref().clone();
            self.bind(rt, &reference)?;
        }
        self.materialize(rt, projection)?;
        let pending = match &*self.0.borrow() {
            Diagnostic::Native(..) | Diagnostic::Deferred(_) | Diagnostic::LiveThrown(..) => unreachable!("materialized diagnostic"),
            Diagnostic::Ready(data) | Diagnostic::Thrown(data, _) => return Ok(data.clone()),
            Diagnostic::Pending(pending) => pending.clone(),
            Diagnostic::Invalid(error) => return Err(Trap(error.clone())),
        };
        // A wrapped tactic error may be discarded before either reader runs.
        let action = pending.action.prepare(rt)?;
        let out = state::isolated(rt, |rt| pending.force(rt, &action))?;
        let (data, trees) = (out.borrow().fst().to_owned(), info::lean_trees(out.borrow().snd()));
        rt.elab().push_lean_info_trees(trees);
        *self.0.borrow_mut() = Diagnostic::Ready(data.clone());
        Ok(data)
    }
}

/// A Lean message, with the live environment it was logged in until its text is formatted (`render_texts`).
pub(in crate::elab) struct LeanMessage {
    message: Obj<LeanMsg>,
    environment: std::cell::Cell<Option<Rc<LiveEnvironment>>>,
}

impl LeanMessage {
    pub(crate) fn message(&self) -> Ref<'_, LeanMsg> { self.message.borrow() }
}
#[derive(Clone)]
pub(in crate::elab) struct LeanMessageLog(pub(super) Obj<lean::MessageLog>);
impl LeanMessageLog {
    pub(in crate::elab) fn same(&self, other: &Self) -> bool { self.0.borrow().same(other.0.borrow()) }
}
/// The snapshot tasks Lean code logged (`Core.State.snapshotTasks`, `logSnapshotTask`), reported after the messages of
/// the log they were logged in, in the order logged (`report_task_logs`), as stock's frontend reports them.
#[derive(Clone)]
pub(in crate::elab) struct LeanSnapshotTasks(pub(super) Obj<Tasks>);

impl LeanSnapshotTasks {
    pub(in crate::elab) fn len(&self) -> usize { self.0.borrow().len() }
    pub(in crate::elab) fn is_empty(&self) -> bool { self.len() == 0 }
    pub(in crate::elab) fn get_owned(&self, i: usize) -> SnapshotTaskObj {
        self.0.borrow().get(i).expect("snapshot task index").to_owned()
    }
    pub(in crate::elab) fn from_vec(items: Vec<SnapshotTaskObj>) -> Self {
        Self(Obj::array_of(items.into_iter()))
    }
    pub(in crate::elab) fn slice(&self, start: usize, end: usize) -> Self {
        let b = self.0.borrow();
        let items: Vec<_> = (start..end).map(|i| b.get(i).expect("snapshot task index").to_owned()).collect();
        Self(Obj::array_of(items.into_iter()))
    }
}

/// The suspended Lean caller owns the state reference for the duration of the native call.
#[derive(Clone)]
pub(super) enum Caller {
    Core(Obj<lean_rt::view::StRef<lean::CoreState>>),
    Command(Obj<lean_rt::view::StRef<lean::CommandState>>),
}

impl PartialEq for Caller {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Core(a), Self::Core(b)) => a.borrow().same(b.borrow()),
            (Self::Command(a), Self::Command(b)) => a.borrow().same(b.borrow()),
            _ => false,
        }
    }
}
impl Eq for Caller {}

impl Caller {
    fn get<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<lean::MessageLog>> {
        // The suspended caller keeps its state reference alive for the native call.
        let log = match self {
            Self::Core(cell) => {
                let state = cell.borrow().get_owned();
                lean_rt::calls::core_state_messages(rt, state.borrow())?
            }
            Self::Command(cell) => {
                let state = cell.borrow().get_owned();
                lean_rt::calls::command_state_messages(rt, state.borrow())?
            }
        };
        Ok(log)
    }

    fn set<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, log: LeanMessageLog) -> RuntimeResult<()> {
        let log = log.0;
        match self {
            Self::Core(cell) => cell.borrow().take_with(rt, |rt, state| Ok((lean_rt::calls::set_core_messages(rt, state, log)?, ()))),
            Self::Command(cell) => cell.borrow().take_with(rt, |rt, state| Ok((lean_rt::calls::set_command_messages(rt, state, log)?, ()))),
        }
    }

    fn get_tasks<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<Tasks>> {
        let tasks = match self {
            Self::Core(cell) => {
                let state = cell.borrow().get_owned();
                lean_rt::calls::core_state_snapshot_tasks(rt, state.borrow())?
            }
            Self::Command(cell) => {
                let state = cell.borrow().get_owned();
                lean_rt::calls::command_state_snapshot_tasks(rt, state.borrow())?
            }
        };
        Ok(tasks)
    }

    fn set_tasks<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, tasks: LeanSnapshotTasks) -> RuntimeResult<()> {
        let tasks = tasks.0;
        match self {
            Self::Core(cell) => cell.borrow().take_with(rt, |rt, state| Ok((lean_rt::calls::set_core_snapshot_tasks(rt, state, tasks)?, ()))),
            Self::Command(cell) => cell.borrow().take_with(rt, |rt, state| Ok((lean_rt::calls::set_command_snapshot_tasks(rt, state, tasks)?, ()))),
        }
    }
}

pub(super) struct SavedScope {
    caller: Option<Caller>,
    messages: MessageLog,
}

pub(super) fn enter<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: Caller) -> SavedScope {
    SavedScope { caller: rt.host.message_scope.replace(caller), messages: std::mem::take(&mut rt.elab().messages) }
}

pub(super) fn leave<C: Core>(rt: &mut Rt<MetaHost<C>>, saved: SavedScope) -> RuntimeResult<()> {
    let caller = std::mem::replace(&mut rt.host.message_scope, saved.caller).expect("suspended Lean caller");
    let messages = std::mem::replace(&mut rt.elab().messages, saved.messages);
    rt.elab().messages.suppressed_kernel_refusals.append(messages.suppressed_kernel_refusals);
    rt.elab().messages.pending_kernel_markers.extend(messages.pending_kernel_markers);
    if let Some(log) = messages.lean { caller.set(rt, log)?; }
    if let Some(tasks) = messages.snapshot_tasks { caller.set_tasks(rt, tasks)?; }
    Ok(())
}

/// Take the current `snapshot_tasks` array by value (unique ownership when stored on `elab.messages`),
/// avoiding shared-array copies on `Array.push` / `Array.append`.
fn take_owned_snapshot_tasks<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<Tasks>> {
    if let Some(tasks) = rt.elab().messages.snapshot_tasks.take() {
        return Ok(tasks.0);
    }
    if let Some(caller) = rt.host.message_scope.clone() {
        return caller.get_tasks(rt);
    }
    Ok(Obj::array_of(std::iter::empty()))
}

/// The command's snapshot tasks as Lean code running now sees them: the native elaborator's, else its Lean caller's.
pub(super) fn current_snapshot_tasks<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<Tasks>> {
    if let Some(tasks) = &rt.elab().messages.snapshot_tasks { return Ok(tasks.0.clone()); }
    if let Some(caller) = rt.host.message_scope.clone() { return caller.get_tasks(rt); }
    Ok(Obj::array_of(std::iter::empty()))
}

pub(super) fn current<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Obj<lean::MessageLog>> {
    if let Some(log) = &rt.elab().messages.lean { return Ok(log.0.clone()); }
    if let Some(caller) = rt.host.message_scope.clone() { return caller.get(rt); }
    lean_rt::calls::message_log_empty(rt)
}

/// The message log and snapshot tasks a suspended Lean callback resumed with ([`resume_core`]).
pub(super) struct Resumed {
    messages: Obj<lean::MessageLog>,
    tasks: Obj<Tasks>,
}

/// The message log and snapshot tasks Lean code running now starts from.
pub(super) fn current_logs<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Resumed> {
    Ok(Resumed { messages: current(rt)?, tasks: current_snapshot_tasks(rt)? })
}

/// Expose native writes before re-entering a suspended Lean callback on its original state cell.
pub(super) fn resume_core<C: Core>(rt: &mut Rt<MetaHost<C>>, cell: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> RuntimeResult<Resumed> {
    let caller = Caller::Core(cell.to_owned());
    let messages = current(rt)?;
    if rt.host.message_scope.as_ref() != Some(&caller) || rt.elab().messages.lean.is_some() {
        caller.set(rt, LeanMessageLog(messages.clone()))?;
    }
    let tasks = current_snapshot_tasks(rt)?;
    if rt.host.message_scope.as_ref() != Some(&caller) || rt.elab().messages.snapshot_tasks.is_some() {
        caller.set_tasks(rt, LeanSnapshotTasks(tasks.clone()))?;
    }
    Ok(Resumed { messages, tasks })
}

pub(super) fn finish_core<C: Core>(rt: &mut Rt<MetaHost<C>>, initial: Resumed, cell: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> RuntimeResult<()> {
    let caller = Caller::Core(cell.to_owned());
    let log = caller.get(rt)?;
    if !log.borrow().same(initial.messages.borrow()) {
        install(rt, log.borrow())?;
    }
    let tasks = caller.get_tasks(rt)?;
    if !tasks.borrow().same(initial.tasks.borrow()) {
        rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(tasks));
    }
    Ok(())
}

/// Run a diagnostic at its source location and keep the resulting message log and info leaves: its value, or the
/// exception it threw.
pub(super) fn run_frame<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, reference: &crate::syntax::Syntax, lctx: crate::meta::Ctx, roots: &[Expr],
    run: impl FnOnce(&mut Rt<MetaHost<C>>, Obj<lean::FrameSpec>) -> RuntimeResult<Obj<lean_rt::view::IoResult<lean::FrameOut<T>>>>,
) -> crate::meta::R<Obj<T>> {
    let caller = rt.host.sync.suspend();
    let floor = rt.elab().m.level_floor();
    let depth = rt.elab().m.mctx_depth();
    let result = (|| {
        let ref_stx = syntax::to_lean_owned(&mut rt.host, reference);
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = frame::current_scope_spec(rt, frame::FrameIn { lctx, roots, ref_stx, command: false })?;
        let out = super::layers::in_lean_frame(rt, |rt| run(rt, spec.clone()))?;
        let env0 = env::State::of(spec.borrow().env());
        let mut ran = frame::finish(rt, &env0, out, epoch0)?;
        Ok(ran.check().map(|()| ran.value().to_owned()))
    })();
    rt.elab().m.set_mctx_depth(depth);
    rt.elab().m.set_level_floor(floor);
    state::resume(rt, caller);
    result.unwrap_or_else(|t| Err(crate::meta::Ex::trap(t)))
}

/// A snapshot or info printer can enter native callbacks under a saved environment.
/// Restore the caller's visible layers and discard private declarations even on error.
fn reporting_frame<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, run: impl FnOnce(&mut Rt<MetaHost<C>>) -> RuntimeResult<T>,
) -> RuntimeResult<T> {
    let module = rt.elab().module;
    let caller = env::environment(rt, module)?;
    let before = rt.host.exts.newest_epoch();
    let result = super::layers::in_lean_frame(rt, run);
    forget_unseen(rt, before, caller.ref_handle()).map_err(Trap)?;
    result
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn report_info_tree(&mut self, report: &InfoReport) -> Result<Option<Rc<Message>>, String> {
        let mut meta = Meta::enter(self).ok_or("missing Lean runtime for info tree report")?;
        super::with_diagnostic_run(&mut meta.rt, |rt| {
            // The linters' promises may have been unresolved when the command saved the
            // action. Publish their results with the command's names before isolation.
            let action = env::publish_value(rt, report.action.borrow())?;
            reporting_frame(rt, |rt| report.environment.with(rt, |rt| state::isolated(rt, |rt| {
                let result: Obj = rt.apply_obj(action, [Obj::scalar(0)])?;
                let result = result.downcast::<lean_rt::view::Opt<LeanMsg>>().map_err(Trap)?;
                let Some(message) = result.borrow().get() else { return Ok(None) };
                let kept = env::publish_value(rt, message)?;
                render(rt, kept.borrow(), &report.environment, false).map(Some)
            })))
        }).map_err(|Trap(t)| t)
    }

    /// Lean's snapshot tasks `tasks` reported, each run to its end in the order logged: their trees' unreported
    /// messages added to the log (`SnapshotTree.runAndReport`).
    pub(in crate::elab) fn report_snapshot_tasks(&mut self, tasks: LeanSnapshotTasks) -> Result<(), String> {
        if tasks.is_empty() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let reported = (|| {
            let messages = reporting_frame(rt, |rt| lean_rt::calls::snapshot_messages(rt, tasks.0, Erased))?;
            if messages.borrow().len() == 0 { return Ok(()); }
            let mut log = current(rt)?;
            for message in messages.borrow().iter() {
                log = lean_rt::calls::message_log_add(rt, message.to_owned(), log)?;
            }
            install(rt, log.borrow())
        })();
        drop(meta);
        reported.map_err(|Trap(t)| t)
    }

    /// Whether the Lean meta runtime is loaded in this process.
    pub(crate) fn meta_loaded(&self) -> bool {
        Meta::<C>::loaded()
    }

    /// Wrap a native task's `MessageLog` (and optional child snapshot tasks) as a Lean `SnapshotTask`,
    /// preserving `reported`, `unreported`, and `loggedKinds` for async linters and snapshot reporting.
    /// When `inherited` is provided (`AddDecl.lean:183`, `CoreM.lean:789`), marks it reported and prepends
    /// it to `task` so async linters observe the same inherited Core message history as stock Lean.
    pub(in crate::elab) fn make_native_snapshot_task(
        &mut self,
        task: MessageLog,
        inherited: Option<LeanMessageLog>,
    ) -> R<Option<SnapshotTaskObj>> {
        if task.lean.is_none()
            && task.len() == 0
            && task.snapshot_tasks.as_ref().is_none_or(|t| t.is_empty())
        {
            return Ok(None);
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let built = (|| {
            let mut log = match task.lean {
                Some(l) => l.0,
                None => lean_rt::calls::message_log_empty(rt)?,
            };
            if let Some(orig) = inherited {
                let marked = lean_rt::calls::message_log_mark_all_reported(rt, orig.0)?;
                log = lean_rt::calls::message_log_append(rt, marked, log)?;
            }
            let children = match task.snapshot_tasks {
                Some(t) => t.0,
                None => Obj::array_of(std::iter::empty()),
            };
            lean_rt::calls::make_native_snapshot_task(rt, log, children, Erased)
        })();
        drop(meta);
        built.map(Some).map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Start the empty log of a speculative computation, including inside a Lean callback.
    pub(in crate::elab) fn isolate_messages(&mut self) -> R<()> {
        let mut log = MessageLog::default();
        if Meta::<C>::loaded() && let Some(mut meta) = Meta::enter(self)
            && meta.reentered() && meta.rt.host.message_scope.is_some()
        {
            let rt = &mut meta.rt;
            let empty = lean_rt::calls::message_log_empty(rt).map_err(|Trap(t)| crate::meta::Ex::error(t))?;
            log.lean = Some(LeanMessageLog(empty));
            log.snapshot_tasks = Some(LeanSnapshotTasks(Obj::array_of(std::iter::empty())));
        }
        self.messages = log;
        Ok(())
    }

    /// Push a distinct finished empty `SnapshotTask` marker (`id`) onto `self.messages.snapshot_tasks`
    /// by taking ownership of the array so `Array.push` stays O(1) amortized.
    pub(in crate::elab) fn push_kernel_check_marker(&mut self, id: u64) -> bool {
        let Some(mut meta) = Meta::enter(self) else { return false };
        let rt = &mut meta.rt;
        let pushed: RuntimeResult<()> = (|| {
            let marker = lean_rt::calls::new_kernel_check_marker(rt, Obj::<Nat>::of_u64(id))?;
            let tasks = take_owned_snapshot_tasks(rt)?;
            let next = lean_rt::calls::push_snapshot_task(rt, tasks, marker)?;
            rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(next));
            Ok(())
        })();
        drop(meta);
        pushed.is_ok()
    }

    /// Build a Lean `MessageLog` for a refusal task, optionally prepending `inherited.markAllReported`.
    pub(in crate::elab) fn build_refusal_message_log(
        &mut self,
        task: MessageLog,
        inherited: Option<LeanMessageLog>,
    ) -> R<Option<LeanMessageLog>> {
        if task.lean.is_none() && task.len() == 0 {
            return Ok(None);
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let rt = &mut meta.rt;
        let built = (|| {
            let mut log = match task.lean {
                Some(l) => l.0,
                None => lean_rt::calls::message_log_empty(rt)?,
            };
            if let Some(orig) = inherited {
                let marked = lean_rt::calls::message_log_mark_all_reported(rt, orig.0)?;
                log = lean_rt::calls::message_log_append(rt, marked, log)?;
            }
            Ok(LeanMessageLog(log))
        })();
        drop(meta);
        built.map(Some).map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Transform `self.messages.snapshot_tasks` (recursing through both finished and pending `BaseIO.asTask`
    /// wrappers without blocking), appending `replacements[k]` onto marker `ids[k]`, and recording the
    /// returned `matchedRef` on `self.messages.pending_kernel_markers` so `finish_command_log` verifies
    /// every refusal after awaiting all tasks.
    pub(in crate::elab) fn replace_snapshot_tasks(
        &mut self,
        ids: &[u64],
        replacements: Vec<LeanMessageLog>,
        reasons: Vec<String>,
    ) -> R<()> {
        if ids.is_empty() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let replaced = (|| {
            let tasks = take_owned_snapshot_tasks(rt)?;
            let id_arr = Obj::array_of(ids.iter().map(|&id| Obj::<Nat>::of_u64(id)));
            let repl_arr = Obj::array_of(replacements.into_iter().map(|l| l.0));
            let pair = lean_rt::calls::replace_snapshot_tasks(rt, tasks, id_arr.borrow(), repl_arr.borrow(), Erased)?;
            let new_tasks = pair.borrow().fst().to_owned();
            let matched_ref = pair
                .borrow()
                .snd()
                .as_st_ref::<lean::HashMapRaw<Nat, Any>>()
                .map_err(Trap)?
                .to_owned();
            rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(new_tasks));
            let pairs: Vec<(u64, String)> = ids.iter().copied().zip(reasons).collect();
            rt.elab().messages.pending_kernel_markers.push((matched_ref, pairs));
            Ok(())
        })();
        drop(meta);
        replaced.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Check all deferred `pending_kernel_markers` after `report_snapshot_tasks` has awaited every
    /// task in `snapshot_tasks`, pushing any genuinely discarded refusal into `suppressed_kernel_refusals`.
    pub(in crate::elab) fn check_pending_kernel_markers(&mut self) -> R<()> {
        let pending = std::mem::take(&mut self.messages.pending_kernel_markers);
        if pending.is_empty() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let checked: RuntimeResult<Vec<String>> = (|| {
            let mut missing = Vec::new();
            for (matched_ref, pairs) in pending {
                let id_arr = Obj::array_of(pairs.iter().map(|&(id, _)| Obj::<Nat>::of_u64(id)));
                let unmatched = lean_rt::calls::unmatched_marker_ids(rt, matched_ref.borrow(), id_arr.borrow(), Erased)?;
                let mut unmatched_set = rustc_hash::FxHashSet::default();
                for item in unmatched.borrow().iter() {
                    if let Some(v) = item.small() {
                        unmatched_set.insert(v as u64);
                    }
                }
                for (id, reason) in pairs {
                    if unmatched_set.contains(&id) {
                        missing.push(reason);
                    }
                }
            }
            Ok(missing)
        })();
        drop(meta);
        let missing = checked.map_err(|Trap(t)| crate::meta::Ex::error(t))?;
        for reason in missing {
            self.messages.push_suppressed_kernel_refusal(reason);
        }
        Ok(())
    }

    /// Append extra `SnapshotTask`s onto `self.messages.snapshot_tasks` (taking ownership for O(extra.len())).
    pub(in crate::elab) fn append_extra_snapshot_tasks(&mut self, extra: Vec<SnapshotTaskObj>) -> R<()> {
        if extra.is_empty() {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let appended = (|| {
            let tasks = take_owned_snapshot_tasks(rt)?;
            let extra_arr = Obj::array_of(extra.into_iter());
            let next = lean_rt::calls::append_snapshot_tasks(rt, tasks, extra_arr.borrow())?;
            rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(next));
            Ok(())
        })();
        drop(meta);
        appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Isolate the log of a snapshot task, as `wrapAsyncAsSnapshot` starts one: from the log so far with its messages
    /// reported, whose errors count for `has_errors` and which the task doesn't report again. Returns whether the
    /// Lean meta runtime is loaded (so the finished task appends directly to `messages.snapshot_tasks`).
    pub(in crate::elab) fn isolate_task_messages(&mut self) -> R<bool> {
        let mut log = MessageLog::default();
        log.reported_errors = has_errors(self)?;
        let use_snapshot_tasks = Meta::<C>::loaded();
        if use_snapshot_tasks {
            let has_outer_lean = self.messages.lean.is_some();
            if let Some(mut meta) = Meta::enter(self) {
                let reentered_scope = meta.reentered() && meta.rt.host.message_scope.is_some();
                if reentered_scope || has_outer_lean {
                    let rt = &mut meta.rt;
                    let marked = (|| {
                        let original = current(rt)?;
                        lean_rt::calls::message_log_mark_all_reported(rt, original)
                    })().map_err(|Trap(t)| crate::meta::Ex::error(t))?;
                    log.lean = Some(LeanMessageLog(marked));
                    log.snapshot_tasks = Some(LeanSnapshotTasks(Obj::array_of(std::iter::empty())));
                }
            }
        }
        self.messages = log;
        Ok(use_snapshot_tasks)
    }

    /// Return a completed native task to its caller's `snapshot_tasks` as a Lean `SnapshotTask`, taking
    /// ownership of `snapshot_tasks` so each push is O(1) amortized without copying the existing prefix.
    /// Preserves the proof node wrapper around child tasks (`MutualDef.lean:1324-1338`) so reordering
    /// top-level tasks does not rearrange a proof's children; when `marker_id` is `Some(id)`, tags the
    /// task's `desc` with `"\x00leap.kernel." ++ id` so a `sorry` warning and its later kernel refusal
    /// stay on the same single `SnapshotTask` (`AddDecl.lean:181-198`).
    pub(in crate::elab) fn append_native_snapshot_task(&mut self, mut task: MessageLog, marker_id: Option<u64>) -> R<()> {
        self.messages.suppressed_kernel_refusals.append(std::mem::take(&mut task.suppressed_kernel_refusals));
        let has_children = task.snapshot_tasks.as_ref().is_some_and(|t| !t.is_empty());
        if task.len() == 0 && !has_children {
            return Ok(());
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let appended = (|| {
            let tasks = take_owned_snapshot_tasks(rt)?;
            let log = match task.lean {
                Some(l) => l.0,
                None => lean_rt::calls::message_log_empty(rt)?,
            };
            let children = match task.snapshot_tasks {
                Some(t) => t.0,
                None => Obj::array_of(std::iter::empty()),
            };
            let next = if let Some(id) = marker_id {
                let desc = Obj::<Str>::string_of(&format!("\0leap.kernel.{id}"));
                lean_rt::calls::append_marked_snapshot_task(rt, tasks, desc, log, children, Erased)?
            } else {
                lean_rt::calls::append_native_snapshot_task(rt, tasks, log, children, Erased)?
            };
            rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(next));
            Ok(())
        })();
        appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Append the messages a snapshot task logged ([`Self::isolate_task_messages`]) to the caller's log: those it
    /// didn't start with.
    pub(in crate::elab) fn append_task_messages(&mut self, task: MessageLog) -> R<()> {
        self.append_with(task, lean_rt::calls::append_task_log)
    }

    /// Append the messages of an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_messages(&mut self, branch: MessageLog) -> R<()> {
        self.append_with(branch, lean_rt::calls::message_log_append)
    }

    fn append_with(
        &mut self, mut branch: MessageLog,
        append: fn(&mut Rt<MetaHost<C>>, Obj<lean::MessageLog>, Obj<lean::MessageLog>) -> RuntimeResult<Obj<lean::MessageLog>>,
    ) -> R<()> {
        self.messages.suppressed_kernel_refusals.append(std::mem::take(&mut branch.suppressed_kernel_refusals));
        if branch.len() == 0 && branch.lean.is_none() {
            return Ok(());
        }
        if let Some(log) = &branch.lean {
            let mut meta = Meta::enter(self).expect("a Lean message log belongs to a live runtime");
            let rt = &mut meta.rt;
            let appended = (|| {
                let original = current(rt)?;
                let merged = append(rt, original.clone(), log.0.clone())?;
                if branch.len() == 0 && merged.borrow().same(original.borrow()) {
                    return Ok(());
                }
                install(rt, merged.borrow())
            })();
            drop(meta);
            appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
        } else {
            for m in branch.iter() {
                self.messages.push_shared(m.clone());
            }
            Ok(())
        }
    }

    /// Whether a forwarded Lean caller's message scope is suspended above `self.messages`
    /// (`messages::enter`), so `self.messages.lean == None` falls back to `caller.get(rt)`.
    pub(in crate::elab) fn has_suspended_message_scope(&mut self) -> bool {
        Meta::<C>::loaded()
            && Meta::enter(self).is_some_and(|meta| meta.reentered() && meta.rt.host.message_scope.is_some())
    }

    /// The current message count in the enclosing command log, including a suspended Lean caller's
    /// log when `self.messages.lean` has not yet been materialized.
    pub(in crate::elab) fn current_msg_len(&mut self) -> usize {
        let local_len = self.messages.len();
        if self.messages.lean.is_some() || !Meta::<C>::loaded() {
            return local_len;
        }
        let Some(mut meta) = Meta::enter(self) else { return local_len };
        if !meta.reentered() {
            return local_len;
        }
        let Some(caller) = meta.rt.host.message_scope.clone() else {
            return local_len;
        };
        let rt = &mut meta.rt;
        caller.get(rt).and_then(|log| sequence::len(log.borrow())).unwrap_or(0)
    }

    /// When a suspended Lean caller's message scope is active, install an explicit empty Lean
    /// `MessageLog` on `self.messages.lean` so `current(rt)` and `has_errors` see an isolated Core
    /// log rather than the suspended caller's messages. Returns the installed empty log if created.
    pub(in crate::elab) fn init_isolated_lean_messages(&mut self) -> R<Option<LeanMessageLog>> {
        if !self.has_suspended_message_scope() {
            return Ok(None);
        }
        let Some(mut meta) = Meta::enter(self) else { return Ok(None) };
        let empty = lean_rt::calls::message_log_empty(&mut meta.rt)
            .map_err(|Trap(t)| crate::meta::Ex::error(t))?;
        drop(meta);
        let log = LeanMessageLog(empty);
        self.messages.lean = Some(log.clone());
        Ok(Some(log))
    }

    /// Splice logged message fragments into `self.messages` at their recorded indices (sorted non-decreasing),
    /// preserving Lean's `reported` prefix, `loggedKinds`, and native reported flags.
    pub(in crate::elab) fn splice_message_logs(&mut self, splices: Vec<(usize, MessageLog)>) -> R<()> {
        if splices.iter().all(|(_, l)| l.len() == 0) {
            return Ok(());
        }
        if let Some(orig_lean) = self.messages.lean.clone() {
            let mut meta = Meta::enter(self).expect("a Lean message log belongs to a live runtime");
            let rt = &mut meta.rt;
            let spliced = (|| {
                let empty = lean_rt::calls::message_log_empty(rt)?;
                let rep_len = sequence::reported_len(orig_lean.0.borrow())?;
                let orig_len = sequence::len(orig_lean.0.borrow())?;
                let mut merged = Obj::<lean::MessageLog>::new(
                    orig_lean.0.borrow().reported().to_owned(),
                    empty.borrow().unreported().to_owned(),
                    orig_lean.0.borrow().logged_kinds().to_owned(),
                );
                let mut cursor = rep_len;
                for (pos, log) in splices {
                    let target = pos.clamp(rep_len, orig_len);
                    while cursor < target {
                        let m = sequence::message_of(orig_lean.0.borrow(), cursor)?.to_owned();
                        merged = lean_rt::calls::message_log_add(rt, m, merged)?;
                        cursor += 1;
                    }
                    if let Some(splice_lean) = log.lean {
                        for i in 0..sequence::len(splice_lean.0.borrow())? {
                            let m = sequence::message_of(splice_lean.0.borrow(), i)?.to_owned();
                            merged = lean_rt::calls::message_log_add(rt, m, merged)?;
                        }
                    }
                }
                while cursor < orig_len {
                    let m = sequence::message_of(orig_lean.0.borrow(), cursor)?.to_owned();
                    merged = lean_rt::calls::message_log_add(rt, m, merged)?;
                    cursor += 1;
                }
                install(rt, merged.borrow())
            })();
            drop(meta);
            return spliced.map_err(|Trap(t)| crate::meta::Ex::error(t));
        }
        let orig_items: Vec<_> = self.messages.iter().cloned().collect();
        let rep_count = orig_items.iter().take_while(|m| m.reported).count();
        self.messages.truncate(0);
        let mut cursor = 0usize;
        for (pos, log) in splices {
            let target = pos.clamp(rep_count, orig_items.len());
            while cursor < target {
                self.messages.push_shared(orig_items[cursor].clone());
                cursor += 1;
            }
            for m in log.iter() {
                self.messages.push_shared(m.clone());
            }
        }
        while cursor < orig_items.len() {
            self.messages.push_shared(orig_items[cursor].clone());
            cursor += 1;
        }
        Ok(())
    }

    /// Append the unreported warnings from an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_warning_messages(&mut self, branch: MessageLog) -> R<()> {
        if !branch.iter().any(|m| m.severity == Severity::Warning) {
            return Ok(());
        }
        if let Some(log) = &branch.lean {
            let mut meta = Meta::enter(self).expect("a Lean message log belongs to a live runtime");
            let rt = &mut meta.rt;
            let appended = (|| {
                let original = current(rt)?;
                let warnings = lean_rt::calls::message_log_warnings(rt, log.0.clone())?;
                let merged = lean_rt::calls::message_log_append(rt, original, warnings)?;
                install(rt, merged.borrow())
            })();
            drop(meta);
            appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
        } else {
            for m in branch.iter().filter(|m| m.severity == Severity::Warning) {
                self.messages.push_shared(m.clone());
            }
            Ok(())
        }
    }
}

lean_rt::prim! {
    /// `Leap.currentMessages : BaseIO MessageLog`.
    pub(super) fn current_prim[C: Core](rt: MetaHost<C>, _w: lean_rt::typed::Erased) -> Obj<lean::MessageLog> {
        current(rt)
    }
}

pub(in crate::elab) fn has_errors<C: Core>(el: &mut Elab<C>) -> R<bool> {
    if el.messages.lean.is_some() { return Ok(el.messages.has_errors()); }
    if Meta::<C>::loaded() && let Some(mut meta) = Meta::enter(el)
        && meta.reentered() && let Some(caller) = meta.rt.host.message_scope.clone()
    {
        let rt = &mut meta.rt;
        let result = caller.get(rt).and_then(|log| lean_rt::calls::message_log_has_errors(rt, log.borrow()));
        return result.map_err(|Trap(text)| crate::meta::Ex::error(text));
    }
    Ok(el.messages.has_errors())
}

/// Lean's message `message` (borrowed), logged in `environment`, for the native log, one Lean's log has `reported` or
/// not.
fn render<C: Core>(
    rt: &mut Rt<MetaHost<C>>, msg: Ref<'_, LeanMsg>, environment: &Rc<LiveEnvironment>, reported: bool,
) -> RuntimeResult<Rc<Message>> {
    let parts = lean_rt::calls::message_parts(rt, msg.to_owned())?;
    // `(severity, line, column, end position?, error name?, isSilent)`.
    let nat = |n: Ref<'_, Nat>| n.to_machine().ok_or_else(|| Trap("message position out of range".into()));
    let parts = parts.borrow();
    let (severity, rest) = (parts.fst(), parts.snd());
    let (line, rest) = (nat(rest.fst())?, rest.snd());
    let (column, rest) = (nat(rest.fst())?, rest.snd());
    let end = match rest.fst().get() { Some(p) => Some((nat(p.fst())?, nat(p.snd())?)), None => None };
    let rest = rest.snd();
    let name = rest.fst().get().map(|n| n.as_str().to_owned());
    let silent = rest.snd().erase().unbox() != 0;
    let severity = match severity.small() {
        Some(0) => Severity::Information, Some(1) => Severity::Warning, Some(2) => Severity::Error,
        _ => return Err(Trap("invalid MessageSeverity".into())),
    };
    let flags = extract_message_flags(msg);
    let lean = Some(LeanMessage { message: msg.to_owned(), environment: Some(environment.clone()).into() });
    Ok(Rc::new(Message { severity, line, column, end, name, silent, flags, text: Default::default(), lean, reported }))
}

/// Whether a Lean `Name` is the dot-separated string components `parts` (outermost first).
fn lean_name_matches(mut n: Ref<'_, lean::Name>, parts: &[&str]) -> bool {
    for &part in parts.iter().rev() {
        let lean::NameView::Str(x) = n.view() else { return false };
        if x.str().as_str() != part {
            return false;
        }
        n = x.pre();
    }
    n.is_scalar()
}

/// Extract `keepFullRange` and `MessageData` diagnostic tags (`Tactic.unsolvedGoals`,
/// `goalsAccomplished`, `Lean.Linter.deprecatedAttr`, `linter.unusedVariables`) from a `Lean.Message`.
fn extract_message_flags(message: Ref<'_, lean::BaseMessage<lean::MessageData>>) -> crate::elab::log::MessageFlags {
    use crate::elab::log::MessageFlags;
    use lean::MessageDataView as D;
    let mut flags = MessageFlags { keep_full_range: message.keep_full_range(), ..Default::default() };
    let mut stack = vec![message.data()];
    let mut steps = 0usize;
    while let Some(node) = stack.pop() {
        if steps >= 4096 {
            continue;
        }
        steps += 1;
        match node.view() {
            D::OfWidget(d) => stack.push(d.field1()),
            D::WithContext(d) => stack.push(d.field1()),
            D::WithNamingContext(d) => stack.push(d.field1()),
            D::Nest(d) => stack.push(d.field1()),
            D::OfOriginatingSyntax(d) => stack.push(d.field1()),
            D::Group(d) => stack.push(d.field0()),
            D::Compose(d) => {
                stack.push(d.field1());
                stack.push(d.field0());
            }
            D::Tagged(d) => {
                let name = d.field0();
                if lean_name_matches(name, &["Tactic", "unsolvedGoals"]) {
                    flags.unsolved_goals = true;
                } else if lean_name_matches(name, &["goalsAccomplished"]) {
                    flags.goals_accomplished = true;
                } else if lean_name_matches(name, &["Lean", "Linter", "deprecatedAttr"]) {
                    flags.deprecated = true;
                } else if lean_name_matches(name, &["linter", "unusedVariables"]) {
                    flags.unused_variable = true;
                } else if lean_name_matches(name, &["hasSorry"]) {
                    flags.has_sorry = true;
                }
                stack.push(d.field1());
            }
            D::Trace(d) => {
                stack.push(d.msg());
                stack.extend(d.children().iter());
            }
            D::OfFormatWithInfos(_) | D::OfGoal(_) | D::OfLazy(_) => {}
        }
    }
    flags
}

/// Format the texts of the native log's messages that have none yet (`Leap.messageText`), as Lean formats a logged
/// message only when it is reported: a message a backtracking point drops is never formatted. Each is formatted in the
/// live environment it was logged in, which its environment objects read as they did then, as Lean's message keeps
/// its environment value. A formatter that fails leaves its error as the text, as `messageText` does for an `IO` error.
pub(super) fn render_texts<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let unrendered: Vec<Rc<Message>> = rt.elab().messages.iter().filter(|m| m.text.get().is_none()).cloned().collect();
    for m in unrendered {
        let lean = m.lean.as_ref().expect("a message without text is Lean's");
        let environment = lean.environment.take().expect("an unformatted message keeps its environment");
        let text = environment.with(rt, |rt| lean_rt::calls::message_text(rt, lean.message.clone(), Erased));
        let text = match text {
            Ok(text) => text.borrow().as_str().to_owned(),
            Err(Trap(e)) => e,
        };
        m.text.set(text).expect("the message's text is unset");
    }
}

/// Lean's `MessageLog` as the native log mirrors it: `reported ++ unreported`, two `PersistentArray`s.
mod sequence {
    use lean_rt::interp::{R, Trap};
    use lean_rt::obj::*;
    use lean_rt::view::Nat;
    use lean_rt::views::{self as lean, PersistentArrayNodeView as NodeView};

    type Message = lean::BaseMessage<lean::MessageData>;
    type Pa<'a> = Ref<'a, lean::PersistentArray<Message>>;
    type Node<'a> = Ref<'a, lean::PersistentArrayNode<Message>>;

    const BRANCH_BITS: usize = 5;
    const MASK: usize = (1 << BRANCH_BITS) - 1;

    fn small(n: Ref<'_, Nat>, what: &str) -> R<usize> {
        n.to_machine().ok_or_else(|| Trap(format!("message log {what} out of range")))
    }
    fn size(pa: Pa) -> R<usize> { small(pa.size(), "size") }
    fn tail_offset(pa: Pa) -> R<usize> { small(pa.tail_off(), "tail offset") }

    /// Element `i` of a `PersistentArray`.
    fn get<'a>(pa: Pa<'a>, i: usize) -> R<Ref<'a, Message>> {
        let at = |xs: Ref<'a, lean_rt::view::Array<Message>>, i| xs.get(i).ok_or_else(|| Trap("message log index out of range".into()));
        let offset = tail_offset(pa)?;
        if i >= offset { return at(pa.tail(), i - offset); }
        let (mut node, mut shift) = (pa.root(), pa.shift());
        loop {
            match node.view() {
                NodeView::Node(n) => {
                    node = n.cs().get((i >> shift) & MASK).ok_or_else(|| Trap("message log index out of range".into()))?;
                    shift -= BRANCH_BITS;
                }
                NodeView::Leaf(l) => return at(l.vs(), i & MASK),
            }
        }
    }

    /// How many leading elements, of the first `limit`, the trees `a` and `b` (both at `shift`) share. Physically
    /// equal subtrees are not visited.
    fn tree_prefix(a: Node, b: Node, shift: usize, limit: usize) -> usize {
        if a.same(b) || limit == 0 { return limit; }
        match (a.view(), b.view()) {
            (NodeView::Leaf(x), NodeView::Leaf(y)) => x.vs().iter().zip(y.vs().iter()).take(limit).take_while(|(p, q)| p.same(*q)).count(),
            (NodeView::Node(x), NodeView::Node(y)) => {
                let span = 1 << shift;
                let mut shared = 0;
                for (p, q) in x.cs().iter().zip(y.cs().iter()) {
                    let want = (limit - shared).min(span);
                    if want == 0 { break; }
                    let got = tree_prefix(p, q, shift - BRANCH_BITS, want);
                    shared += got;
                    if got < want { break; }
                }
                shared
            }
            _ => 0,
        }
    }

    /// How many leading elements the `PersistentArray`s `a` and `b` share: subtrees they share physically are
    /// skipped, so an array grown from another by pushes compares in logarithmic time.
    fn array_prefix(a: Pa, b: Pa) -> R<usize> {
        if a.same(b) { return size(a); }
        let limit = tail_offset(a)?.min(tail_offset(b)?);
        let (mut ra, mut sa, mut rb, mut sb) = (a.root(), a.shift(), b.root(), b.shift());
        // The deeper tree's leftmost subtree at the other's height holds the same leading elements.
        fn first(n: Node<'_>) -> R<Node<'_>> {
            match n.view() {
                NodeView::Node(n) => n.cs().get(0).ok_or_else(|| Trap("an empty message log node".into())),
                NodeView::Leaf(_) => Err(Trap("a message log leaf above its height".into())),
            }
        }
        while sa > sb { ra = first(ra)?; sa -= BRANCH_BITS; }
        while sb > sa { rb = first(rb)?; sb -= BRANCH_BITS; }
        let mut shared = if limit == 0 { 0 } else { tree_prefix(ra, rb, sa, limit) };
        if shared < limit { return Ok(shared); }
        let end = size(a)?.min(size(b)?);
        while shared < end && get(a, shared)?.same(get(b, shared)?) { shared += 1; }
        Ok(shared)
    }

    /// How many of a `MessageLog`'s (borrowed) messages are reported.
    pub(super) fn reported_len(l: Ref<'_, lean::MessageLog>) -> R<usize> { size(l.reported()) }

    /// The length of a `MessageLog` (borrowed).
    pub(super) fn len(l: Ref<'_, lean::MessageLog>) -> R<usize> {
        add_sizes(size(l.reported())?, size(l.unreported())?)
    }

    fn add_sizes(a: usize, b: usize) -> R<usize> {
        a.checked_add(b).ok_or_else(|| Trap("message log size out of range".into()))
    }

    pub(super) fn message_of<'a>(l: Ref<'a, lean::MessageLog>, i: usize) -> R<Ref<'a, Message>> {
        let n = size(l.reported())?;
        if i < n { get(l.reported(), i) } else { get(l.unreported(), i - n) }
    }

    /// How many leading messages the logs `a` and `b` (borrowed) share.
    pub(super) fn prefix(a: Ref<'_, lean::MessageLog>, b: Ref<'_, lean::MessageLog>) -> R<usize> {
        let (ra, rb) = (a.reported(), b.reported());
        if ra.same(rb) { return add_sizes(size(ra)?, array_prefix(a.unreported(), b.unreported())?); }
        let shared = array_prefix(ra, rb)?;
        if shared < size(ra)? && shared < size(rb)? { return Ok(shared); }
        // One log's reported messages continue in the other's unreported ones (`markAllReported`, say).
        let len = |l: Ref<'_, lean::MessageLog>| add_sizes(size(l.reported())?, size(l.unreported())?);
        let end = len(a)?.min(len(b)?);
        for i in shared..end {
            if !message_of(a, i)?.same(message_of(b, i)?) { return Ok(i); }
        }
        Ok(end)
    }
}

/// Format a message using its saved Lean contexts. Assignments made by recovery in the
/// current native context are outside the formatter's reader.
pub(super) fn format_message<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> RuntimeResult<u64> {
    if !rt.host.has_elab() || rt.host.formatting_message {
        return rt.fallback(args);
    }
    // A thrown error shares the caller's contexts. Freeze its terms with
    // the live variable names before formatting switches to independent
    // bindings. Unobserved errors never copy the caller's assignment maps.
    use lean_rt::typed::Arg;
    rt.resolve_current_head()?;
    let mut words = smallvec::SmallVec::<[u64; 4]>::from_slice(args);
    let mut owned = smallvec::SmallVec::<[Obj; 4]>::new();
    for (i, word) in words.iter_mut().enumerate() {
        if let Some(value) = rt.object_arg(args, i) {
            let value = env::retain_value(rt, value)?;
            *word = value.borrow().word();
            owned.push(value);
        }
    }
    rt.host.formatting_message = true;
    let result = state::isolated_metavariables(rt, |rt| rt.fallback(&words));
    rt.host.formatting_message = false;
    rt.host.format_names = Default::default();
    result
}

/// Whether `obj` is or wraps a recorded synchronous `addDecl` kernel-refusal `MessageData` (or an
/// `Exception.error` holding one). Bounded recursion over `Lean.Exception` / `Lean.MessageData` wrappers.
fn match_sync_kernel_refusal(obj: Ref<'_>, targets: &[(Obj, String)], depth: usize) -> Option<String> {
    if depth > 16 || obj.is_scalar() {
        return None;
    }
    for (target, reason) in targets {
        if obj.same(target.borrow()) {
            return Some(reason.clone());
        }
    }
    let ObjKind::Ctor(tag) = obj.object_kind() else {
        return None;
    };
    let n = obj.num_objs();
    match (tag, n) {
        // `Exception.error ref msg` (0, 2) and `MessageData` wrappers carrying one child at field 1:
        // `ofWidget` (2), `withContext` (3), `withNamingContext` (4), `nest` (5), `tagged` (8),
        // `trace` (9, 3 fields), `ofOriginatingSyntax` (11).
        (0 | 2 | 3 | 4 | 5 | 8 | 11, 2) | (9, 3) => match_sync_kernel_refusal(obj.field(1), targets, depth + 1),
        // `MessageData.group msg` (6, 1).
        (6, 1) => match_sync_kernel_refusal(obj.field(0), targets, depth + 1),
        // `MessageData.compose m1 m2` (7, 2).
        (7, 2) => match_sync_kernel_refusal(obj.field(0), targets, depth + 1)
            .or_else(|| match_sync_kernel_refusal(obj.field(1), targets, depth + 1)),
        _ => None,
    }
}

/// Observe `Lean.Elab.logException` when a synchronous `addDecl` kernel refusal occurred in the
/// current command, scoping `log_at_kernel_refusal` around the original IR call.
pub(super) fn observe_log_exception<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> RuntimeResult<u64> {
    if !rt.host.has_elab() || rt.host.sync_kernel_refusals.is_empty() {
        return rt.fallback(args);
    }
    let matched = (0..args.len()).find_map(|i| {
        let obj = rt.object_arg(args, i)?;
        match_sync_kernel_refusal(obj, &rt.host.sync_kernel_refusals, 0)
    });
    let Some(reason) = matched else {
        return rt.fallback(args);
    };
    let prev = rt.host.log_at_kernel_refusal.replace(reason);
    let out = rt.fallback(args);
    rt.host.log_at_kernel_refusal = prev;
    out
}

/// Observe `Lean.logAt` at error severity (`MessageSeverity.error` = 2) when a synchronous `addDecl`
/// kernel refusal occurred in the current command, scoping `log_at_kernel_refusal` around the IR call.
pub(super) fn observe_log_at<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> RuntimeResult<u64> {
    if !rt.host.has_elab() || rt.host.sync_kernel_refusals.is_empty() {
        return rt.fallback(args);
    }
    let matched = (0..args.len()).find_map(|i| {
        let obj = rt.object_arg(args, i)?;
        let reason = match_sync_kernel_refusal(obj, &rt.host.sync_kernel_refusals, 0)?;
        Some((i, reason))
    });
    let Some((idx, reason)) = matched else {
        return rt.fallback(args);
    };
    let is_error = match rt.object_arg(args, idx + 1) {
        Some(o) => o.is_scalar() && o.unbox() == 2,
        None => args.get(idx + 1) == Some(&2),
    };
    if !is_error {
        return rt.fallback(args);
    }
    let prev = rt.host.log_at_kernel_refusal.replace(reason);
    let out = rt.fallback(args);
    rt.host.log_at_kernel_refusal = prev;
    out
}

/// When `Lean.logAt` checks `MessageData.hasSyntheticSorry` on an error carrying a synchronous kernel refusal
/// and suppresses the diagnostic (`true`), record the refusal so the build still fails without altering stock
/// message output.
pub(super) fn observe_has_synthetic_sorry<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> RuntimeResult<u64> {
    let out = rt.fallback(args)?;
    if out != 0 && rt.host.has_elab() && let Some(reason) = rt.host.log_at_kernel_refusal.clone() {
        rt.elab().messages.push_suppressed_kernel_refusal(reason);
    }
    Ok(out)
}

/// When `CoreM.logMessage` or `CommandElabM.logMessage` checks `MessageData.hasTag` under `suppressElabErrors`
/// on an error carrying a synchronous kernel refusal and suppresses it (`false`), record the refusal so the
/// build still fails without altering stock message output.
pub(super) fn observe_has_tag<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> RuntimeResult<u64> {
    let depth = rt.host.has_tag_depth;
    rt.host.has_tag_depth = depth + 1;
    let out = rt.fallback(args);
    rt.host.has_tag_depth = depth;
    let out = out?;
    if depth == 0 && out == 0 && rt.host.has_elab() && let Some(reason) = rt.host.log_at_kernel_refusal.clone() {
        rt.elab().messages.push_suppressed_kernel_refusal(reason);
    }
    Ok(out)
}

/// Make `log` (borrowed) the native log's Lean log. The messages it shares with the current Lean log, in order from
/// the start, keep their native entries; each later one is retained and rendered.
fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, log: Ref<'_, lean::MessageLog>) -> RuntimeResult<()> {
    let mut updated = rt.elab().messages.clone();
    let shared = match &updated.lean {
        Some(previous) => {
            let prev_rep = sequence::reported_len(previous.0.borrow())?;
            let next_rep = sequence::reported_len(log)?;
            let cap = if prev_rep == next_rep { updated.len() } else { prev_rep.min(next_rep).min(updated.len()) };
            sequence::prefix(previous.0.borrow(), log)?.min(cap)
        }
        None => 0,
    };
    updated.truncate(shared);
    // A log's messages are its only parts that can hold declaration-local handles: lazy printers can close over them,
    // including through a saved metavariable context.
    let mut log = log.to_owned();
    let environment = logging_environment(rt);
    for i in shared..sequence::len(log.borrow())? {
        let message = sequence::message_of(log.borrow(), i)?.to_owned();
        let kept = env::publish_value(rt, message.borrow())?;
        if !kept.borrow().same(message.borrow()) {
            let index = Obj::<Nat>::of_u64(i as u64);
            log = lean_rt::calls::set_message(rt, log, index.borrow(), kept.clone())?;
        }
        updated.push_shared(render(rt, kept.borrow(), &environment, i < sequence::reported_len(log.borrow())?)?);
    }
    updated.lean = Some(LeanMessageLog(log));
    rt.elab().messages = updated;
    Ok(())
}

lean_rt::prim! {
    pub(super) fn render_captured_prim[C: Core](rt: MetaHost<C>, render: Obj, ctx: Obj, _w: lean_rt::typed::Erased) -> Obj {
        state::isolated(rt, |rt| {
            let result: Obj = rt.apply_obj(render, [ctx, Obj::scalar(0)])?;
            env::retain_value(rt, result.borrow())
        })
    }
}

lean_rt::prim! {
    /// `Leap.currentSnapshotTasks : BaseIO (Array (SnapshotTask SnapshotTree))`.
    pub(super) fn current_snapshot_tasks_prim[C: Core](rt: MetaHost<C>, _w: lean_rt::typed::Erased) -> Obj<Tasks> {
        current_snapshot_tasks(rt)
    }
}

lean_rt::prim! {
    /// `Leap.deferInfoReport report : BaseIO Unit`.
    pub(super) fn defer_info_report_prim[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LeapDeferInfoReport => (action, _w) -> Obj {
        let report = InfoReport {
            action: env::publish_value(rt, action.borrow())?,
            environment: logging_environment(rt),
        };
        rt.elab().messages.info_report = Some(Rc::new(report));
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `Leap.commitSnapshotTasks (initial final) : BaseIO Unit`.
    pub(super) fn commit_snapshot_tasks_prim[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LeapCommitSnapshotTasks => (initial, last, _w) -> Obj {
        if !initial.borrow().same(last.borrow()) {
            rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(last));
        }
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `Leap.commitMessages (initial final) : BaseIO Unit`.
    pub(super) fn commit_prim[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LeapCommitMessages => (initial, last, _w) -> Obj {
        // Governs only the cost of importing a new immutable value. Equal contents at two addresses
        // take the same path as a changed log and produce the same messages.
        if !initial.borrow().same(last.borrow()) {
            install(rt, last.borrow())?;
        }
        Ok(Obj::scalar(0))
    }
}

/// The text of `msg`: a Lean exception's formatted on first use (`StructuredMessage::text`).
pub(super) fn error_text<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, msg: &'a crate::meta::ErrMsg) -> &'a str {
    msg.text_or_format(|data| data.text(rt))
}

/// What `ex` says, for a failure that is not an elaboration error (a diagnostic's renderer that threw, a trace).
pub(super) fn ex_text<C: Core>(rt: &mut Rt<MetaHost<C>>, ex: &crate::meta::Ex) -> String {
    match ex.message() {
        Some(msg) => error_text(rt, msg).to_owned(),
        None => format!("{ex:?}"),
    }
}

/// The live environment a message logged now is formatted in: a Lean exception's that native code logs, the one it was
/// thrown in; else the current one.
fn logging_environment<C: Core>(rt: &mut Rt<MetaHost<C>>) -> Rc<LiveEnvironment> {
    match &rt.host.thrown_environment {
        Some(environment) => environment.clone(),
        None => Rc::new(LiveEnvironment::capture(&mut rt.host.exts)),
    }
}

/// Run `log`, which logs `data`'s message, with its messages formatted in the environment `data` was thrown in.
pub(super) fn logging<C: Core, T>(rt: &mut Rt<MetaHost<C>>, data: &StructuredMessage, log: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let outer = std::mem::replace(&mut rt.host.thrown_environment, data.environment());
    let out = log(rt);
    rt.host.thrown_environment = outer;
    out
}

pub(super) fn append<C: Core>(rt: &mut Rt<MetaHost<C>>, message: Ref<'_, LeanMsg>) -> RuntimeResult<()> {
    let old = current(rt)?;
    let new = lean_rt::calls::message_log_add(rt, message.to_owned(), old)?;
    // On a callback's first write its caller can already have messages of its own.
    if rt.host.message_scope.is_some() && rt.elab().messages.lean.is_none() {
        return install(rt, new.borrow());
    }
    let environment = logging_environment(rt);
    let item = render(rt, message, &environment, false)?;
    let log = &mut rt.elab().messages;
    log.push_shared(item);
    log.lean = Some(LeanMessageLog(new));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, syntax::{Info, Node, Syntax}};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn projection_error_keeps_the_inference_telescope_and_unsolved_type() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::meta::{Ctx, Meta as Native};
            use crate::meta::msg_data::MsgData;
            use crate::expr::{BI, E};
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            el.command.scope.options.push(("pp.raw".into(), "true".into()));
            diagnostic_file(&mut el, "Projection.lean", "example").unwrap();
            let ty = el.m.new_type_mvar();
            let E::MVar(id) = el.m.st.get(ty) else { unreachable!() };
            let name = el.m.n("operand");
            let operand = el.m.push_local(name, ty, None, BI::Default, false);
            let struct_name = el.m.n("Prod");
            let proj = el.m.st.proj(struct_name, 0, operand);
            let expected = el.message_from_parts(vec![
                MsgData::Text("invalid projection".into()), MsgData::Indent(proj),
                MsgData::Text("\nfrom type".into()), MsgData::Indent(ty),
            ]);
            let Ok(actual) = el.m.infer(proj).unwrap_err().into_error() else { panic!("expected projection error") };
            {
                let data = actual.structure().expect("structured projection error");
                let message = data.0.borrow();
                let Diagnostic::Native(reader, msg) = &*message else { panic!("expected native diagnostic") };
                let roots = msg.roots(el.m.st());
                let ctx = reader.project(&mut el.m, &roots);
                assert_eq!(ctx.local, el.m.lctx());
                assert!(ctx.variables.exprs.iter().any(|(i, _, val, _)| *i == id && val.is_none()));
            }
            el.m.set_lctx(Ctx(0));
            let prop = el.m.st.prop();
            el.m.assign(id, prop);
            el.log_at(&Syntax::missing(), Severity::Error, expected).unwrap();
            el.log_at(&Syntax::missing(), Severity::Error, actual).unwrap();
            let first = el.messages.iter().next().unwrap().clone();
            let (errors, rendered_at_end) = el.report_command(|_| first.text.get().is_some());
            assert!(!rendered_at_end);
            assert_eq!(first.text(), errors[0]);
            assert_eq!(errors.len(), 2);
            assert!(errors[0].contains("invalid projection"), "{}", errors[0]);
            assert_eq!(errors[0], errors[1]);
            assert_eq!(el.m.assignment(id), Some(prop));
            assert_eq!(el.m.lctx(), Ctx(0));
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn delayed_native_message_keeps_expression_and_universe_assignments() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::meta::{LeanThrow, MKind, Msg};
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            // The fixture has an empty environment; raw printing needs only the captured expressions.
            el.command.scope.options.push(("pp.raw".into(), "true".into()));
            diagnostic_file(&mut el, "Capture.lean", "test").unwrap();
            let prop = el.m.st.prop();
            let u = el.m.new_lmvar();
            let crate::level::LNode::MVar(uid) = el.m.st.lv.get(u) else { unreachable!() };
            let sort = el.m.st.sort(u);
            let var = el.m.new_mvar(sort, MKind::Natural);
            let crate::expr::E::MVar(id) = el.m.st.get(var) else { unreachable!() };
            let capture = |el: &mut Elab<Native>| el.structured_message("annotation mismatch".to_owned(),
                Msg::Throw { lean: LeanThrow::IntroAnnotation, args: vec![var, sort, prop] });
            let record = |el: &mut Elab<Native>, msg: crate::meta::ErrMsg| {
                assert!(msg.structure().is_some(), "{msg:?}");
                el.log_at(&Syntax::missing(), Severity::Error, msg).unwrap();
                el.command_logged_errors().pop().unwrap()
            };
            let early = capture(&mut el);
            let across_reset = capture(&mut el);
            let wrapped = el.with_rewrite_diagnostic(across_reset.clone(), "Leap.withInstancesNote", &[sort]);
            assert!(matches!(&*across_reset.structure().unwrap().0.borrow(), Diagnostic::Deferred(_)));
            let capture_before = capture(&mut el);
            let unassigned = record(&mut el, capture_before);
            let base = el.m.save();
            let one = el.m.st.lv.succ(crate::level::Level(0));
            el.m.lassign_set(uid, one);
            let with_level = capture(&mut el);
            let capture_level = capture(&mut el);
            let assigned_level = record(&mut el, capture_level);
            el.m.assign(id, prop);
            let late = capture(&mut el);
            let across_rollback = capture(&mut el);
            let capture_both = capture(&mut el);
            let assigned_both = record(&mut el, capture_both);
            assert_ne!(unassigned, assigned_level);
            assert_ne!(assigned_level, assigned_both);
            assert_eq!(record(&mut el, early.clone()), unassigned);
            assert_eq!(record(&mut el, with_level), assigned_level);
            assert_eq!(record(&mut el, late), assigned_both);
            assert_eq!(el.m.assignment(id), Some(prop));
            let assigned = el.m.lassignment(uid).unwrap();
            let crate::level::LNode::Succ(zero) = el.m.st.lv.get(assigned) else { panic!("expected universe one") };
            assert_eq!(el.m.st.lv.get(zero), crate::level::LNode::Zero);
            el.m.restore(base);
            assert_eq!(el.m.assignment(id), None);
            assert_eq!(el.m.lassignment(uid), None);
            assert_eq!(record(&mut el, across_rollback), assigned_both);
            el.reset();
            assert_eq!(record(&mut el, wrapped), unassigned);
            assert_eq!(record(&mut el, across_reset), unassigned);
            assert_eq!(record(&mut el, early), unassigned);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn native_log_uses_lean_file_positions_options_and_forwarding() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            diagnostic_file(&mut el, "Diagnostic.lean", "α\nβγz").unwrap();
            let r = Syntax::with_info(Node::Atom("z".into()), Info::Synth { pos: 7, end: 8, canonical: true });
            let err = el.with_ref(&r, |_| crate::meta::err::<()>("term failed")).unwrap_err();
            el.command.scope.options.push(("warningAsError".into(), "true".into()));
            el.with_ref(&r, |el| el.log_at(&Syntax::missing(), Severity::Warning, "warning".into())).unwrap();

            let mut meta = Meta::enter(&mut el).unwrap();
            let rt = &mut meta.rt;
            let spec = frame::spec(rt, frame::FrameIn {
                lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<lean_rt::views::Syntax>::missing(), command: false,
            }).unwrap();
            let state = lean_rt::calls::frame_spec_core_state(rt, spec.borrow(), Erased).unwrap();
            let cell = rt.new_ref(state);
            let caller = Caller::Core(cell.clone());
            let before = current(rt).unwrap();
            let saved = enter(rt, Caller::Core(cell.clone()));
            assert!(current(rt).unwrap().borrow().same(before.borrow()));
            assert!(rt.elab().has_errors().unwrap());
            let rows = lean_rt::calls::message_log_to_array(rt, before.borrow()).unwrap();
            assert_eq!(rows.borrow().len(), 1);

            let checkpoint = rt.elab().save_elab();
            let reported = lean_rt::calls::message_log_mark_all_reported(rt, before.clone()).unwrap();
            install(rt, reported.borrow()).unwrap();
            assert!(rt.elab().has_errors().unwrap());
            let now = current(rt).unwrap();
            let rows = lean_rt::calls::message_log_to_array(rt, now.borrow()).unwrap();
            assert_eq!(rows.borrow().len(), 0);
            let empty = lean_rt::calls::message_log_empty(rt).unwrap();
            install(rt, empty.borrow()).unwrap();
            assert!(!rt.elab().has_errors().unwrap());
            rt.elab().restore_elab(&checkpoint);
            assert!(current(rt).unwrap().borrow().same(before.borrow()));
            rt.elab().log_exception(err).unwrap();
            let after = current(rt).unwrap();
            leave(rt, saved).unwrap();
            assert!(caller.get(rt).unwrap().borrow().same(after.borrow()));
            assert!(current(rt).unwrap().borrow().same(before.borrow()));

            install(rt, after.borrow()).unwrap();
            drop(meta);
            assert_eq!(el.command_logged_errors(), ["warning", "term failed"]);
            assert_eq!(el.take_module_messages(), ["2:2-2:3: error: warning", "2:2-2:3: error: term failed"]);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn thrown_message_stays_live_until_observed_or_frozen() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::expr::BI;
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            el.command.scope.options.push(("pp.raw".into(), "true".into()));
            diagnostic_file(&mut el, "Thrown.lean", "test").unwrap();

            let prop = el.m.st.prop();
            let local_x_name = el.m.n("local_x");
            let local_x = el.m.push_local(local_x_name, prop, None, BI::Default, false);

            let (surviving, from_isolated, expected_surviving, expected_isolated) = {
                let mut meta = Meta::enter(&mut el).unwrap();
                let rt = &mut meta.rt;

                let x_handle = boundary::lean_expr(&mut rt.host, local_x);
                assert!(matches!(handles::kind_of(x_handle.borrow().erase()), Some((handles::K_EXPR, handles::HandleSlot::Local(_)))));
                let x_msg_data = lean_rt::calls::message_data_of_expr(rt, x_handle.clone()).unwrap();

                // A discarded backtracking exception stays LiveThrown without copying and is pruned on drop.
                let discarded = StructuredMessage::thrown(rt, x_msg_data.borrow()).unwrap();
                assert!(matches!(&*discarded.0.borrow(), Diagnostic::LiveThrown(..)));
                assert!(rt.elab().pending_diagnostics.has_live());
                drop(discarded);
                assert!(!rt.elab().pending_diagnostics.has_live());

                // A surviving exception stays LiveThrown until observed or frozen at declaration teardown.
                let surviving = StructuredMessage::thrown(rt, x_msg_data.borrow()).unwrap();
                assert!(matches!(&*surviving.0.borrow(), Diagnostic::LiveThrown(..)));

                // Formatting a second copy while live gives the baseline expected output.
                let observed_live = StructuredMessage::thrown(rt, x_msg_data.borrow()).unwrap();
                let expected_surviving = observed_live.text(rt);
                assert!(matches!(&*observed_live.0.borrow(), Diagnostic::Thrown(..)));
                assert!(matches!(&*surviving.0.borrow(), Diagnostic::LiveThrown(..)));

                // A thrown exception escaping `state::isolated` is materialized before `isolated`'s handles die.
                let (from_isolated, expected_isolated) = state::isolated(rt, |rt| {
                    let p = rt.elab().m.st.prop();
                    let inner_mvar = rt.elab().m.new_mvar(p, crate::meta::MKind::Natural);
                    let m_handle = boundary::lean_expr(&mut rt.host, inner_mvar);
                    assert!(matches!(handles::kind_of(m_handle.borrow().erase()), Some((_, handles::HandleSlot::Local(_)))));
                    let m_msg_data = lean_rt::calls::message_data_of_expr(rt, m_handle.clone())?;
                    let msg = StructuredMessage::thrown(rt, m_msg_data.borrow())?;
                    assert!(matches!(&*msg.0.borrow(), Diagnostic::LiveThrown(..)));
                    let expected = StructuredMessage::thrown(rt, m_msg_data.borrow())?.text(rt);
                    Ok((msg, expected))
                }).unwrap();
                assert!(matches!(&*from_isolated.0.borrow(), Diagnostic::Thrown(..)));
                assert!(matches!(&*surviving.0.borrow(), Diagnostic::LiveThrown(..)));
                (surviving, from_isolated, expected_surviving, expected_isolated)
            };

            // Declaration teardown freezes surviving LiveThrown diagnostics before `m.reset()` / `hs.end_declaration()`.
            el.reset();
            assert!(matches!(&*surviving.0.borrow(), Diagnostic::Thrown(..)));

            let mut meta = Meta::enter(&mut el).unwrap();
            let rt = &mut meta.rt;
            assert_eq!(surviving.text(rt), expected_surviving);
            assert_eq!(from_isolated.text(rt), expected_isolated);
            assert!(!expected_surviving.is_empty());
            assert!(!expected_isolated.is_empty());
        }).unwrap().join().unwrap();
    }
}
