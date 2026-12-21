//! Native trace sites keep Lean's contextual messages until the enclosing command logs them.
#![forbid(unsafe_code)]
use super::*;
use crate::expr::{BI, Expr};
use crate::name::Name;
use crate::syntax::Syntax;
use lean_rt::views as lean;

pub(super) fn begin_profile<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<()> {
    // SAFETY: the header's `Options`, owned.
    let opts = options::header(rt)?;
    let out = lean_rt::calls::begin_frontend_profile(rt, opts, lean_rt::typed::Erased)?;
    io_value(rt, out, "start the frontend profile").map(drop)
}

pub(crate) fn finish_profile<C: Core>(elab: &mut Elab<C>, name: &str) -> Result<(), String> {
    let Some(mut meta) = Meta::enter(elab) else { return Ok(()) };
    let rt = &mut meta.rt;
    // The server prints its URL before waiting for a request.
    let console = std::mem::replace(&mut rt.host.console_to_process, true);
    let result = (|| {
        let opts = options::caller(rt)?;
        let out = lean_rt::calls::finish_frontend_profile(rt, Obj::string_of(name), opts.borrow(), lean_rt::typed::Erased)?;
        io_value(rt, out, "export the frontend profile").map(drop)
    })();
    rt.host.console_to_process = console;
    drop(meta);
    result.map_err(|Trap(message)| message)
}

#[derive(Default)]
pub(in crate::elab) struct Traces(Option<Box<Captured>>);

/// The `TraceElem`s of the array `traces` a Lean run added, the current command's.
pub(super) fn retain_frame_traces<C: Core>(rt: &mut Rt<MetaHost<C>>, traces: Ref<'_, lean_rt::view::Array<lean::TraceElem>>) -> lean_rt::interp::R<()> {
    if traces.len() == 0 { return Ok(()); }
    let mut captured = rt.elab().traces.0.take().unwrap_or_default();
    let mut result = Ok(());
    for t in traces.iter() {
        match captured.objects.copy(rt, t) {
            Ok(copy) => captured.entries.push(copy),
            Err(e) => { result = Err(e); break; }
        }
    }
    rt.elab().traces.0 = Some(captured);
    result
}

/// Traces from a declaration elaborator belong to the calling command's trace state.
pub(super) fn with_command_traces<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T,
) -> lean_rt::interp::R<T> {
    let outer = std::mem::take(&mut rt.elab().traces);
    let outer_floor = std::mem::replace(&mut rt.elab().trace_floor, 0);
    let result = f(rt);
    rt.elab().trace_floor = outer_floor;
    if let Some(traces) = std::mem::replace(&mut rt.elab().traces, outer).0 {
        if !traces.entries.is_empty() {
            let entries = Obj::array_of(traces.entries.into_iter());
            state.take_with(rt, |rt, st| Ok((lean_rt::calls::append_native_command_traces(rt, st, entries.borrow())?, ())))?;
        }
    }
    Ok(result)
}

/// Traces from a tactic or term elaborator invoked from Lean belong to the calling Core state's trace state.
pub(super) fn with_core_traces<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T,
) -> lean_rt::interp::R<T> {
    let outer = std::mem::take(&mut rt.elab().traces);
    let outer_floor = std::mem::replace(&mut rt.elab().trace_floor, 0);
    let result = f(rt);
    rt.elab().trace_floor = outer_floor;
    if let Some(traces) = std::mem::replace(&mut rt.elab().traces, outer).0 {
        if !traces.entries.is_empty() {
            let entries = Obj::array_of(traces.entries.into_iter());
            state.take_with(rt, |rt, st| Ok((lean_rt::calls::append_native_meta_traces(rt, st, entries.borrow())?, ())))?;
        }
    }
    Ok(result)
}

#[derive(Default)]
struct Captured {
    entries: Vec<Obj<lean::TraceElem>>,
    objects: handles::Objects,
}

pub(in crate::elab) enum Field {
    Term(Syntax),
    Proj(Syntax, Name, Name),
    Source(Expr),
    Nested(Syntax, Vec<Expr>),
}

pub(in crate::elab) enum Node {
    Instance(Name, bool),
    Finalize,
    Field(Name, Expr),
    Defaults(Vec<(Name, bool)>),
}

pub(in crate::elab) trait TraceValue {
    fn expr(&self) -> Option<Expr>;
}
impl TraceValue for Expr { fn expr(&self) -> Option<Expr> { Some(*self) } }
impl TraceValue for () { fn expr(&self) -> Option<Expr> { None } }

pub(in crate::elab) struct TraceNode {
    class: &'static str,
    children: Vec<Obj<lean::TraceElem>>,
    value: Option<Expr>,
    failed: bool,
    start: u64,
    stop: u64,
}

impl TraceNode {
    /// Emit the parent in the current local context after collecting its children. Supply the
    /// returned expression for Lean's expression-specific `ExceptToTraceResult` instance.
    pub(in crate::elab) fn emit<C: Core>(mut self, el: &mut Elab<C>, parts: &[Part<'_>], value: Option<Expr>) -> crate::meta::R<()> {
        self.value = value;
        el.capture(self.class, parts, Some(self))
    }
}

pub(in crate::elab) enum Part<'a> {
    Text(&'a str),
    Name(Name),
    ConstName(Name),
    Names(&'a [Name]),
    Indent(Expr),
    Syntax(&'a Syntax),
    Binder(BI),
    Defaults(Vec<(Name, bool, Expr)>),
    Expr(Expr),
    Nest(Expr),
    InlineTrailing(Expr),
    View(&'a Syntax, Vec<Expr>),
    Expanded(Vec<(Name, Field)>),
    Values(&'a rustc_hash::FxHashMap<Name, Expr>),
    Default(Expr, &'a [Name]),
    Exception(&'a crate::meta::Ex),
    Syntaxes(&'a [Syntax]),
    Goal(u32),
    Exprs(&'a [Expr]),
}

impl Part<'_> {
    fn object<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<Obj<lean::LeapStructureTracePart>> {
        type P = lean::LeapStructureTracePart;
        let h = &mut rt.host;
        Ok(match *self {
            Self::Text(s) => Obj::<P>::text(Obj::string_of(s)),
            Self::Name(n) => Obj::<P>::name(syntax::lean_name_owned(h, n)),
            Self::ConstName(n) => Obj::<P>::const_name(syntax::lean_name_owned(h, n)),
            Self::Names(ns) => Obj::<P>::names(names(h, ns)),
            Self::Indent(e) => Obj::<P>::indent(boundary::lean_expr(h, e)),
            Self::Syntax(s) => Obj::<P>::stx(syntax::to_lean_owned(h, s)),
            Self::Binder(bi) => Obj::<P>::binder(handles::bi_byte(bi) as u8),
            Self::Defaults(ref ds) => {
                let ds: Vec<_> = ds.iter().map(|&(n, tactic, e)| {
                    let value = boundary::lean_expr(h, e);
                    let value = if tactic { Obj::<lean::StructFieldDefault>::auto_param(value) } else { Obj::<lean::StructFieldDefault>::opt_param(value) };
                    Obj::pair(syntax::lean_name_owned(h, n), value)
                }).collect();
                Obj::<P>::defaults(Obj::array_of(ds.into_iter()))
            }
            Self::Expr(e) => Obj::<P>::expr(boundary::lean_expr(h, e)),
            Self::Nest(e) => Obj::<P>::nest(boundary::lean_expr(h, e)),
            Self::InlineTrailing(e) => Obj::<P>::inline_trailing(boundary::lean_expr(h, e)),
            Self::View(stx, ref sources) => Obj::<P>::view_(syntax::to_lean_owned(h, stx), exprs(h, sources)),
            Self::Expanded(ref fields) => {
                type F = lean::LeapTraceField;
                let fs: Vec<_> = fields.iter().map(|(name, field)| {
                    let v = match field {
                        Field::Term(stx) => Obj::<F>::term(syntax::to_lean_owned(h, stx)),
                        Field::Proj(stx, parent, field) => Obj::<F>::proj(syntax::to_lean_owned(h, stx), syntax::lean_name_owned(h, *parent), syntax::lean_name_owned(h, *field)),
                        Field::Source(e) => Obj::<F>::source(boundary::lean_expr(h, *e)),
                        Field::Nested(stx, es) => Obj::<F>::nested(syntax::to_lean_owned(h, stx), exprs(h, es)),
                    };
                    Obj::pair(syntax::lean_name_owned(h, *name), v)
                }).collect();
                Obj::<P>::expanded(Obj::array_of(fs.into_iter()))
            }
            Self::Values(values) => {
                let vs: Vec<_> = values.iter().map(|(&n, &e)| Obj::pair(syntax::lean_name_owned(h, n), boundary::lean_expr(h, e))).collect();
                Obj::<P>::values(Obj::array_of(vs.into_iter()))
            }
            Self::Default(e, deps) => Obj::<P>::default_val(boundary::lean_expr(h, e), names(h, deps)),
            Self::Exception(e) => Obj::<P>::exception(boundary::exception(rt, e.shown().raise())?),
            Self::Syntaxes(ss) => {
                let ss: Vec<_> = ss.iter().map(|s| syntax::to_lean_owned(h, s)).collect();
                Obj::<P>::stxs(Obj::array_of(ss.into_iter()))
            }
            Self::Goal(g) => {
                let mvar = rt.elab().m.st().mvar(g);
                Obj::<P>::goal(boundary::lean_expr(&mut rt.host, mvar))
            }
            Self::Exprs(es) => Obj::<P>::exprs(exprs(h, es)),
        })
    }
}

fn names<C: Core>(h: &mut MetaHost<C>, ns: &[Name]) -> Obj<lean_rt::view::Array<lean::Name>> {
    let ns: Vec<_> = ns.iter().map(|&n| syntax::lean_name_owned(h, n)).collect();
    Obj::array_of(ns.into_iter())
}

fn exprs<C: Core>(h: &mut MetaHost<C>, es: &[Expr]) -> Obj<lean_rt::view::Array<lean::Expr>> {
    let es: Vec<_> = es.iter().map(|&e| boundary::lean_expr(h, e)).collect();
    Obj::array_of(es.into_iter())
}

fn meta_entry<C: Core>(
    rt: &mut Rt<MetaHost<C>>, reference: Ref<'_, lean::Syntax>,
    projection: &mut super::state::TraceProjection, event: crate::meta::trace::Event,
) -> lean_rt::interp::R<Obj<lean::TraceElem>> {
    event.message.bind(rt, reference)?;
    let data = event.message.in_projection(rt, projection)?;
    let children = event.children.into_iter().map(|child| meta_entry(rt, reference, projection, child))
        .collect::<lean_rt::interp::R<Vec<_>>>()?;
    let children = Obj::array_of(children.into_iter());
    let class = Obj::<lean_rt::views::Name>::of_str(event.class.name());
    let (start, stop) = (Obj::<lean_rt::view::Nat>::of_u64(event.start), Obj::<lean_rt::view::Nat>::of_u64(event.stop));
    let outcome = Obj::<lean_rt::view::Nat>::small(event.outcome as usize);
    let entry = lean_rt::calls::native_meta_trace(rt, reference.to_owned(), class, data, outcome.borrow(), start, stop, event.heartbeats, children)?;
    env::retain_value(rt, entry.borrow())
}

pub(super) fn emit_meta<C: Core>(
    rt: &mut Rt<MetaHost<C>>, reference: Ref<'_, lean::Syntax>, events: Vec<crate::meta::trace::Event>,
) -> lean_rt::interp::R<()> {
    if events.is_empty() { return Ok(()); }
    // Reconstruct diagnostic contexts without running a caller's unfolding
    // predicate, which can re-enter MetaM and change the bindings being projected.
    let suspended = rt.elab().m.suspend_can_unfold();
    let mut projection = super::state::TraceProjection::default();
    let entries = events.into_iter().map(|event| meta_entry(rt, reference, &mut projection, event))
        .collect::<lean_rt::interp::R<Vec<_>>>();
    rt.elab().m.resume_can_unfold(suspended);
    let entries = entries?;
    if let Some(messages::Caller::Core(cell)) = rt.host.message_scope.clone() {
        let entries = Obj::array_of(entries.into_iter());
        cell.borrow()
            .take_with(rt, |rt, state| Ok((lean_rt::calls::append_native_meta_traces(rt, state, entries.borrow())?, ())))?;
    } else {
        let captured = rt.elab().traces.0.get_or_insert_with(Default::default);
        captured.entries.extend(entries);
    }
    Ok(())
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn trace_enabled(&mut self, class: &str) -> crate::meta::R<bool> {
        let name = self.m.n(class);
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = (|| {
            let opts = options::caller(rt)?;
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let out = lean_rt::calls::native_trace_enabled(rt, opts.borrow(), name, lean_rt::typed::Erased)?;
            Ok(io_value(rt, out, "read trace option")?.borrow().obj_tag() != 0)
        })();
        drop(meta);
        result.map_err(|Trap(s)| crate::meta::Ex::error(s))
    }

    pub(in crate::elab) fn retain_meta_traces(&mut self) -> crate::meta::R<()> {
        let events = self.m.take_meta_traces();
        if events.is_empty() { return Ok(()); }
        let reference = self.get_ref().clone();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("tracing requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let reference = syntax::to_lean_owned(&mut rt.host, &reference);
        let result = emit_meta(rt, reference.borrow(), events);
        drop(meta);
        result.map_err(|Trap(s)| crate::meta::Ex::error(s))
    }

    pub(in crate::elab) fn structure_trace(&mut self, parts: &[Part<'_>]) -> crate::meta::R<()> {
        if !self.m.opts().trace_structure { return Ok(()); }
        self.capture_trace("Elab.structure", parts)
    }

    pub(in crate::elab) fn capture_trace(&mut self, class: &str, parts: &[Part<'_>]) -> crate::meta::R<()> {
        self.capture(class, parts, None)
    }

    pub(in crate::elab) fn inst_trace(&mut self, parts: &[Part<'_>]) -> crate::meta::R<()> {
        if !self.m.opts().trace_struct_inst { return Ok(()); }
        self.capture_trace("Elab.structInst", parts)
    }

    pub(in crate::elab) fn with_trace_node<T>(
        &mut self, class: &'static str, enabled: bool,
        body: impl FnOnce(&mut Self) -> crate::meta::R<T>,
        message: impl FnOnce(&mut Self, TraceNode, &crate::meta::R<T>) -> crate::meta::R<()>,
    ) -> crate::meta::R<T> {
        let opts = *self.m.opts();
        if !enabled && !opts.trace_profiler { return body(self); }
        let measure = |e: &mut Self| {
            if !opts.trace_profiler { 0 } else if opts.trace_profiler_heartbeats { e.m.heartbeats() }
            else { lean_rt::prims::sys::nanos() }
        };
        self.retain_meta_traces()?;
        let from = self.traces.0.as_ref().map_or(0, |t| t.entries.len());
        let floor = std::mem::replace(&mut self.trace_floor, from);
        let start = measure(self);
        let result = body(self);
        let stop = measure(self);
        self.trace_floor = floor;
        self.retain_meta_traces()?;
        let unit = if opts.trace_profiler_heartbeats { 1 } else { 1_000_000 };
        if !enabled && stop.saturating_sub(start) <= opts.trace_profiler_threshold.saturating_mul(unit) { return result; }
        let children = self.traces.0.as_mut().map_or_else(Vec::new, |t| t.entries.split_off(from));
        let node = TraceNode { class, children, value: None, failed: result.is_err(), start, stop };
        message(self, node, &result)?;
        result
    }

    pub(in crate::elab) fn with_inst_node<T: TraceValue>(&mut self, node: Node, body: impl FnOnce(&mut Self) -> crate::meta::R<T>) -> crate::meta::R<T> {
        self.with_trace_node("Elab.structInst", self.m.opts().trace_struct_inst, body, |me, trace, result| {
            let value = result.as_ref().ok().and_then(TraceValue::expr);
            let mut parts = Vec::new();
            match node {
                Node::Instance(name, default) => {
                    parts.extend([Part::Text(if default { "default value elaboration for `" } else { "structure instance elaboration for `" }), Part::ConstName(name)]);
                    if let Some(e) = value {
                        parts.extend([Part::Text("`:"), Part::Indent(e)]);
                    } else if let Err(ex) = result {
                        parts.extend([Part::Text("` failed: "), Part::Exception(ex)]);
                    }
                }
                Node::Finalize => {
                    if let Some(e) = value { parts.extend([Part::Text("finalized: "), Part::Expr(e)]); }
                    else if let Err(ex) = result { parts.extend([Part::Text("finalization failure: "), Part::Exception(ex)]); }
                }
                Node::Field(n, ty) => parts.extend([Part::Text("elaborating field `"), Part::Name(n), Part::Text("` : "), Part::Expr(ty)]),
                Node::Defaults(fields) => {
                    parts.push(Part::Text("default value synthesis for "));
                    for (i, (n, required)) in fields.into_iter().enumerate() {
                        parts.extend([Part::Text(if i == 0 { "`" } else { ", `" }), Part::Name(n), Part::Text(if required { "`" } else { "` (not required)" })]);
                    }
                }
            }
            trace.emit(me, &parts, value)
        })
    }

    fn capture(&mut self, class: &str, parts: &[Part<'_>], node: Option<TraceNode>) -> crate::meta::R<()> {
        let name = self.m.n(class);
        let reference = self.get_ref().clone();
        let ctx = self.m.lctx();
        let mut roots = Vec::new();
        for p in parts {
            match p {
                Part::Indent(e) | Part::Nest(e) | Part::Expr(e) | Part::InlineTrailing(e) | Part::Default(e, _) => roots.push(*e),
                Part::View(_, es) => roots.extend(es),
                Part::Expanded(fs) => for (_, f) in fs {
                    match f { Field::Source(e) => roots.push(*e), Field::Nested(_, es) => roots.extend(es), _ => {} }
                },
                Part::Values(vs) => roots.extend(vs.values()),
                Part::Defaults(ds) => roots.extend(ds.iter().map(|d| d.2)),
                Part::Goal(g) => roots.push(self.m.st().mvar(*g)),
                Part::Exprs(es) => roots.extend(*es),
                _ => {}
            }
        }
        roots.extend(node.as_ref().and_then(|n| n.value));
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("tracing requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, ctx, &roots, |rt, spec| {
            let parts = parts.iter().map(|p| p.object(rt)).collect::<lean_rt::interp::R<Vec<_>>>()?;
            let parts = Obj::array_of(parts.into_iter());
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let node = node.map_or_else(Obj::none, |n| {
                let value = n.value.map_or_else(Obj::none, |e| Obj::some(boundary::lean_expr(&mut rt.host, e)));
                let (start, stop) = (Obj::<lean_rt::view::Nat>::of_u64(n.start), Obj::<lean_rt::view::Nat>::of_u64(n.stop));
                Obj::some(Obj::<lean::LeapNativeTraceNode>::new(n.failed, value, start, stop, Obj::array_of(n.children.into_iter())))
            });
            lean_rt::calls::structure_trace(rt, spec, name, parts, node, lean_rt::typed::Erased)
        }).and_then(|value| {
            let mut captured = rt.elab().traces.0.take().unwrap_or_default();
            let copied = captured.objects.copy(rt, value.borrow())
                .map(|copy| captured.entries.push(copy));
            rt.elab().traces.0 = Some(captured);
            copied.map_err(crate::meta::Ex::trap)
        });
        drop(meta);
        result
    }

    /// Lean's `addTraceAsMessages` at the end of an `elabCommand`: the traces of the innermost open trace node's
    /// body (all of them outside one) become messages.
    pub(in crate::elab) fn add_traces_as_messages(&mut self, reference: &Syntax) -> crate::meta::R<()> {
        self.retain_meta_traces()?;
        let floor = self.trace_floor;
        let Some(captured) = self.traces.0.as_mut() else { return Ok(()) };
        if captured.entries.len() <= floor {
            return Ok(());
        }
        let entries = captured.entries.split_off(floor);
        self.flush_traces(reference, Traces(Some(Box::new(Captured { entries, objects: Default::default() }))))
    }

    pub(in crate::elab) fn flush_traces(&mut self, reference: &Syntax, traces: Traces) -> crate::meta::R<()> {
        let Some(traces) = traces.0 else { return Ok(()) };
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).expect("the layer that captured the traces");
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, reference, lctx, &[], |rt, spec| {
            let entries = Obj::array_of(traces.entries.into_iter());
            lean_rt::calls::flush_native_traces(rt, spec, entries, lean_rt::typed::Erased)
        });
        drop(meta);
        result.map(drop)
    }
}
