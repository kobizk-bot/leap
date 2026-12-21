//! One frame for every entry into Lean code: the contexts and states the native elaborator gives a run of Lean code
//! (`Leap.FrameSpec`, from which Lean makes its Core, Meta, Term and Command contexts and states), and one account of
//! what the run leaves (`Leap.Out`).
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use std::sync::Arc;
use super::{state, syntax, MetaHost};
use crate::core::Core;
use crate::elab::hygiene::QuotationScope;
use crate::expr::Expr;
use crate::meta::Ctx;
use lean_rt::{calls, interp::{R, Rt}, obj::*, typed::Erased, view::{Array, List, Nat, Str}};
use lean_rt::views as lean;
use lean_rt::views::{EstOut, EstOutView, ExceptView, FrameOut, FrameSpec, MetavarContext};

type H<C> = MetaHost<C>;

/// What an entry gives its run beyond the native elaborator's state.
pub(super) struct FrameIn<'a> {
    /// The local context the code runs in.
    pub lctx: Ctx,
    /// The terms whose metavariables (with their assignments) the run's metavariable context declares.
    pub roots: &'a [Expr],
    /// The syntax the run elaborates (`Core.Context.ref`), consumed.
    pub ref_stx: Obj<lean::Syntax>,
    /// Whether the run is a command's: its universe names are the scope's (`Command.Scope.levelNames`), not those of
    /// the term being elaborated.
    pub command: bool,
}

/// `Leap.mkFrameSpec` for the current module and the native elaborator's scope, declaration and term settings.
pub(super) fn spec<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn) -> R<Obj<FrameSpec>> {
    let scope = if input.command { QuotationScope::Current(rt.elab().command_scope) } else { QuotationScope::Fresh };
    spec_with(rt, input, state::initial, scope)
}

/// Run Lean code in the scope of its native caller. Tactic dispatch has already reserved the
/// scope of `evalTactic`, and diagnostics and extension queries run in their surrounding scope.
pub(super) fn current_scope_spec<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn) -> R<Obj<FrameSpec>> {
    let scope = QuotationScope::Current(rt.elab().command_scope);
    spec_with(rt, input, state::initial, scope)
}

/// `spec` for a native simp callback, whose metavariable context continues the last callback's
/// (`state::callback_context`).
pub(super) fn callback_spec<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn) -> R<Obj<FrameSpec>> {
    spec_with(rt, input, state::callback_context, QuotationScope::Fresh)
}

fn spec_with<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn, mctx_of: fn(&mut Rt<H<C>>, &[Expr]) -> R<Obj<MetavarContext>>, scope: QuotationScope) -> R<Obj<FrameSpec>> {
    // A command frame's `cmdPos` is the top-level command's (`FrameSpec.command`).
    if input.command {
        let pos = rt.elab().command_pos;
        drop(calls::set_command_pos(rt, Obj::<Nat>::small(pos as usize), Erased)?);
    }
    // Lean code can inspect a local's type or let value even when the expression it
    // received contains only the free variable. Project assignments reachable there too.
    let el = rt.elab();
    let locals = el.m.ctx_fvars(input.lctx);
    let mut roots = std::borrow::Cow::Borrowed(input.roots);
    for &local in &locals {
        let decl = el.m.fdecl(local);
        for term in std::iter::once(decl.ty).chain(decl.val) {
            if el.m.st_ref().ex.has_any_mvar(term) { roots.to_mut().push(term); }
        }
    }
    if !input.command {
        super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    }
    let mctx = mctx_of(rt, &roots)?;
    let lctx = state::lean_lctx(rt, input.lctx)?;
    // `Meta.Context.localInstances`: the context's instances, as Lean elaborates in it.
    let insts = state::lean_insts(rt, input.lctx)?;
    let opts = super::options::caller(rt)?;
    let module_n = rt.elab().module;
    // Lean code's `mainModule` is its quotation context.
    let qctx = crate::elab::hygiene::quot_context(&mut rt.elab().m.st().names, module_n);
    let main_module = syntax::lean_name_owned(&mut rt.host, qctx);
    let ns = rt.elab().command.scope.ns;
    let ns = syntax::lean_name_owned(&mut rt.host, ns);
    let opens = rt.elab().command.scope.opens.clone();
    let opens = super::scopes::open_decls_cached(&mut rt.host, &opens);
    let (curr, next) = scope.current_and_next();
    // Diagnostic/linter frames use a disjoint run-ID space so whether they run in-place or deferred
    // never shifts elaboration `rt.host.runs` (and thus `_uniq` IDs persisted in extensions like Verso docstrings).
    let lmvars = rt.elab().m.num_lmvars() as u32;
    let run_id = if rt.host.in_diagnostic_run > 0 {
        rt.host.diagnostic_runs += 1;
        let id = DIAGNOSTIC_RUN_BASE + rt.host.diagnostic_runs;
        assert!(id < DIAGNOSTIC_RUN_LIMIT, "diagnostic Lean run counter overflow");
        rt.host.diagnostic_run_lmvar_counts.push(lmvars);
        id
    } else {
        rt.host.runs += 1;
        assert!(rt.host.runs < DIAGNOSTIC_RUN_BASE, "elaboration Lean run counter overflow");
        rt.host.run_lmvar_counts.push(lmvars);
        rt.host.runs
    };
    // Lean code names what it makes `_uniq.N`, as Lean's one `NameGenerator` does: each run from an index of its own,
    // `RUN_NAMES` per run, which also tells the run that made a name (`handles::lmvar_order`).
    let uniq = rt.elab().m.st().names.str(crate::name::Name::ANON, "_uniq");
    let prefix = syntax::lean_name_owned(&mut rt.host, uniq);
    let first_name = run_id * RUN_NAMES;
    let config_key = rt.elab().m.meta_config_key();
    let decl_name = match rt.elab().decl_name {
        crate::name::Name::ANON => Obj::none(),
        n => Obj::some(syntax::lean_name_owned(&mut rt.host, n)),
    };
    let names = if input.command && input.lctx == crate::meta::Ctx(0) { rt.elab().command.scope.univs.clone() } else { rt.elab().level_names.clone() };
    let levels = encode_levels(rt, &names);
    let autos = match rt.elab().auto_bound.clone() {
        None => Obj::none(),
        Some(xs) => Obj::some(Obj::array_of(xs.into_iter().map(|x| super::boundary::lean_expr(&mut rt.host, x)).collect::<Vec<_>>().into_iter())),
    };
    // `Term.Context.sectionFVars`: the section variables among the frame's locals. A local `instantiateLCtxMVars`
    // redeclared is an alias of the section variable's free variable, the same `FVarId`.
    let section: Vec<(crate::name::Name, Expr)> = {
        let e = rt.elab();
        let st = e.m.st_ref();
        let locals: rustc_hash::FxHashSet<u32> = locals.into_iter().map(|x| st.fvar_root(x)).collect();
        e.section_fvars.iter().copied()
            .filter(|&(_, x)| matches!(st.get(x), crate::expr::E::FVar(id) if locals.contains(&st.fvar_root(id))))
            .collect()
    };
    let section = Obj::array_of(section.into_iter()
        .map(|(n, e)| Obj::pair(syntax::lean_name_owned(&mut rt.host, n), super::boundary::lean_expr(&mut rt.host, e))).collect::<Vec<_>>().into_iter());
    let (var_decls, var_uids) = section_variables(rt);
    let e = rt.elab();
    let flags = [e.may_postpone, e.err_to_sorry, e.heed_elab_as_elim, e.save_rec_app_syntax, e.in_pattern, e.command.scope.noncomputable, e.command.scope.meta, e.command.scope.public, e.command.scope.expose, e.exporting(), e.check_deprecated,
        e.ignore_tc_failures, e.holes_as_synthetic_opaque];
    let env = super::env::environment(rt, module_n)?.into_obj();
    // SAFETY: the trace classes and the frame's reference syntax, owned.
    let traces = super::trace_classes();
    // SAFETY: the frame's reference syntax, owned.
    let ref_stx = input.ref_stx;
    let macro_stack = super::term_reader::macro_stack(rt);
    let fixed = rt.elab().term_reader.fixed.clone();
    let fixed = fixed_array(rt, &fixed)?;
    // `Scope.header`, `includedVars`, `omittedVars`, and for a command the scopes around this one.
    let header = Obj::<Str>::string_of(&super::scopes::current_header_string(rt));
    let (includes, omits) = { let s = &rt.elab().command.scope; (s.includes.clone(), s.omits.clone()) };
    let includes = name_list(rt, &includes);
    let omits = name_list(rt, &omits);
    let outer = if input.command { super::scopes::outer(rt)? } else { Obj::list_of(std::iter::empty()) };
    let depth = rt.elab().m.recursion_depth();
    let max_depth = depth.limit.map_or(Obj::none(), |n| Obj::some(Obj::<Nat>::small(n as usize)));
    let postponed = if input.command { Vec::new() } else { rt.elab().m.postponed_levels().to_vec() };
    let postponed = super::postponed::encode(rt, &postponed, None)?;
    let [p, ep, el, ra, ip, nc, me, pu, ex, xp, cd, tc, ho] = flags;
    calls::mk_frame_spec(rt, env, opts, traces, main_module, ns, opens, Obj::<Nat>::small(curr), Obj::<Nat>::small(next), prefix,
        Obj::<Nat>::small(first_name), ref_stx, lctx, insts, mctx, config_key, decl_name, levels, autos, section, var_decls, var_uids,
        macro_stack, fixed, header, includes, omits, outer, Obj::<Nat>::small(depth.current as usize), max_depth, postponed,
        p, ep, el, ra, ip, nc, me, pu, ex, xp, cd, tc, ho)
}

/// The names `ns`, as a Lean list in their order.
fn name_list<C: Core>(rt: &mut Rt<H<C>>, ns: &[crate::name::Name]) -> Obj<List<lean::Name>> {
    let names: Vec<_> = ns.iter().map(|&n| syntax::lean_name_owned(&mut rt.host, n)).collect();
    Obj::list_of(names.into_iter())
}

/// Export the lexical callback array to the term reader without copying an interpreted prefix
/// when the native elaborator has not extended it.
fn fixed_array<C: Core>(rt: &mut Rt<H<C>>, scope: &crate::elab::do_elab::FixedScope) -> R<Obj<Array<Any>>> {
    let prefix = scope.interpreted.as_ref().map(|p| p.borrow().downcast::<Array<Any>>().expect("the interpreted fixed term elaborators"));
    if scope.native_ids().is_empty() && let Some(prefix) = prefix {
        return Ok(prefix.to_owned());
    }
    let mut entries: Vec<Obj> = prefix.map_or_else(Vec::new, |p| p.iter().map(|f| f.to_owned()).collect());
    for &id in scope.native_ids() {
        entries.push(calls::native_fixed_term(rt, Obj::<Nat>::small(id))?);
    }
    Ok(Obj::array_of(entries.into_iter()))
}

/// Universe names, oldest first, as Lean lists them (`Term.State.levelNames`, `Command.Scope.levelNames`): newest first.
pub(super) fn encode_levels<C: Core>(rt: &mut Rt<H<C>>, names: &[crate::name::Name]) -> Obj<List<lean::Name>> {
    let names: Vec<_> = names.iter().map(|&n| syntax::lean_name_owned(&mut rt.host, n)).collect();
    Obj::list_of(names.into_iter().rev())
}

pub(super) fn decode_levels<C: Core>(rt: &mut Rt<H<C>>, list: Ref<'_, List<lean::Name>>) -> Vec<crate::name::Name> {
    let mut names: Vec<_> = list.iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();
    names.reverse();
    names
}

/// `Scope.varDecls` and `varUIds`, owned: the scope's `variable` binders as written and their unique names, which
/// Lean's `runTermElabM` elaborates. Frames of one scope share them, and extending a scope's variables reuses the
/// already-converted prefix.
fn section_variables<C: Core>(rt: &mut Rt<MetaHost<C>>) -> (Obj<Array<lean::Syntax>>, Obj<Array<lean::Name>>) {
    let (decls, uids) = { let s = &rt.elab().command.scope; (s.var_decls.clone(), s.var_uids.clone()) };
    let arrays = section_variables_of(rt, &decls, &uids);
    rt.host.section_vars = Some(((decls, uids), arrays.clone()));
    arrays
}

pub(super) fn section_variables_of<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    decls: &[crate::syntax::Syntax],
    uids: &[crate::name::Name],
) -> (Obj<Array<lean::Syntax>>, Obj<Array<lean::Name>>) {
    let mut ds: Vec<Obj<lean::Syntax>> = Vec::with_capacity(decls.len());
    let mut us: Vec<Obj<lean::Name>> = Vec::with_capacity(uids.len());
    let mut prefix = 0;
    if let Some(((k, u), (cached_ds, cached_us))) = &rt.host.section_vars {
        if u.as_slice() == uids && k.len() == decls.len() && k.iter().zip(decls).all(|(a, b)| Arc::ptr_eq(&a.0, &b.0) && a.1 == b.1) {
            return (cached_ds.clone(), cached_us.clone());
        }
        prefix = k.iter().zip(decls).zip(u.iter().zip(uids))
            .take_while(|((a, b), (ua, ub))| Arc::ptr_eq(&a.0, &b.0) && a.1 == b.1 && ua == ub)
            .count();
        for i in 0..prefix {
            ds.push(cached_ds.borrow().get(i).expect("cached section var decl").to_owned());
            us.push(cached_us.borrow().get(i).expect("cached section var uid").to_owned());
        }
    }
    for d in &decls[prefix..] {
        ds.push(super::syntax::to_lean_owned(&mut rt.host, d));
    }
    for &u in &uids[prefix..] {
        us.push(syntax::lean_name_owned(&mut rt.host, u));
    }
    (Obj::array_of(ds.into_iter()), Obj::array_of(us.into_iter()))
}

/// What a run left, taken up by the native elaborator: its macro scope, metavariable context and trace messages; the
/// value or what it threw.
pub(super) struct Ran<T> {
    /// The run's Out, whose remaining fields the entry reads.
    pub out: Obj<FrameOut<T>>,
    exception: Option<crate::meta::Ex>,
}

impl<T> Ran<T> {
    /// The exception the run threw, taken (once).
    pub fn check(&mut self) -> Result<(), crate::meta::Ex> {
        self.exception.take().map_or(Ok(()), Err)
    }
    /// The value of a run that threw nothing, borrowed from Out, so its owner stays alive for the borrow.
    pub fn value(&self) -> Ref<'_, T> {
        match self.out.borrow().result().view() {
            ExceptView::Ok(v) => v.field0(),
            ExceptView::Error(_) => panic!("the value of a run that threw"),
        }
    }
}

/// The `_uniq` indices of each Lean run: run `R` names from `R * RUN_NAMES`.
pub(super) const RUN_NAMES: usize = 1 << 32;
/// Disjoint run-ID range `[DIAGNOSTIC_RUN_BASE + 1, DIAGNOSTIC_RUN_LIMIT)` for diagnostic/linter frames,
/// keeping `(id * RUN_NAMES)` strictly above elaboration runs (`< 2^60`) and below info-conversion names (`>= 2^62`).
pub(super) const DIAGNOSTIC_RUN_BASE: usize = 1 << 28;
const DIAGNOSTIC_RUN_LIMIT: usize = 1 << 30;

/// Share `Core.State.nextMacroScope` with the native elaborator across a callback.
pub(super) fn take_macro_scope(state: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> R<()> {
    super::advance_macro_scope(state.get_owned().borrow().next_macro_scope())
}

pub(super) fn give_macro_scope<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> R<()> {
    let next = Obj::<lean_rt::view::Nat>::small(crate::elab::hygiene::next_scope() as usize);
    if state.get_owned().borrow().next_macro_scope().same(next.borrow()) {
        return Ok(());
    }
    state.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_next_macro_scope(next);
        (st.into_obj(), ())
    })
}

/// Take up the `EST.Out.ok (Out α)` a runner returns (`r`, owned) of a run that started in environment `env0` and at
/// constants epoch `epoch0`: the next macro scope, the constants the run dropped, what the run's Lean code changed in the
/// environment's extensions (in a file build, as a command's are taken up: Lean code shares one environment with the code
/// it calls), the metavariable context, the info trees, and the value (borrowed from `Ran.out`) or the exception
/// (`exception`).
pub(super) fn finish<C: Core, T>(
    rt: &mut Rt<H<C>>, env0: &super::env::State,
    r: Obj<EstOut<Any, Any, FrameOut<T>>>, epoch0: usize,
) -> R<Ran<T>> {
    let out = match r.borrow().view() {
        EstOutView::Ok(v) => v.field0().to_owned(),
        EstOutView::Error(v) => {
            let error = v.field0().to_owned();
            drop(r);
            let message = calls::io_error_to_string(rt, error)?;
            return lean_rt::interp::trap(format!("building frame runner failed: {}", message.borrow().as_str()));
        }
    };
    drop(r);
    let out_ref = out.borrow();
    super::advance_macro_scope(out_ref.next_macro_scope())?;
    finish_environment(rt, env0, out_ref.env(), epoch0)?;
    state::sync(rt, out_ref.mctx())?;
    let levels = super::postponed::decode(rt, out_ref.postponed())?;
    rt.elab().m.replace_postponed_levels(levels);
    super::diagnostics::collect(rt, out_ref.diagnostics())?;
    // The info trees the run recorded, the native elaborator's where it ran the code.
    let trees = super::info::lean_trees(out_ref.info_trees());
    rt.elab().push_lean_info_trees(trees);
    // The traces the run added, the command's until it ends.
    super::traces::retain_frame_traces(rt, out_ref.traces())?;
    let exception = match out_ref.result().view() {
        ExceptView::Ok(_) => None,
        ExceptView::Error(v) => Some(exception(rt, v.field0())?),
    };
    Ok(Ran { out, exception })
}

/// Publish the constants and extension entries a Lean frame's final environment retains.
pub(super) fn finish_environment<C: Core>(rt: &mut Rt<H<C>>, env0: &super::env::State, env: Ref<'_>, epoch0: usize) -> R<()> {
    super::env::frame_ended(rt, super::env::Env::of(env)?)?;
    // Drop constants removed by `withoutModifyingEnv` before a later kernel request can publish them.
    if rt.host.exts.newest_epoch() != epoch0 {
        let _ = super::forget_unseen(rt, epoch0, env).map_err(lean_rt::interp::Trap)?;
        let caller = rt.host.core_state().map(|state| state.borrow().with_value(rt, |s| s.env().to_owned()));
        let caller = caller.as_ref().map_or(env, Obj::borrow);
        let checked = super::env::Env::of(caller)?;
        if checked.engine() {
            let view = super::env::hidden_constants(rt, checked.epoch());
            rt.elab().m.engine().refresh_branch_view(view);
        }
    } else {
        super::layers::restore_frame_selection(rt).map_err(lean_rt::interp::Trap)?;
    }
    if super::file_build() && rt.host.realizing.is_empty() && !env0.ref_handle().same(env) {
        let recs = super::take_up_environment(rt, env0, env, None).map_err(lean_rt::interp::Trap)?;
        rt.elab().take_records(recs).map_err(|x| lean_rt::interp::Trap(format!("{x:?}")))?;
    }
    Ok(())
}

/// The Lean exception `ex` (borrowed) as the native elaborator's, as `Leap.exceptionInfo` classifies it: an error
/// keeps its `MessageData` and its reference as thrown, an internal exception its identity.
pub(super) fn exception<C: Core>(rt: &mut Rt<H<C>>, ex: Ref<'_>) -> R<crate::meta::Ex> {
    use crate::meta::{Ex, Runtime, RuntimeLimit};
    let out = calls::exception_info(rt, ex.to_owned(), Erased)?;
    let info = super::io_value(rt, out, "an exception")?;
    let Some(k) = info.borrow().fst().small() else { return lean_rt::interp::trap("exception kind out of range") };
    let text = || info.borrow().snd().as_str().to_string();
    Ok(match k {
        0 => {
            let reference = syntax::of_lean(&mut rt.host, ex.field(0))?;
            let data = ex.field(1).downcast::<lean::MessageData>().map_err(lean_rt::interp::Trap)?;
            let data = super::StructuredMessage::thrown(rt, data)?;
            Ex::error(crate::meta::ErrMsg::thrown(reference, data, None))
        }
        // A runtime error (`Exception.isMaxRecDepth`, `isMaxHeartbeat`).
        8 | 9 => {
            let reference = syntax::of_lean(&mut rt.host, ex.field(0))?;
            let data = ex.field(1).downcast::<lean::MessageData>().map_err(lean_rt::interp::Trap)?;
            let data = super::StructuredMessage::thrown(rt, data)?;
            let limit = if k == 8 { RuntimeLimit::RecDepth } else { RuntimeLimit::Heartbeats };
            Runtime::limit(limit, crate::meta::ErrMsg::thrown(reference, data, Some(text()))).raise()
        }
        // An interrupt (`Exception.isInterrupt`).
        10 => Runtime::interrupt(super::InternalException { value: super::env::retain_value(rt, ex)?, name: text() }).raise(),
        1 => Ex::postpone(),
        2 => Ex::stuck(),
        3 => Ex::unsupported_syntax(),
        4 => Ex::abort(),
        6 => Ex::abort_tactic(),
        7 => Ex::abort_term(),
        _ => match calls::is_auto_bound_implicit_local_exception(rt, ex)?.borrow().get() {
            None => Ex::internal(super::InternalException { value: super::env::retain_value(rt, ex)?, name: text() }),
            Some(n) => Ex::auto_bound(syntax::native_name_ref(&mut rt.host, n)),
        },
    })
}

/// A Lean stub's result `r` as Lean's `try … catch _ => …` reads it: its value, or none for a catchable exception;
/// a runtime exception (`Exception.isRuntime`, `isInterrupt`) goes through, raised again with `boundary::ex_result`.
pub(super) fn ok_or_runtime<'a, C: Core, T>(rt: &mut Rt<H<C>>, r: Ref<'a, lean_rt::view::IoResult<T>>) -> R<Result<Option<Ref<'a, T>>, crate::meta::Runtime>> {
    if let Some(value) = r.ok() {
        return Ok(Ok(Some(value)));
    }
    let ex = r.error().expect("an error result");
    Ok(exception(rt, ex)?.into_caught().map(|_| None))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::Elab;
    use crate::env::{Env, Store};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn frame_runner_io_error_becomes_a_trap() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut el = Elab::new(crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            let mut meta = super::super::Meta::enter(&mut el).expect("Lean runtime");
            let rt = &mut meta.rt;
            let error = calls::io_user_error(rt, Obj::string_of("frame runner failed")).unwrap();
            let error: Obj<EstOut<Any, Any, FrameOut<Any>>> = Obj::<EstOut<Any, Any, FrameOut<Any>>>::error(error);
            let initial = super::super::env::State::from(Obj::scalar(0));
            let Err(lean_rt::interp::Trap(message)) = finish(rt, &initial, error, 0) else { panic!("an IO error must trap") };
            assert!(message.contains("frame runner failed"), "{message}");
        }).unwrap().join().unwrap();
    }
}
