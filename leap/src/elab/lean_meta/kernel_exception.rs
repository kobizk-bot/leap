//! A kernel refusal as Lean reports it: the kernel's structured exception ([`Report`]) read back into the engine's
//! terms, in the local context of the exception's locals, and logged through Lean's
//! `Kernel.Exception.toMessageData` (`LeapMeta.logKernelException`), whose text `#guard_msgs` compares.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env, handles, state, syntax};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::kernel::report::{Binder, Exception, Level as RLevel, Part, Report, Term};
use crate::level::Level;
use crate::name::Name;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;

type H<C> = MetaHost<C>;

/// The report's names, levels and terms as the engine's: terms on demand, a local by its free variable.
struct Reader<'a> {
    rep: &'a Report,
    names: Vec<Name>,
    levels: Vec<Level>,
    terms: Vec<Option<Expr>>,
    locals: Vec<Expr>,
}

impl Reader<'_> {
    fn binder(&self, m: &mut impl Core, b: Binder, i: usize) -> (Name, BI) {
        // A binder of an earlier declaration's constructor type: its name and kind there.
        if b.name.is_none()
            && let Some((c, k)) = b.origin
            && let Some(mut t) = m.find(self.names[c as usize]).map(|c| c.ty)
        {
            for _ in 0..k {
                let E::Pi(_, _, _, body) = m.st_ref().get(t) else { break };
                t = body;
            }
            if let E::Pi(n, bi, ..) = m.st_ref().get(t) {
                return (n, bi);
            }
        }
        let st = m.st();
        let n = match b.name {
            Some(n) => self.names[n as usize],
            // A local the kernel opened itself.
            None => st.names.of(&format!("_x_{i}")),
        };
        let bi = match b.info {
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            3 => BI::Inst,
            _ => BI::Default,
        };
        (n, bi)
    }

    /// Term `i`, its children (earlier in the table) read first.
    fn term(&mut self, m: &mut impl Core, i: u32) -> Expr {
        if let Some(e) = self.terms[i as usize] {
            return e;
        }
        let e = match self.rep.terms[i as usize].clone() {
            Term::Bound(j) => m.st().bvar(j),
            Term::Free(j) => self.locals[j as usize],
            Term::Sort(l) => m.st().sort(self.levels[l as usize]),
            Term::Const(n, us) => {
                let us: Vec<Level> = us.iter().map(|&l| self.levels[l as usize]).collect();
                m.st().cnst(self.names[n as usize], &us)
            }
            Term::App(f, a) => {
                let (f, a) = (self.term(m, f), self.term(m, a));
                m.st().app(f, a)
            }
            Term::Lam(b, t, body) => {
                let (n, bi) = self.binder(m, b, i as usize);
                let (t, body) = (self.term(m, t), self.term(m, body));
                m.st().lam(n, bi, t, body)
            }
            Term::Pi(b, t, body) => {
                let (n, bi) = self.binder(m, b, i as usize);
                let (t, body) = (self.term(m, t), self.term(m, body));
                m.st().pi(n, bi, t, body)
            }
            Term::Let(b, t, v, body) => {
                let (n, _) = self.binder(m, b, i as usize);
                let (t, v, body) = (self.term(m, t), self.term(m, v), self.term(m, body));
                m.st().mk(E::Let(n, t, v, body, false))
            }
            Term::Proj(s, j, y) => {
                let y = self.term(m, y);
                m.st().proj(self.names[s as usize], j, y)
            }
            Term::Nat(s) => {
                let n: num_bigint::BigUint = s.parse().expect("a natural number literal");
                match num_traits::ToPrimitive::to_u64(&n) {
                    Some(k) => m.st().nat_lit(k),
                    None => {
                        let k = m.st().ex.bignats.intern(n);
                        m.st().mk(E::BigNat(k))
                    }
                }
            }
            Term::Str(s) => {
                let k = m.st().ex.strs.intern(s.as_str().into());
                m.st().mk(E::Str(k))
            }
        };
        self.terms[i as usize] = Some(e);
        e
    }
}

/// The report as `kernelException`'s arguments, its terms read into the engine in the local context of its locals
/// (current while it is held), the constants the kernel installed provisionally added as auxiliary declarations.
struct Read {
    kind: usize,
    name: Option<Name>,
    exprs: Vec<Expr>,
    msg: String,
    /// The local context before.
    saved: crate::meta::Ctx,
    aux: usize,
    provisional: Vec<Name>,
}

fn read<C: Core>(rt: &mut Rt<H<C>>, rep: &Report) -> Read {
    let e = rt.elab();
    let saved = e.m.lctx();
    // The exception's local context is its own locals only.
    e.m.set_lctx(crate::meta::Ctx::default());
    let st = e.m.st();
    let mut names = Vec::with_capacity(rep.names.len());
    for parts in &rep.names {
        let n = parts.iter().fold(Name::ANON, |p, c| match c {
            Part::Str(s) => st.names.str(p, s),
            Part::Num(k) => st.names.num(p, *k),
        });
        names.push(n);
    }
    let mut levels = Vec::with_capacity(rep.levels.len());
    for l in &rep.levels {
        let x = match *l {
            RLevel::Zero => crate::level::LevelStore::ZERO,
            RLevel::Succ(a) => st.lv.succ(levels[a as usize]),
            RLevel::Max(a, b) => st.lv.max(levels[a as usize], levels[b as usize]),
            RLevel::IMax(a, b) => st.lv.imax(levels[a as usize], levels[b as usize]),
            RLevel::Param(n) => st.lv.param(names[n as usize]),
        };
        levels.push(x);
    }
    let mut r = Reader { rep, names, levels, terms: vec![None; rep.terms.len()], locals: Vec::new() };
    // The kernel's locals, then its bound context, whose terms refer to the bound locals before them by index.
    let free = rep.locals.len() - rep.bound as usize;
    let mut bound: Vec<Expr> = Vec::new();
    for (i, l) in rep.locals.iter().enumerate() {
        let e = rt.elab();
        let (n, bi) = r.binder(&mut e.m, l.binder, i);
        let ty = r.term(&mut e.m, l.ty);
        let value = l.value.map(|v| r.term(&mut e.m, v));
        let (ty, value) = if i < free { (ty, value) } else {
            let st = e.m.st();
            (st.instantiate_rev(ty, &bound), value.map(|v| st.instantiate_rev(v, &bound)))
        };
        let x = e.m.push_local(n, ty, value, bi, false);
        if i < free { r.locals.push(x) } else { bound.push(x) }
    }
    let e = rt.elab();
    let mut term = |i: u32| {
        let t = r.term(&mut e.m, i);
        e.m.st().instantiate_rev(t, &bound)
    };
    let (kind, name, exprs, msg): (usize, Option<u32>, Vec<Expr>, &str) = match &rep.exception {
        Exception::UnknownConstant { name } => (0, Some(*name), vec![], ""),
        Exception::AlreadyDeclared { name } => (1, Some(*name), vec![], ""),
        Exception::DeclTypeMismatch { name, expected_type, given_type } => (2, Some(*name), vec![term(*expected_type), term(*given_type)], ""),
        Exception::DeclHasMVars { name, expr } => (3, Some(*name), vec![term(*expr)], ""),
        Exception::DeclHasFVars { name, expr } => (4, Some(*name), vec![term(*expr)], ""),
        Exception::FunExpected { expr } => (5, None, vec![term(*expr)], ""),
        Exception::TypeExpected { expr } => (6, None, vec![term(*expr)], ""),
        Exception::LetTypeMismatch { name, given_type, expected_type } => (7, Some(*name), vec![term(*given_type), term(*expected_type)], ""),
        Exception::ExprTypeMismatch { expr, expected_type } => (8, None, vec![term(*expr), term(*expected_type)], ""),
        Exception::AppTypeMismatch { app, fn_type, arg_type } => {
            let (app, fn_type, arg_type) = (term(*app), term(*fn_type), term(*arg_type));
            let (fn_type, arg_type) = app_mismatch_types(&mut e.m, app, fn_type, arg_type);
            (9, None, vec![app, fn_type, arg_type], "")
        }
        Exception::InvalidProj { proj } => (10, None, vec![term(*proj)], ""),
        Exception::ThmTypeIsNotProp { name, ty } => (11, Some(*name), vec![term(*ty)], ""),
        Exception::Other(m) => (12, None, vec![], m.as_str()),
        Exception::DeterministicTimeout => (13, None, vec![], ""),
        Exception::ExcessiveMemory => (14, None, vec![], ""),
        Exception::DeepRecursion => (15, None, vec![], ""),
        Exception::Interrupted => (16, None, vec![], ""),
    };
    let name = name.map(|n| r.names[n as usize]);
    // The kernel's environment at the refusal: the constants it installed provisionally, found while the message is
    // made.
    let aux = rt.elab().m.aux_len();
    let mut provisional = Vec::new();
    for (n, ps, ty) in &rep.provisional {
        let e = rt.elab();
        let ty = r.term(&mut e.m, *ty);
        let c = crate::env::Const { name: r.names[*n as usize], lparams: ps.iter().map(|&p| r.names[p as usize]).collect(), ty, kind: crate::env::Kind::Axiom, unsafe_: false };
        provisional.push(c.name);
        e.m.add_aux(c, crate::modules::Exported::Absent);
    }
    Read { kind, name, exprs, msg: msg.to_string(), saved, aux, provisional }
}

/// The types of an application type mismatch with their binders named: the kernel's terms keep no binder names or
/// kinds where it instantiated a declaration's type, which `inferType` and `ensurePi` (`whnf`) of the function and
/// the argument give back. Each is the inferred one where that is the kernel's up to binder names and kinds.
fn app_mismatch_types(m: &mut impl Core, app: Expr, fn_type: Expr, arg_type: Expr) -> (Expr, Expr) {
    let E::App(f, a) = m.st_ref().get(app) else { return (fn_type, arg_type) };
    (named_type(m, f, fn_type, true), named_type(m, a, arg_type, false))
}

/// `x`'s inferred type (`ensurePi`'d for a function) where it is `kernel` up to binder names and kinds, else `kernel`.
fn named_type(m: &mut impl Core, x: Expr, kernel: Expr, ensure_pi: bool) -> Expr {
    let Ok(t) = m.infer(x) else { return kernel };
    let t = m.instantiate_mvars(t);
    let t = if ensure_pi && !matches!(m.st_ref().get(t), E::Pi(..)) { m.whnf(t).unwrap_or(t) } else { t };
    if same_up_to_binders(m, t, kernel) { t } else { kernel }
}

/// `a` and `b` equal apart from their binders' names and kinds.
fn same_up_to_binders(m: &impl Core, a: Expr, b: Expr) -> bool {
    let st = m.st_ref();
    let mut todo = vec![(a, b)];
    while let Some((a, b)) = todo.pop() {
        if a == b {
            continue;
        }
        match (st.get(a), st.get(b)) {
            (E::App(f, x), E::App(g, y)) => todo.extend([(f, g), (x, y)]),
            (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => todo.extend([(t, u), (x, y)]),
            (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => todo.extend([(t, u), (v, w), (x, y)]),
            (E::MData(_, x), _) => todo.push((x, b)),
            (_, E::MData(_, y)) => todo.push((a, y)),
            (E::Proj(s, i, x), E::Proj(t, j, y)) if s == t && i == j => todo.push((x, y)),
            _ => return false,
        }
    }
    true
}

/// Drop what `read` added and restore the local context.
fn release<C: Core>(rt: &mut Rt<H<C>>, r: Read) {
    rt.elab().m.set_lctx(r.saved);
    rt.elab().m.truncate_aux(r.aux);
    for n in r.provisional {
        rt.host.exts.consts.remove(&n.0);
    }
}

/// Log the kernel exception `rep` at the command `stx` with the command context `cctx` and state reference `csref`:
/// Lean's message of it, its terms in the local context of its locals.
pub(super) fn log<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean_rt::views::Syntax>, cctx: Ref<'_, lean_rt::views::CommandContext>,
    csref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>, rep: &Report,
) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let r = read(rt, rep);
    if cctx.suppress_elab_errors() {
        rt.elab().messages.push_suppressed_kernel_refusal(format!("(kernel) {}", r.msg));
    }
    let lctx_native = rt.elab().m.lctx();
    let out = (|| {
        let lctx = state::lean_lctx(rt, lctx_native)?;
        let exprs: Vec<_> = r.exprs.iter().map(|&x| handles::term(&mut rt.host, x)).collect();
        let names: Vec<_> = r.name.iter().map(|&n| syntax::lean_name_owned(&mut rt.host, n)).collect();
        // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
        let env_root = env::checked_environment(rt)?;
        let (exprs, names) = (Obj::array_of(exprs.into_iter()), Obj::array_of(names.into_iter()));
        let kind = Obj::<lean_rt::view::Nat>::small(r.kind);
        rt.elab().m.set_lctx(r.saved);
        lean_rt::calls::log_kernel_exception(rt, stx, env_root.into_obj(), lctx, kind.borrow(), names.borrow(), exprs.borrow(),
            Obj::string_of(&r.msg), cctx, csref, lean_rt::typed::Erased)
    })();
    release(rt, r);
    out
}

/// `Leap.kernelException`: the kernel's exception of `kind` with its names, terms and message, in the Lean local
/// context `lctx` and the kernel's view of the environment `env_root` (as stock's exception carries
/// `Environment.checked`), owned.
fn lean_exception<C: Core>(
    rt: &mut Rt<H<C>>, env_root: env::State, lctx: Obj<lean_rt::views::LocalContext>, kind: usize,
    names: Vec<Obj<lean_rt::views::Name>>, exprs: Vec<Obj<lean_rt::views::Expr>>, msg: &str,
) -> R<Obj> {
    let (names, exprs) = (Obj::array_of(names.into_iter()), Obj::array_of(exprs.into_iter()));
    let kind = Obj::<lean_rt::view::Nat>::small(kind);
    lean_rt::calls::kernel_exception(rt, env_root.into_obj(), lctx, kind.borrow(), names.borrow(), exprs.borrow(), Obj::string_of(msg))
}

/// `Leap.kernelError` of the kernel exception `ex` (owned) under the options `opts` (borrowed).
fn lean_error<C: Core>(rt: &mut Rt<H<C>>, ex: Obj, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj> {
    lean_rt::calls::kernel_error(rt, ex, opts.to_owned())
}

/// The Lean `Kernel.Exception` of `rep` (`Leap.kernelException`), or of the kernel's message `text` when it has no
/// structured exception (`Kernel.Exception.other`).
pub(super) fn exception_object<C: Core>(rt: &mut Rt<H<C>>, rep: Option<&Report>, text: &str) -> R<Obj> {
    // An internal failure cannot be caught as a declaration or query refusal.
    if let Some(reason) = rt.elab().m.kernel_internal_failure() { return lean_rt::interp::trap(reason); }
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt)?;
    let Some(rep) = rep else {
        let lctx = state::lean_lctx(rt, crate::meta::Ctx::default())?;
        return lean_exception(rt, env_root, lctx, 12, Vec::new(), Vec::new(), text);
    };
    let r = read(rt, rep);
    let out = (|| {
        let lctx_native = rt.elab().m.lctx();
        let lctx = state::lean_lctx(rt, lctx_native)?;
        let exprs = r.exprs.iter().map(|&x| handles::term(&mut rt.host, x)).collect();
        let names = r.name.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)).collect();
        lean_exception(rt, env_root, lctx, r.kind, names, exprs, &r.msg)
    })();
    release(rt, r);
    out
}

/// The kernel's `invalidProj` exception for the Lean projection `proj` in the Lean local context `lctx` (both borrowed):
/// `Leap.kernelException`, owned.
pub(super) fn invalid_projection<C: Core>(rt: &mut Rt<H<C>>, lctx: Ref<'_, lean_rt::views::LocalContext>, proj: Obj<lean_rt::views::Expr>) -> R<Obj> {
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt)?;
    lean_exception(rt, env_root, lctx.to_owned(), 10, Vec::new(), vec![proj], "")
}

/// The kernel's exception for a declaration `name` whose term `e` has metavariables (`declHasMVars`, `kind` 3) or free
/// variables (`declHasFVars`, 4): `Leap.kernelException`, owned.
pub(super) fn decl_term_exception<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, e: Expr) -> R<Obj> {
    // The kernel's view of the environment, as stock's exception carries `Environment.checked`.
    let env_root = env::checked_environment(rt)?;
    let lctx_native = rt.elab().m.lctx();
    let lctx = state::lean_lctx(rt, lctx_native)?;
    let (term, name) = (handles::term(&mut rt.host, e), syntax::lean_name_owned(&mut rt.host, name));
    lean_exception(rt, env_root, lctx, kind, vec![name], vec![term], "")
}

/// The text of the kernel's refusal of `name` for its term `e` (`decl_term_exception`), as `addDecl`'s error prints it
/// under the options `opts` (borrowed), without its `(kernel) ` lead, which the refusal's report adds.
pub(super) fn decl_term_text<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, e: Expr, opts: Ref<'_, lean_rt::views::Options>) -> R<String> {
    let ex = decl_term_exception(rt, kind, name, e)?;
    let err = lean_error(rt, ex, opts)?;
    let Ok(text) = lean_rt::calls::exception_to_string(rt, err, lean_rt::typed::Erased)?.into_result() else {
        return lean_rt::interp::trap("formatting a kernel exception failed");
    };
    let text = text.borrow().as_str();
    Ok(text.strip_prefix("(kernel) ").unwrap_or(text).to_owned())
}

/// Record a synchronous `addDecl` kernel error's `MessageData` so `Lean.logAt` / `Lean.Elab.logException`
/// can detect if `Lean.MessageData.hasSyntheticSorry` suppresses the diagnostic.
fn record_sync_kernel_refusal<C: Core>(rt: &mut Rt<H<C>>, err: Ref<'_>, reason: String) {
    if matches!(err.object_kind(), ObjKind::Ctor(0)) && err.num_objs() >= 2 {
        rt.host.sync_kernel_refusals.push((err.field(1).to_owned(), reason));
    }
}

/// The error result of Lean's `addDecl` for a declaration `name` whose term `e` the kernel refuses for its
/// metavariables (`declHasMVars`, `kind` 3) or its free variables (`declHasFVars`, 4), under the options `opts`
/// (borrowed): `throwKernelException`'s error, `Leap.kernelError`.
pub(super) fn decl_term_error<C: Core>(rt: &mut Rt<H<C>>, kind: usize, name: Name, e: Expr, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    let ex = decl_term_exception(rt, kind, name, e)?;
    let err = lean_error(rt, ex, opts)?;
    let desc = if kind == 3 { "declaration has metavariables" } else { "declaration has free variables" };
    let reason = format!("(kernel) {}: {desc}", rt.elab().m.st_ref().names.display(name));
    record_sync_kernel_refusal(rt, err.borrow(), reason);
    Ok(Obj::<lean_rt::view::IoResult<Any>>::error(err))
}

/// The error result of Lean's `addDecl` for the kernel's refusal `rep` (or its message `text`) under the options
/// `opts` (borrowed): `throwKernelException`'s error, `Leap.kernelError`.
pub(super) fn kernel_error<C: Core>(rt: &mut Rt<H<C>>, rep: Option<&Report>, text: &str, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj<lean_rt::view::IoResult<Any>>> {
    kernel_result::<C, Any>(rt, rep, text, opts)
}

/// [`kernel_error`] at the result type `T`.
pub(super) fn kernel_result<C: Core, T>(rt: &mut Rt<H<C>>, rep: Option<&Report>, text: &str, opts: Ref<'_, lean_rt::views::Options>) -> R<Obj<lean_rt::view::IoResult<T>>> {
    let ex = exception_object(rt, rep, text)?;
    let err = lean_error(rt, ex, opts)?;
    let reason = if !text.is_empty() {
        if text.starts_with("(kernel)") { text.to_owned() } else { format!("(kernel) {text}") }
    } else if let Some(rep) = rep {
        match &rep.exception {
            Exception::Other(m) if !m.is_empty() => format!("(kernel) {m}"),
            _ => "(kernel) declaration refused".to_owned(),
        }
    } else {
        "(kernel) declaration refused".to_owned()
    };
    record_sync_kernel_refusal(rt, err.borrow(), reason);
    Ok(Obj::<lean_rt::view::IoResult<T>>::error(err))
}

/// Log the kernel's refusal `rep` of a declaration checked after its command, at `reference` (Lean's message of the
/// exception, `Leap.nativeKernelMessage`).
pub(in crate::elab) fn log_refusal<C: Core>(e: &mut crate::elab::Elab<C>, reference: &crate::syntax::Syntax, rep: &Report) -> crate::meta::R<()> {
    let Some(mut meta) = super::Meta::enter(e) else {
        return Err(crate::meta::Ex::trap(lean_rt::interp::Trap(
            "kernel refusal formatting requires the meta layer".into(),
        )));
    };
    let rt = &mut meta.rt;
    let result = (|| -> crate::meta::R<()> {
        let r = read(rt, rep);
        let lctx_native = rt.elab().m.lctx();
        let out = (|| -> crate::meta::R<()> {
            let env_root = env::checked_environment(rt).map_err(crate::meta::Ex::trap)?;
            let lctx = state::lean_lctx(rt, lctx_native).map_err(crate::meta::Ex::trap)?;
            let exprs: Vec<_> = r.exprs.iter().map(|&x| handles::term(&mut rt.host, x)).collect();
            let names: Vec<_> = r.name.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)).collect();
            let (exprs, names) = (Obj::array_of(exprs.into_iter()), Obj::array_of(names.into_iter()));
            let (msg, kind) = (Obj::string_of(&r.msg), Obj::<lean_rt::view::Nat>::small(r.kind));
            super::with_diagnostic_run(rt, |rt| {
                super::messages::run_frame(rt, reference, lctx_native, &r.exprs, |rt, spec| {
                    lean_rt::calls::native_kernel_message(rt, spec, env_root.into_obj(), lctx, kind, names, exprs, msg, lean_rt::typed::Erased)
                })
            }).map(drop)
        })();
        release(rt, r);
        out
    })();
    drop(meta);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::typed::Value;
    use lean_rt::view::StRef;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn boundary_helpers_release_the_callers_context_and_command_reference() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let spec = super::super::frame::spec(rt, super::super::frame::FrameIn {
                    lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<lean_rt::views::Syntax>::missing(), command: false,
                }).unwrap().erase();
                let f = super::super::fun(rt, "Leap.FrameSpec.coreContext");
                let out = rt.call_values(f, vec![Value::Obj(spec.clone()), Value::Obj(Obj::scalar(0))]).unwrap();
                let core_ctx = env::est_value_obj(rt, out, "core context").unwrap().downcast::<lean_rt::views::CoreContext>().unwrap();
                let f = super::super::fun(rt, "Leap.FrameSpec.coreState");
                let state = rt.call_values(f, vec![Value::Obj(spec.clone()), Value::Obj(Obj::scalar(0))]).unwrap();
                let core_ref = Obj::<StRef<lean_rt::views::CoreState>>::unattached(state.downcast().unwrap());
                let references = core_ctx.borrow().ref_count();
                for _ in 0..3 {
                    super::super::options::with_core(rt, core_ctx.borrow(), core_ref.borrow(), |_| Ok(())).unwrap().unwrap();
                    assert_eq!(core_ctx.borrow().ref_count(), references, "an option query must borrow its context");
                }
                let f = super::super::fun(rt, "Leap.FrameSpec.command");
                let out = rt.call_values(f, vec![Value::Obj(spec.clone()), Value::Obj(Obj::scalar(0))]).unwrap();
                let pair = env::est_value_obj(rt, out, "command state").unwrap();
                let (ctx, state) = (pair.borrow().field(0), pair.borrow().field(1));
                let reference = Obj::<StRef<lean_rt::views::CommandState>>::unattached(state.to_owned().downcast().unwrap());
                let references = ctx.ref_count();
                for _ in 0..3 {
                    let f = super::super::fun(rt, "Leap.parserEntriesCommand._boxed");
                    let closure = super::super::closure(rt, f).unwrap();
                    let empty = Obj::array(std::iter::empty());
                    let out: Obj = rt.apply_obj(closure, [empty, Obj::scalar(0), ctx.to_owned(), reference.clone().erase(), Obj::scalar(0)]).unwrap();
                    assert_eq!(out.borrow().tag(), 0);
                    assert_eq!(reference.borrow().ref_count(), 1, "a command closure must consume its arguments");
                    assert_eq!(ctx.ref_count(), references);
                }
                let environment = env::environment(rt, crate::name::Name::ANON).unwrap();
                for name in ["Leap.commandOptions", "Lean.Name.isAnonymous"] {
                    let name_obj = Obj::<lean_rt::views::Name>::of_str(name);
                    let result = env::eval_const_at(rt, environment.ref_handle(), name_obj.borrow()).unwrap();
                    assert_eq!(result.borrow().tag(), 1);
                    let closure = result.borrow().field(0).to_owned();
                    let input = if name == "Leap.commandOptions" { state } else { name_obj.borrow().erase() };
                    let references = input.ref_count();
                    let value: Obj = rt.apply_obj(closure, [input.to_owned()]).unwrap();
                    assert_eq!(input.ref_count(), references, "evalConst closures consume their arguments");
                    if input.same(name_obj.borrow().erase()) { assert!(value.borrow().same(Ref::scalar(0))); }
                }
                drop(environment);
                let report = Report { names: Vec::new(), levels: Vec::new(), terms: Vec::new(),
                    locals: Vec::new(), bound: 0, provisional: Vec::new(), exception: Exception::Other("a kernel error".into()) };
                let cctx = pair.borrow().field(0).downcast::<lean_rt::views::CommandContext>().unwrap();
                let csref = reference.borrow();
                for _ in 0..3 {
                    let out = log(rt, Obj::<lean_rt::views::Syntax>::missing().borrow(), cctx, csref, &report).unwrap();
                    assert_eq!(out.borrow().tag(), 0);
                    assert_eq!(reference.borrow().ref_count(), 1, "logging must borrow the command reference");
                }
                drop(reference);
                drop(pair);
                drop(core_ref);
                drop(core_ctx);
                drop(spec);
                rt.host.reducibility.clear();
                env::enter_module(rt, &[], &[], |_| true);
                assert_eq!(rt.host.exts.memory_counts()["realizationContexts"], 0,
                    "a finished command must not keep its imported environment alive");
            });
        }).unwrap().join().unwrap();
    }
}
