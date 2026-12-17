//! Grind's nested-subsingleton traversal, with Lean's pointer map and binder/preprocessing helpers.
#![forbid(unsafe_code)]
use super::*;
use super::super::metam::MetaArgs;
use super::sharing::PointerMap;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, StRef};
use super::classify::{MarkClassification, MetaSession};

type Map = PointerMap<lean::Expr>;
pub(super) type MarkArgs<'a> = (Obj<lean::Expr>, Ref<'a, StRef<Map>>, Ref<'a>, Ref<'a>, Ref<'a, StRef<Any>>, Ref<'a>, Ref<'a, StRef<Any>>,
    Ref<'a, lean::MetaContext>, Ref<'a, StRef<lean::MetaState>>, Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);

pub(super) const VISIT: &str = "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.markNestedSubsingletons";

#[derive(Clone, Copy)]
struct Context<'a> {
    map: Ref<'a, StRef<Map>>,
    methods: Ref<'a>,
    grind_ctx: Ref<'a>,
    grind_state: Ref<'a, StRef<Any>>,
    sym_ctx: Ref<'a>,
    sym_state: Ref<'a, StRef<Any>>,
    meta: MetaArgs<'a>,
}

impl<'a> Context<'a> {
    fn with(self, e: Obj<lean::Expr>) -> MarkArgs<'a> {
        (e, self.map, self.methods, self.grind_ctx, self.grind_state, self.sym_ctx, self.sym_state,
            self.meta.ctx, self.meta.state, self.meta.core_ctx, self.meta.core_state, Erased)
    }
}

/// `markNestedSubsingletons`' closed terms its visitor applies to a nested proof's and a decidable's type, which
/// exist only in its IR.
pub(super) struct Constants {
    proof: Fun<(), Obj<lean::Expr>>,
    decidable: Fun<(), Obj<lean::Expr>>,
}

impl Constants {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let [proof, decidable] = ["visit._closed_4", "visit._closed_5"].map(|name| super::super::fun(rt, &format!("{VISIT}.{name}")));
        Self { proof: rt.typed_fn(proof), decidable: rt.typed_fn(decidable) }
    }
}

/// `markNestedSubsingletons`' visitor `f` (`preprocess`, `visitForall`, `visitLambda`) on `e` in the context `ctx`.
macro_rules! visit_call {
    ($rt:expr, $f:path, $ctx:expr, $e:expr) => {{
        let c: Context<'_> = $ctx;
        $f($rt, $e, c.map, c.methods, c.grind_ctx, c.grind_state, c.sym_ctx, c.sym_state,
            c.meta.ctx, c.meta.state, c.meta.core_ctx, c.meta.core_state, Erased)
    }};
}

fn cache<C: Core>(rt: &mut Rt<H<C>>, cell: Ref<StRef<Map>>, e: E, value: Obj<lean::Expr>) -> R<()> {
    cell.modify(rt, |map| (sharing::pointer_insert(map, e.to_owned(), value), ()))
}

/// Native `Lean.Meta.Grind.isMarkedSubsingletonApp`: `App (App (Const `Lean.Grind.nestedProof|`Lean.Grind.nestedDecidable _) _) _`.
fn is_marked_subsingleton_app<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<bool> {
    let er = e.erase();
    if !er.is_external() {
        if er.obj_tag() != APP { return Ok(false); }
    } else if let Some((k, _)) = er.external_word() && k & 0xff == super::super::handles::K_EXPR {
        if super::super::handles::handle_tag(k) != APP { return Ok(false); }
    }
    let ExprView::App(a) = e.view(rt)? else { return Ok(false); };
    let f1 = a.fn_(rt)?;
    let ExprView::App(b) = f1.view(rt)? else { return Ok(false); };
    let f2 = b.fn_(rt)?;
    let ExprView::Const(c) = f2.view(rt)? else { return Ok(false); };
    let name = c.decl_name(rt)?;
    Ok(super::is_lean_grind_const(name, b"nestedProof") || super::is_lean_grind_const(name, b"nestedDecidable"))
}

fn traverse<C: Core>(rt: &mut Rt<H<C>>, e: E, ctx: Context<'_>, session: &mut MetaSession<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    if is_marked_subsingleton_app(rt, e)? { return Ok(io_ok(e.to_owned())); }
    if let Some(value) = sharing::pointer_find(ctx.map.get(rt), e) {
        return Ok(io_ok(value.to_owned()));
    }
    let nested = match super::classify::grind_proof_in_session(rt, e, ctx.meta, session)? {
        MarkClassification::No => None,
        MarkClassification::Proof(ty) => Some((ty, true)),
        MarkClassification::Decidable(ty) => Some((ty, false)),
        MarkClassification::Err(err) => return Ok(err),
    };
    if let Some((ty, proof)) = nested {
        let preprocessed = visit_call!(rt, lean_rt::calls::mark_preprocess, ctx, ty)?;
        let Some(argument) = preprocessed.borrow().ok() else { return Ok(preprocessed); };
        let constant = if proof { fns(rt).mark.proof } else { fns(rt).mark.decidable };
        let f = rt.call_fn(constant, ())?;
        let value = apply(rt, f, &[argument, e])?;
        cache(rt, ctx.map, e, value.clone())?;
        return Ok(io_ok(value));
    }
    let view = e.view(rt)?;
    let value = match view {
        ExprView::App(_) => {
            let (head, children) = spine(rt, e)?;
            let mut values: smallvec::SmallVec<[Obj<lean::Expr>; 8]> = smallvec::SmallVec::with_capacity(children.len());
            let mut changed = false;
            for child in children {
                let result = traverse(rt, child, ctx, session)?;
                let Some(value) = result.borrow().ok() else { return Ok(result); };
                changed |= !child.same(value);
                values.push(value.to_owned());
            }
            if changed {
                let mut out = head.to_owned();
                for v in values {
                    out = mk_app(rt, out, v)?;
                }
                out
            } else { e.to_owned() }
        }
        ExprView::Proj(v) => {
            let child = v.struct_(rt)?;
            let result = traverse(rt, child, ctx, session)?;
            let Some(value) = result.borrow().ok() else { return Ok(result); };
            if value.same(child) { e.to_owned() } else {
                let name = v.type_name(rt)?.to_owned();
                let index = v.idx(rt)?.to_owned();
                mk_proj(rt, name, index, value.to_owned())?
            }
        }
        ExprView::Mdata(v) => {
            let child = v.expr(rt)?;
            let result = traverse(rt, child, ctx, session)?;
            let Some(value) = result.borrow().ok() else { return Ok(result); };
            if value.same(child) { e.to_owned() } else {
                let data = v.data(rt)?.to_owned();
                mk_mdata(rt, data, value.to_owned())?
            }
        }
        ExprView::ForallE(_) | ExprView::Lam(_) => {
            session.exit(rt, &[])?;
            let result = if matches!(view, ExprView::ForallE(_)) {
                visit_call!(rt, lean_rt::calls::mark_visit_forall, ctx, e.to_owned())?
            } else {
                visit_call!(rt, lean_rt::calls::mark_visit_lambda, ctx, e.to_owned())?
            };
            let Some(value) = result.borrow().ok() else { return Ok(result); };
            value.to_owned()
        }
        _ => return Ok(io_ok(e.to_owned())),
    };
    cache(rt, ctx.map, e, value.clone())?;
    Ok(io_ok(value))
}

lean_rt::prim! {
    fn visit[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindMarkNestedSubsingletonsGrindMarkNestedSubsingleto => (e, map, methods, grind_ctx, grind_state, sym_ctx, sym_state, mctx, ms, cctx, cs, _w) -> Obj<IoResult<lean::Expr>> {
        let meta = MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs };
        let ctx = Context { map, methods, grind_ctx, grind_state, sym_ctx, sym_state, meta };
        let mut session = MetaSession::new(meta);
        let res = traverse(rt, e.borrow(), ctx, &mut session);
        let exit_res = session.exit(rt, &[]);
        let out = res?;
        exit_res?;
        Ok(out)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(visit::<C>());
}
