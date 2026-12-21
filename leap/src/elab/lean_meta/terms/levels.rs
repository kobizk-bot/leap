//! Lean's universe-parameter substitution, on expression objects and native handles.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::Array;

pub(in crate::elab::lean_meta) fn instantiate_frozen_level<C: Core>(
    rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, u: Ref<lean::Level>,
) -> R<Obj<lean::Level>> {
    instantiate_frozen_level_compress(rt, mctx, u, None)
}

pub(in crate::elab::lean_meta) fn instantiate_frozen_level_compress<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    u: Ref<lean::Level>,
    compress: Option<&mut Vec<(Obj<lean::Name>, Obj<lean::Level>)>>,
) -> R<Obj<lean::Level>> {
    instantiate_level_compress_go(rt, mctx, u, compress, None)
}

pub(in crate::elab::lean_meta) fn instantiate_unsynced_level_compress<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    u: Ref<lean::Level>,
    compress: Option<&mut Vec<(Obj<lean::Name>, Obj<lean::Level>)>>,
    needs_sync: &mut bool,
) -> R<Obj<lean::Level>> {
    instantiate_level_compress_go(rt, mctx, u, compress, Some(needs_sync))
}

fn instantiate_level_compress_go<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<lean::MetavarContext>,
    u: Ref<lean::Level>,
    mut compress: Option<&mut Vec<(Obj<lean::Name>, Obj<lean::Level>)>>,
    mut needs_sync: Option<&mut bool>,
) -> R<Obj<lean::Level>> {
    fn visit<C: Core>(
        rt: &mut Rt<H<C>>, mctx: Ref<lean::MetavarContext>, u: Ref<lean::Level>,
        cache: &mut FxHashMap<usize, Obj<lean::Level>>,
        compress: &mut Option<&mut Vec<(Obj<lean::Name>, Obj<lean::Level>)>>,
        needs_sync: &mut Option<&mut bool>,
    ) -> R<Obj<lean::Level>> {
        if constructors::level_bits(rt, u)? & (1 << 32) == 0 {
            return Ok(u.to_owned());
        }
        if let Some(value) = cache.get(&u.addr()) { return Ok(value.clone()); }
        let (imax, lhs, rhs) = match u.view(rt)? {
            LevelView::Mvar(v) => {
                let id = inspect_level_id(rt, v)?;
                let value = match crate::elab::lean_meta::phm::id_value(mctx.l_assignment(), id) {
                    Some(level) => {
                        let new = visit(rt, mctx, level, cache, compress, needs_sync)?;
                        if !new.borrow().same(level) && let Some(out) = compress.as_deref_mut() {
                            out.push((id.to_owned(), new.clone()));
                        }
                        new
                    }
                    None => {
                        if let Some(flag) = needs_sync.as_deref_mut()
                            && crate::elab::lean_meta::phm::id_value(mctx.l_decls(), id).is_none()
                        {
                            *flag = true;
                        }
                        u.to_owned()
                    }
                };
                cache.insert(u.addr(), value.clone());
                return Ok(value);
            }
            LevelView::Succ(v) => {
                let old = v.field0(rt)?;
                let new = visit(rt, mctx, old, cache, compress, needs_sync)?;
                let value = if new.borrow().same(old) { u.to_owned() }
                    else { constructors::mk_level_succ(rt, new)? };
                cache.insert(u.addr(), value.clone());
                return Ok(value);
            }
            LevelView::Max(v) => (false, v.field0(rt)?, v.field1(rt)?),
            LevelView::Imax(v) => (true, v.field0(rt)?, v.field1(rt)?),
            LevelView::Zero | LevelView::Param(_) => unreachable!("a level containing a metavariable"),
        };
        let a = visit(rt, mctx, lhs, cache, compress, needs_sync)?;
        let b = visit(rt, mctx, rhs, cache, compress, needs_sync)?;
        let value = if a.borrow().same(lhs) && b.borrow().same(rhs) { u.to_owned() }
            else if imax { mk_imax(rt, a, b)? } else { mk_max(rt, a, b)? };
        cache.insert(u.addr(), value.clone());
        Ok(value)
    }
    visit(rt, mctx, u, &mut FxHashMap::default(), &mut compress, &mut needs_sync)
}

/// `l = base + k`.
fn offset<'a, C: Core>(rt: &mut Rt<H<C>>, mut l: Ref<'a, lean::Level>) -> R<(Ref<'a, lean::Level>, u64)> {
    let mut k = 0;
    while let LevelView::Succ(v) = l.view(rt)? {
        l = v.field0(rt)?;
        k += 1;
    }
    Ok((l, k))
}

/// `l` as a numeral, when it is explicit.
fn explicit<C: Core>(rt: &mut Rt<H<C>>, l: Ref<lean::Level>) -> R<Option<u64>> {
    let (base, k) = offset(rt, l)?;
    Ok(matches!(base.view(rt)?, LevelView::Zero).then_some(k))
}

fn is_zero<C: Core>(rt: &mut Rt<H<C>>, l: Ref<lean::Level>) -> R<bool> {
    Ok(matches!(l.view(rt)?, LevelView::Zero))
}

/// `Level.isNeverZero` (the C++ `is_not_zero`).
fn is_never_zero<C: Core>(rt: &mut Rt<H<C>>, l: Ref<lean::Level>) -> R<bool> {
    Ok(match l.view(rt)? {
        LevelView::Zero | LevelView::Param(_) | LevelView::Mvar(_) => false,
        LevelView::Succ(_) => true,
        LevelView::Max(v) => { let (a, b) = (v.field0(rt)?, v.field1(rt)?); is_never_zero(rt, a)? || is_never_zero(rt, b)? }
        LevelView::Imax(v) => { let b = v.field1(rt)?; is_never_zero(rt, b)? }
    })
}

/// Whether `l` is `max a b` with `x` one of `a` and `b`.
fn max_has<C: Core>(rt: &mut Rt<H<C>>, l: Ref<lean::Level>, x: Ref<lean::Level>) -> R<bool> {
    let LevelView::Max(v) = l.view(rt)? else { return Ok(false) };
    let (a, b) = (v.field0(rt)?, v.field1(rt)?);
    Ok(level_eq(rt, a, x)? || level_eq(rt, b, x)?)
}

/// `max u v` as the C++ `mk_max` builds it, which `instantiateMVars` and `instantiateLevelMVars` rebuild changed
/// levels with: unlike `mkLevelMax'`, it keeps `max 1 (u+1)` (an explicit level is dropped only beside another
/// explicit one), and drops a level only beside a `max` that has it as an argument.
fn mk_max<C: Core>(rt: &mut Rt<H<C>>, u: Obj<lean::Level>, v: Obj<lean::Level>) -> R<Obj<lean::Level>> {
    let (x, y) = (u.borrow(), v.borrow());
    if let (Some(a), Some(b)) = (explicit(rt, x)?, explicit(rt, y)?) {
        return Ok(if a >= b { u } else { v });
    }
    if level_eq(rt, x, y)? || is_zero(rt, y)? {
        return Ok(u);
    }
    if is_zero(rt, x)? || max_has(rt, y, x)? {
        return Ok(v);
    }
    if max_has(rt, x, y)? {
        return Ok(u);
    }
    let ((xb, xk), (yb, yk)) = (offset(rt, x)?, offset(rt, y)?);
    if level_eq(rt, xb, yb)? {
        return Ok(if xk > yk { u } else { v });
    }
    constructors::mk_level_max(rt, false, u, v)
}

/// `imax u v` as the C++ `mk_imax` builds it: `imax 0 u` and `imax 1 u` are `u`.
fn mk_imax<C: Core>(rt: &mut Rt<H<C>>, u: Obj<lean::Level>, v: Obj<lean::Level>) -> R<Obj<lean::Level>> {
    let (x, y) = (u.borrow(), v.borrow());
    if is_never_zero(rt, y)? {
        return mk_max(rt, u, v);
    }
    if is_zero(rt, y)? || is_zero(rt, x)? || explicit(rt, x)? == Some(1) {
        return Ok(v);
    }
    if level_eq(rt, x, y)? {
        return Ok(u);
    }
    constructors::mk_level_max(rt, true, u, v)
}

/// Lean's `mkLevelMaxCore` (`Lean.mkLevelMax'` when `fallback` is `None`, `Lean.simpLevelMax'` when `Some(d)`).
fn mk_level_max_core<C: Core>(
    rt: &mut Rt<H<C>>, u: Obj<lean::Level>, v: Obj<lean::Level>, fallback: Option<Ref<lean::Level>>,
) -> R<Obj<lean::Level>> {
    let (x, y) = (u.borrow(), v.borrow());
    if level_eq(rt, x, y)? { return Ok(u); }
    if is_zero(rt, x)? { return Ok(v); }
    if is_zero(rt, y)? { return Ok(u); }
    let ((xb, xk), (yb, yk)) = (offset(rt, x)?, offset(rt, y)?);
    let x_explicit = matches!(xb.view(rt)?, LevelView::Zero);
    let y_explicit = matches!(yb.view(rt)?, LevelView::Zero);
    if (y_explicit && xk >= yk) || max_has(rt, x, y)? { return Ok(u); }
    if (x_explicit && yk >= xk) || max_has(rt, y, x)? { return Ok(v); }
    if level_eq(rt, xb, yb)? {
        return Ok(if xk >= yk { u } else { v });
    }
    match fallback {
        Some(d) => Ok(d.to_owned()),
        None => constructors::mk_level_max(rt, false, u, v),
    }
}

/// Lean's `mkLevelIMaxCore` (`Lean.mkLevelIMax'` when `fallback` is `None`, `Lean.simpLevelIMax'` when `Some(d)`).
fn mk_level_imax_core<C: Core>(
    rt: &mut Rt<H<C>>, u: Obj<lean::Level>, v: Obj<lean::Level>, fallback: Option<Ref<lean::Level>>,
) -> R<Obj<lean::Level>> {
    let (x, y) = (u.borrow(), v.borrow());
    if is_never_zero(rt, y)? { return mk_level_max_core(rt, u, v, None); }
    if is_zero(rt, y)? || is_zero(rt, x)? { return Ok(v); }
    if level_eq(rt, x, y)? { return Ok(u); }
    match fallback {
        Some(d) => Ok(d.to_owned()),
        None => constructors::mk_level_max(rt, true, u, v),
    }
}

/// Universe parameter names and their levels, borrowed from the caller's lists or arrays.
type Params<'a> = smallvec::SmallVec<[(Ref<'a, lean::Name>, Ref<'a, lean::Level>); 4]>;

struct Subst<'a, const CACHE: bool> {
    params: Params<'a>,
    exprs: FxHashMap<usize, Obj<lean::Expr>>,
}

impl<const CACHE: bool> Subst<'_, CACHE> {
    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, u: Ref<lean::Level>) -> R<Obj<lean::Level>> {
        if u.is_scalar() { return Ok(u.to_owned()); }
        match u.view(rt)? {
            LevelView::Param(v) => {
                let n = v.field0(rt)?;
                Ok(self.params.iter().find(|(p, _)| p.eq(n)).map_or_else(|| u.to_owned(), |&(_, v)| v.to_owned()))
            }
            LevelView::Succ(v) => {
                if (v.data(rt)? >> 33) & 1 == 0 { return Ok(u.to_owned()); }
                let old = v.field0(rt)?;
                let new = self.level(rt, old)?;
                if new.borrow().same(old) { drop(new); Ok(u.to_owned()) }
                else { constructors::mk_level_succ(rt, new) }
            }
            LevelView::Max(v) => {
                if (v.data(rt)? >> 33) & 1 == 0 { return Ok(u.to_owned()); }
                let (old_a, old_b) = (v.field0(rt)?, v.field1(rt)?);
                self.update(rt, false, u, old_a, old_b)
            }
            LevelView::Imax(v) => {
                if (v.data(rt)? >> 33) & 1 == 0 { return Ok(u.to_owned()); }
                let (old_a, old_b) = (v.field0(rt)?, v.field1(rt)?);
                self.update(rt, true, u, old_a, old_b)
            }
            LevelView::Zero | LevelView::Mvar(_) => Ok(u.to_owned()),
        }
    }

    /// `updateMax!` (`updateIMax!` when `imax`) of `u` with its children `old_a` and `old_b` substituted: it simplifies
    /// even when they are unchanged, matching Lean's `mkLevelMax'` / `simpLevelMax'` / `mkLevelIMax'` / `simpLevelIMax'`.
    fn update<C: Core>(&mut self, rt: &mut Rt<H<C>>, imax: bool, u: Ref<lean::Level>, old_a: Ref<lean::Level>, old_b: Ref<lean::Level>) -> R<Obj<lean::Level>> {
        let a = self.level(rt, old_a)?;
        let b = self.level(rt, old_b)?;
        let fallback = (a.borrow().same(old_a) && b.borrow().same(old_b)).then_some(u);
        if imax {
            mk_level_imax_core(rt, a, b, fallback)
        } else {
            mk_level_max_core(rt, a, b, fallback)
        }
    }

    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E) -> R<Obj<lean::Expr>> {
        if (expr_flags(rt, e)? >> 43) & 1 == 0 { return Ok(e.to_owned()); }
        if CACHE && let Some(r) = self.exprs.get(&e.addr()) { return Ok(r.clone()); }
        // A child substituted, and whether it changed.
        macro_rules! sub {
            ($old:expr) => {{ let old = $old; let new = self.expr(rt, old)?; let changed = !new.borrow().same(old); (new, changed) }};
        }
        let result = match e.view(rt)? {
            ExprView::Sort(v) => {
                let old = v.u(rt)?;
                let new = self.level(rt, old)?;
                if new.borrow().same(old) { drop(new); e.to_owned() }
                else { constructors::mk_sort(rt, new)? }
            }
            ExprView::Const(v) => {
                let mut changed = false;
                let mut levels = smallvec::SmallVec::<[Obj<lean::Level>; 4]>::new();
                for u in v.us(rt)?.iter() {
                    let w = self.level(rt, u)?;
                    changed |= !u.same(w.borrow());
                    levels.push(w);
                }
                if !changed {
                    drop(levels);
                    e.to_owned()
                } else {
                    let ls = Obj::<List<lean::Level>>::list_of(levels.into_iter());
                    let name = v.decl_name(rt)?.to_owned();
                    constructors::mk_const(rt, name, ls)?
                }
            }
            ExprView::App(v) => {
                let (f, cf) = sub!(v.fn_(rt)?);
                let (a, ca) = sub!(v.arg(rt)?);
                if cf || ca { mk_app(rt, f, a)? } else { drop((f, a)); e.to_owned() }
            }
            ExprView::Lam(v) => {
                let n = v.binder_name(rt)?.to_owned();
                let (ty, ct) = sub!(v.binder_type(rt)?);
                let (b, cb) = sub!(v.body(rt)?);
                if ct || cb { let bi = v.binder_info(rt)?; mk_binding(rt, LAM, n, ty, b, bi)? } else { drop((n, ty, b)); e.to_owned() }
            }
            ExprView::ForallE(v) => {
                let n = v.binder_name(rt)?.to_owned();
                let (ty, ct) = sub!(v.binder_type(rt)?);
                let (b, cb) = sub!(v.body(rt)?);
                if ct || cb { let bi = v.binder_info(rt)?; mk_binding(rt, FORALL, n, ty, b, bi)? } else { drop((n, ty, b)); e.to_owned() }
            }
            ExprView::LetE(v) => {
                let n = v.decl_name(rt)?.to_owned();
                let (ty, ct) = sub!(v.type_(rt)?);
                let (val, cv) = sub!(v.value(rt)?);
                let (b, cb) = sub!(v.body(rt)?);
                if ct || cv || cb { let nd = v.nondep(rt)?; mk_let(rt, n, ty, val, b, nd)? } else { drop((n, ty, val, b)); e.to_owned() }
            }
            ExprView::Mdata(v) => {
                let d = v.data(rt)?.to_owned();
                let (x, cx) = sub!(v.expr(rt)?);
                if cx { mk_mdata(rt, d, x)? } else { drop((d, x)); e.to_owned() }
            }
            ExprView::Proj(v) => {
                let (s, i) = (v.type_name(rt)?.to_owned(), v.idx(rt)?.to_owned());
                let (x, cx) = sub!(v.struct_(rt)?);
                if cx { mk_proj(rt, s, i, x)? } else { drop((s, i, x)); e.to_owned() }
            }
            _ => e.to_owned(),
        };
        if CACHE {
            self.exprs.insert(e.addr(), result.clone());
        }
        Ok(result)
    }
}

fn substitute<C: Core, const CACHE: bool>(rt: &mut Rt<H<C>>, e: E, params: Params) -> R<Obj<lean::Expr>> {
    if params.is_empty() { return Ok(e.to_owned()); }
    // On the engine's terms, its substitution is Lean's: its `max` and `imax` are `mkLevelMax'` and `mkLevelIMax'`,
    // and interned levels make the `update*!` functions' pointer tests identities.
    if e.is_external() && let Some(native) = known_expr(&mut rt.host, e)? {
        let mut ps = smallvec::SmallVec::<[crate::name::Name; 4]>::new();
        let mut us = smallvec::SmallVec::<[crate::level::Level; 4]>::new();
        for &(p, u) in &params {
            let Some(u) = super::super::handles::known_level(&mut rt.host, u.erase())? else { return Subst::<CACHE>::new(params).expr(rt, e) };
            ps.push(super::super::syntax::native_name_ref(&mut rt.host, p));
            us.push(u);
        }
        let r = rt.elab().m.st().instantiate_lparams(native, &ps, &us);
        return Ok(if r == native { e.to_owned() } else { super::super::handles::term(&mut rt.host, r) });
    }
    Subst::<CACHE>::new(params).expr(rt, e)
}

impl<'a, const CACHE: bool> Subst<'a, CACHE> {
    fn new(params: Params<'a>) -> Self { Subst { params, exprs: FxHashMap::default() } }
}

/// `instantiateLevelParams e ps us` on the lists `ps` and `us`.
pub(in crate::elab::lean_meta) fn instantiate_list<C: Core, const CACHE: bool>(rt: &mut Rt<H<C>>, e: E, ps: Ref<List<lean::Name>>, us: Ref<List<lean::Level>>) -> R<Obj<lean::Expr>> {
    if ps.is_scalar() || us.is_scalar() || (expr_flags(rt, e)? >> 43) & 1 == 0 {
        return Ok(e.to_owned());
    }
    substitute::<C, CACHE>(rt, e, ps.iter().zip(us.iter()).collect())
}

/// `ls.mapMono (·.instantiateParams ps us)` on Lean level lists, zero-copy when unchanged.
pub(in crate::elab::lean_meta) fn instantiate_level_list<C: Core>(
    rt: &mut Rt<H<C>>,
    ls: Ref<List<lean::Level>>,
    ps: Ref<List<lean::Name>>,
    us: Ref<List<lean::Level>>,
) -> R<Obj<List<lean::Level>>> {
    if ls.is_scalar() || ps.is_scalar() || us.is_scalar() {
        return Ok(ls.to_owned());
    }
    let mut subst = Subst::<false>::new(ps.iter().zip(us.iter()).collect());
    let mut out: smallvec::SmallVec<[Obj<lean::Level>; 4]> = smallvec::SmallVec::new();
    let mut changed = false;
    for l in ls.iter() {
        let nl = subst.level(rt, l)?;
        if !nl.borrow().same(l) {
            changed = true;
        }
        out.push(nl);
    }
    if !changed {
        return Ok(ls.to_owned());
    }
    Ok(Obj::list_of(out.into_iter()))
}

/// `instantiateLevelParamsArray e ps us` on the arrays `ps` and `us`.
fn instantiate_array<C: Core>(rt: &mut Rt<H<C>>, e: E, ps: Ref<Array<lean::Name>>, us: Ref<Array<lean::Level>>) -> R<Obj<lean::Expr>> {
    let n = ps.len().min(us.len());
    if n == 0 || (expr_flags(rt, e)? >> 43) & 1 == 0 {
        return Ok(e.to_owned());
    }
    substitute::<C, true>(rt, e, ps.iter().zip(us.iter()).collect())
}

/// The `ConstantVal` every constant's value starts with (`ConstantInfo.toConstantVal`).
pub(super) fn constant_val(info: Ref<lean::ConstantInfo>) -> Ref<lean::ConstantVal> {
    use lean_rt::views::ConstantInfoView as V;
    match info.view() {
        V::AxiomInfo(v) => v.val().to_constant_val(),
        V::DefnInfo(v) => v.val().to_constant_val(),
        V::ThmInfo(v) => {
            let val = v.val();
            if let Some(cv) = val.erase().external_field(0) {
                cv.downcast().expect("TheoremVal.toConstantVal")
            } else {
                val.to_constant_val()
            }
        }
        V::OpaqueInfo(v) => v.val().to_constant_val(),
        V::QuotInfo(v) => v.val().to_constant_val(),
        V::InductInfo(v) => v.val().to_constant_val(),
        V::CtorInfo(v) => v.val().to_constant_val(),
        V::RecInfo(v) => v.val().to_constant_val(),
    }
}

lean_rt::prim! {
    fn list[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateLevelParams => (e, ps, us) -> Obj<lean::Expr> {
        instantiate_list::<C, true>(rt, e, ps, us)
    }
}
lean_rt::prim! {
    /// `@[extern "lean_expr_instantiate_level_params"]`: `Expr.instantiateLevelParamsImpl`.
    pub(in crate::elab::lean_meta) fn instantiate_level_params_ext[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateLevelParamsImpl => (e, ps, us) -> Obj<lean::Expr> {
        instantiate_list::<C, true>(rt, e, ps, us)
    }
}
lean_rt::prim! {
    fn list_no_cache[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateLevelParamsNoCache => (e, ps, us) -> Obj<lean::Expr> {
        instantiate_list::<C, false>(rt, e.borrow(), ps.borrow(), us.borrow())
    }
}
lean_rt::prim! {
    fn constant_type[C: Core](rt: H<C>) for lean_rt::overrides::ConstantInfoInstantiateTypeLevelParams => (info, us) -> Obj<lean::Expr> {
        let value = constant_val(info);
        instantiate_list::<C, true>(rt, value.type_(), value.level_params(), us)
    }
}
lean_rt::prim! {
    fn list_core_no_cache[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateLevelParamsNoCacheReplace => (ps, us, e) -> Obj<lean::Expr> {
        instantiate_list::<C, false>(rt, e.borrow(), ps.borrow(), us.borrow())
    }
}
lean_rt::prim! {
    fn array[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateLevelParamsArray => (e, ps, us) -> Obj<lean::Expr> {
        instantiate_array(rt, e, ps.borrow(), us.borrow())
    }
}
lean_rt::prim! {
    fn array_core[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateLevelParamsCoreArray => (ps, us, e) -> Obj<lean::Expr> {
        instantiate_array(rt, e, ps.borrow(), us.borrow())
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(list::<C>());
    rt.over_sig(list_no_cache::<C>());
    rt.over_sig(list_core_no_cache::<C>());
    rt.over_sig(constant_type::<C>());
    rt.over_sig(array::<C>());
    rt.over_sig(array_core::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::super::handles::term as expr;
    use lean_rt::typed::Fun;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn universe_substitution_equals_lean_on_objects_and_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                // Lean's own substitution throughout, for the expected terms.
                for name in ["Lean.Expr.replaceNoCache._at_.Lean.Expr.instantiateLevelParamsNoCache.spec_1", "Lean.Expr.instantiateLevelParamsNoCache", "Lean.ConstantInfo.instantiateTypeLevelParams", "Lean.Expr.instantiateLevelParams", "Lean.Expr.instantiateLevelParamsArray", "Lean.Expr.instantiateLevelParamsCore._at_.Lean.Expr.instantiateLevelParamsArray.spec_0"] {
                    let f = super::super::super::fun(rt, name);
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
                let fl: Fun<(Ref<lean::Expr>, Ref<List<lean::Name>>, Ref<List<lean::Level>>), Obj<lean::Expr>> = { let f = super::super::super::fun(rt, "Lean.Expr.instantiateLevelParams"); rt.typed_fn(f) };
                let fa: Fun<(Ref<lean::Expr>, Obj<Array<lean::Name>>, Obj<Array<lean::Level>>), Obj<lean::Expr>> = { let f = super::super::super::fun(rt, "Lean.Expr.instantiateLevelParamsArray"); rt.typed_fn(f) };
                let fnc: Fun<(Obj<lean::Expr>, Obj<List<lean::Name>>, Obj<List<lean::Level>>), Obj<lean::Expr>> = { let f = super::super::super::fun(rt, "Lean.Expr.instantiateLevelParamsNoCache"); rt.typed_fn(f) };
                let fc: Fun<(Ref<lean::ConstantInfo>, Ref<List<lean::Level>>), Obj<lean::Expr>> = { let f = super::super::super::fun(rt, "Lean.ConstantInfo.instantiateTypeLevelParams"); rt.typed_fn(f) };
                let names = ["u", "v", "w"].map(Obj::<lean::Name>::of_str);
                let mut levels = vec![Obj::<lean::Level>::zero_impl()];
                for n in &names { levels.push(constructors::mk_level_param(n.clone())); }
                levels.push(constructors::mk_level_succ(rt, levels[1].clone()).unwrap());
                for imax in [false, true] {
                    for pair in [[1, 1], [1, 2], [1, 0], [0, 1], [0, 0], [4, 1]] {
                        levels.push(constructors::mk_level_max(rt, imax, levels[pair[0]].clone(), levels[pair[1]].clone()).unwrap());
                    }
                }
                let mut roots = Vec::new();
                for u in &levels { roots.push(constructors::mk_sort(rt, u.clone()).unwrap()); }
                let ls = Obj::<List<lean::Level>>::list_of(levels.iter().cloned());
                roots.push(constructors::mk_const(rt, names[0].clone(), ls).unwrap());
                let last = roots.len() - 1;
                roots.push(mk_app(rt, roots[last].clone(), roots[1].clone()).unwrap());
                for kind in [LAM, FORALL] { roots.push(mk_binding(rt, kind, names[0].clone(), roots[1].clone(), roots[last].clone(), 1).unwrap()); }
                roots.push(mk_let(rt, names[0].clone(), roots[1].clone(), roots[last].clone(), roots[last].clone(), false).unwrap());
                roots.push(mk_proj(rt, names[0].clone(), Obj::small(0), roots[last].clone()).unwrap());
                let ordinary = roots.clone();
                for e in ordinary {
                    let native = super::super::super::handles::to_expr(&mut rt.host, e.borrow().erase()).unwrap();
                    roots.push(expr(&mut rt.host, native));
                }
                for (p, q) in [(0, 1), (1, 2), (0, 0)] {
                    for us in [vec![], vec![0], vec![2, 1], vec![4, 0, 3]] {
                        let ps = [names[p].clone(), names[q].clone()];
                        let us: Vec<Obj<lean::Level>> = us.into_iter().map(|i| levels[i].clone()).collect();
                        let (pl, ul) = (Obj::<List<lean::Name>>::list_of(ps.iter().cloned()), Obj::<List<lean::Level>>::list_of(us.iter().cloned()));
                        let (pa, ua) = (Obj::<Array<lean::Name>>::array_of(ps.iter().cloned()), Obj::<Array<lean::Level>>::array_of(us.iter().cloned()));
                        for e in &roots {
                            let cv = || Obj::<lean::ConstantVal>::new(names[0].clone(), pl.clone(), e.clone());
                            for info in [
                                Obj::<lean::ConstantInfo>::axiom_info(Obj::<lean::AxiomVal>::new(cv(), false)),
                                Obj::<lean::ConstantInfo>::thm_info(Obj::<lean::TheoremVal>::new(cv(), e.clone(), Obj::list_of(std::iter::empty()))),
                                Obj::<lean::ConstantInfo>::opaque_info(Obj::<lean::OpaqueVal>::new(cv(), e.clone(), false, Obj::list_of(std::iter::empty()))),
                                Obj::<lean::ConstantInfo>::quot_info(Obj::<lean::QuotVal>::new(cv(), 0)),
                            ] {
                                let expected = rt.call_fn(fc, (info.borrow(), ul.borrow())).unwrap();
                                let value = constant_val(info.borrow());
                                let actual = instantiate_list::<Native, true>(rt, value.type_(), value.level_params(), ul.borrow()).unwrap();
                                assert!(eq(rt, actual.borrow(), expected.borrow(), true).unwrap());
                            }
                            let expected = rt.call_fn(fl, (e.borrow(), pl.borrow(), ul.borrow())).unwrap();
                            let actual = instantiate_list::<Native, true>(rt, e.borrow(), pl.borrow(), ul.borrow()).unwrap();
                            let expected_nc = rt.call_fn(fnc, (e.clone(), pl.clone(), ul.clone())).unwrap();
                            let actual_nc = instantiate_list::<Native, false>(rt, e.borrow(), pl.borrow(), ul.borrow()).unwrap();
                            let expected_a = rt.call_fn(fa, (e.borrow(), pa.clone(), ua.clone())).unwrap();
                            let actual_a = instantiate_array(rt, e.borrow(), pa.borrow(), ua.borrow()).unwrap();
                            for (actual, expected) in [(actual, expected), (actual_nc, expected_nc), (actual_a, expected_a)] {
                                assert!(eq(rt, actual.borrow(), expected.borrow(), true).unwrap());
                                assert_eq!(expr_data(rt, actual.borrow()).unwrap(), expr_data(rt, expected.borrow()).unwrap());
                            }
                        }
                    }
                }
                drop(roots);
            });
        }).unwrap().join().unwrap();
    }
}
