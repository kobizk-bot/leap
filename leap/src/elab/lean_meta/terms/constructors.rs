//! Lean's binding constructors, including their computed `Expr.data` fields.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::name::{mix_hash, mix_hash32};
use lean_rt::view::Str;
use lean_rt::views::NameView;

/// `lean_nat_hash` over a `BigUint` magnitude: folds little-endian 64-bit limbs with `mix_hash`.
pub(crate) fn bignat_hash(n: &num_bigint::BigUint) -> u64 {
    let mut h = 0u64;
    for (i, w) in n.iter_u64_digits().enumerate() {
        h = if i == 0 { w } else { mix_hash(h, w) };
    }
    h
}

/// `Level.data` of a level: `zero`'s constant, a handle's or Lean's object's computed field.
pub(in super::super) fn level_bits<C: Core>(rt: &mut Rt<H<C>>, u: Ref<lean::Level>) -> R<u64> {
    Ok(match u.view(rt)? {
        LevelView::Zero => 2221,
        LevelView::Succ(v) => v.data(rt)?,
        LevelView::Max(v) => v.data(rt)?,
        LevelView::Imax(v) => v.data(rt)?,
        LevelView::Param(v) => v.data(rt)?,
        LevelView::Mvar(v) => v.data(rt)?,
    })
}

/// `Expr.data` of `fvar` (`kind` [`FVAR`]) or `mvar` of `name`.
pub(crate) fn variable_data(name: Ref<lean::Name>, kind: usize) -> u64 {
    let h = mix_hash(if kind == FVAR { 13 } else { 17 }, mix_hash(0, name.hash()));
    (h as u32 as u64) | (1 << if kind == FVAR { 40 } else { 41 })
}

/// `Expr.data` of `sort u`.
pub(crate) fn sort_data<C: Core>(rt: &mut Rt<H<C>>, u: Ref<lean::Level>) -> R<u64> {
    let u = level_bits(rt, u)?;
    Ok((mix_hash(11, u as u32 as u64) as u32 as u64) | ((u & (3 << 32)) << 10))
}

/// `Expr.data` of `const n us`.
pub(crate) fn const_data<C: Core>(rt: &mut Rt<H<C>>, n: Ref<lean::Name>, us: Ref<List<lean::Level>>) -> R<u64> {
    let mut hash = 7;
    let mut flags = 0;
    for u in us.iter() {
        let data = level_bits(rt, u)?;
        hash = mix_hash(hash, data as u32 as u64);
        flags |= data;
    }
    let hash = mix_hash(5, mix_hash(n.hash(), hash));
    Ok((hash as u32 as u64) | ((flags & (3 << 32)) << 10))
}

/// `Expr.data` of `app f a`.
pub(crate) fn app_data<C: Core>(rt: &mut Rt<H<C>>, f: E, a: E) -> R<u64> {
    Ok(lean_rt::prog::expr_app_data(expr_data(rt, f)?, expr_data(rt, a)?))
}

/// `Expr.data` of a binder over `ty` and `body` (`lam` seed 29, `forallE` seed 31), or of a `letE` with `value`
/// (`nondep` seed 41, dep seed 37).
pub(crate) fn binding_data<C: Core>(rt: &mut Rt<H<C>>, seed: u32, ty: E, value: Option<E>, body: E) -> R<u64> {
    let ty = expr_data(rt, ty)?;
    let body = expr_data(rt, body)?;
    let mut depth = ((ty >> 32) & 255).max((body >> 32) & 255);
    let mut range = (ty >> 44).max((body >> 44).saturating_sub(1));
    let mut flags = ty | body;
    let mut hash = mix_hash32(seed, ty as u32);
    if let Some(value) = value {
        let value = expr_data(rt, value)?;
        depth = depth.max((value >> 32) & 255);
        range = range.max(value >> 44);
        flags |= value;
        hash = mix_hash32(hash, value as u32);
    }
    hash = mix_hash32(hash, body as u32);
    depth += 1;
    Ok((hash as u64) | (depth.min(255) << 32) | (flags & (15 << 40)) | (range << 44))
}

/// `Expr.sort u`.
pub(in super::super) fn mk_sort<C: Core>(rt: &mut Rt<H<C>>, u: Obj<lean::Level>) -> R<Obj<lean::Expr>> {
    let data = sort_data(rt, u.borrow())?;
    Ok(Obj::<lean::Expr>::sort_impl(data, u))
}
/// `Expr.fvar id`.
pub(in super::super) fn mk_fvar(id: Obj<lean::FVarId>) -> Obj<lean::Expr> {
    Obj::<lean::Expr>::fvar_impl(variable_data(id.borrow(), FVAR), id)
}
/// `Expr.mvar id`.
pub(in super::super) fn mk_mvar(id: Obj<lean::MVarId>) -> Obj<lean::Expr> {
    Obj::<lean::Expr>::mvar_impl(variable_data(id.borrow(), MVAR), id)
}
/// `Expr.const n us`.
pub(in super::super) fn mk_const<C: Core>(rt: &mut Rt<H<C>>, n: Obj<lean::Name>, us: Obj<List<lean::Level>>) -> R<Obj<lean::Expr>> {
    let data = const_data(rt, n.borrow(), us.borrow())?;
    Ok(Obj::<lean::Expr>::const_impl(data, n, us))
}
/// `Expr.app f a`.
pub(in super::super) fn mk_app<C: Core>(rt: &mut Rt<H<C>>, f: Obj<lean::Expr>, a: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    rt.mk_app(f, a)
}
/// `Expr.lam` (`kind` [`LAM`]) or `Expr.forallE` of binder name `n`, type `ty`, body `body` and info `bi`.
pub(in super::super) fn mk_binding<C: Core>(rt: &mut Rt<H<C>>, kind: usize, n: Obj<lean::Name>, ty: Obj<lean::Expr>, body: Obj<lean::Expr>, bi: u8) -> R<Obj<lean::Expr>> {
    let data = binding_data(rt, if kind == LAM { 29 } else { 31 }, ty.borrow(), None, body.borrow())?;
    Ok(if kind == LAM { Obj::<lean::Expr>::lam_impl(data, n, ty, body, bi) } else { Obj::<lean::Expr>::forall_e_impl(data, n, ty, body, bi) })
}
/// `Expr.letE n ty value body nondep`.
pub(in super::super) fn mk_let<C: Core>(rt: &mut Rt<H<C>>, n: Obj<lean::Name>, ty: Obj<lean::Expr>, value: Obj<lean::Expr>, body: Obj<lean::Expr>, nondep: bool) -> R<Obj<lean::Expr>> {
    let data = binding_data(rt, if nondep { 41 } else { 37 }, ty.borrow(), Some(value.borrow()), body.borrow())?;
    Ok(Obj::<lean::Expr>::let_e_impl(data, n, ty, value, body, nondep))
}

/// Instantiate loose bound variables `s..s+subst.len()` in store expression `root` directly from the native store,
/// keeping subterms without loose variables in range as native handles and constructing changed nodes as plain Lean
/// `Expr` objects without projecting intermediate handles.
pub(in crate::elab::lean_meta) fn instantiate_native_expr<C: Core>(
    rt: &mut Rt<H<C>>,
    root: crate::expr::Expr,
    s: u32,
    subst: &[E<'_>],
    rev: bool,
) -> R<Obj<lean::Expr>> {
    use crate::expr::E as Node;
    let n = subst.len();
    if n == 0 || s >= rt.elab().m.st_ref().ex.lbr(root) {
        return Ok(super::super::handles::term(&mut rt.host, root));
    }
    let mut cache: FxHashMap<(u32, u32), Obj<lean::Expr>> = FxHashMap::default();
    let mut stack = vec![(root, 0u32, false)];
    while let Some((x, off, ready)) = stack.pop() {
        let key = (x.0, off);
        if cache.contains_key(&key) {
            continue;
        }
        let s1 = s.checked_add(off);
        let lbr = rt.elab().m.st_ref().ex.lbr(x);
        if s1.is_none_or(|s1| s1 >= lbr) {
            let o = super::super::handles::term(&mut rt.host, x);
            cache.insert(key, o);
            continue;
        }
        let s1 = s1.unwrap();
        let node = rt.elab().m.st_ref().get(x);
        if !ready {
            match node {
                Node::BVar(i) => {
                    let k = (i - s1) as usize;
                    let o = if k < n {
                        let v = if rev { subst[n - 1 - k] } else { subst[k] };
                        if off == 0 { v.to_owned() } else { lift(rt, v, 0, off)? }
                    } else {
                        mk_bvar(rt, i as usize - n)?
                    };
                    cache.insert(key, o);
                }
                Node::App(f, a) => {
                    stack.push((x, off, true));
                    stack.push((a, off, false));
                    stack.push((f, off, false));
                }
                Node::Lam(_, _, t, b) | Node::Pi(_, _, t, b) => {
                    stack.push((x, off, true));
                    stack.push((b, off + 1, false));
                    stack.push((t, off, false));
                }
                Node::Let(_, t, v, b, _) => {
                    stack.push((x, off, true));
                    stack.push((b, off + 1, false));
                    stack.push((v, off, false));
                    stack.push((t, off, false));
                }
                Node::Proj(_, _, y) | Node::MData(_, y) => {
                    stack.push((x, off, true));
                    stack.push((y, off, false));
                }
                _ => unreachable!("expression with loose bvars must be BVar or compound"),
            }
            continue;
        }
        let o = match node {
            Node::App(f, a) => {
                let (f, a) = (cache[&(f.0, off)].clone(), cache[&(a.0, off)].clone());
                let data = app_data(rt, f.borrow(), a.borrow())?;
                Obj::<lean::Expr>::app_impl(data, f, a)
            }
            Node::Lam(y, bi, t, b) | Node::Pi(y, bi, t, b) => {
                let kind = if matches!(node, Node::Lam(..)) { LAM } else { FORALL };
                let y = super::super::syntax::lean_name_owned(&mut rt.host, y);
                let (t, b) = (cache[&(t.0, off)].clone(), cache[&(b.0, off + 1)].clone());
                mk_binding(rt, kind, y, t, b, super::super::handles::bi_byte(bi) as u8)?
            }
            Node::Let(y, t, v, b, nondep) => {
                let y = super::super::syntax::lean_name_owned(&mut rt.host, y);
                let (t, v, b) = (
                    cache[&(t.0, off)].clone(),
                    cache[&(v.0, off)].clone(),
                    cache[&(b.0, off + 1)].clone(),
                );
                mk_let(rt, y, t, v, b, nondep)?
            }
            Node::MData(kv, y) => {
                let kv = super::super::handles::kvmap(&mut rt.host, kv)
                    .borrow().downcast::<lean::KVMap>().expect("a KVMap").to_owned();
                let y = cache[&(y.0, off)].clone();
                mk_mdata(rt, kv, y)?
            }
            Node::Proj(s_name, j, y) => {
                let s_name = super::super::syntax::lean_name_owned(&mut rt.host, s_name);
                let j = super::super::handles::projection_index(&mut rt.host, j)
                    .borrow().downcast::<Nat>().expect("a projection index").to_owned();
                let y = cache[&(y.0, off)].clone();
                mk_proj(rt, s_name, j, y)?
            }
            _ => unreachable!("leaf already resolved in pre-order"),
        };
        cache.insert(key, o);
    }
    Ok(cache[&(root.0, 0)].clone())
}

/// `Level.data` from its hash, depth and flags, refusing a depth `mkData` refuses.
fn level_data_word(hash: u64, depth: u64, flags: u64) -> R<u64> {
    if depth >= 1 << 24 { return lean_rt::interp::trap("universe level depth is too big"); }
    Ok((hash as u32 as u64) | (depth << 40) | flags)
}
/// `Level.data` of `succ u`.
pub(crate) fn level_succ_data<C: Core>(rt: &mut Rt<H<C>>, u: Ref<lean::Level>) -> R<u64> {
    let u = level_bits(rt, u)?;
    level_data_word(mix_hash(2243, u as u32 as u64), (u >> 40) + 1, u & (3 << 32))
}
/// `Level.data` of `max u v`, or of `imax u v` when `imax`.
pub(crate) fn level_max_data<C: Core>(rt: &mut Rt<H<C>>, imax: bool, u: Ref<lean::Level>, v: Ref<lean::Level>) -> R<u64> {
    let u = level_bits(rt, u)?;
    let v = level_bits(rt, v)?;
    level_data_word(mix_hash(if imax { 2267 } else { 2251 }, mix_hash(u as u32 as u64, v as u32 as u64)),
        (u >> 40).max(v >> 40) + 1, (u | v) & (3 << 32))
}
/// `Level.data` of `param n`.
pub(crate) fn level_param_data(n: Ref<lean::Name>) -> u64 {
    (mix_hash(2239, n.hash()) as u32 as u64) | 1 << 33
}
/// `Level.data` of `mvar n`.
pub(crate) fn level_mvar_data(n: Ref<lean::LevelMVarId>) -> u64 {
    (mix_hash(2237, mix_hash(0, n.hash())) as u32 as u64) | 1 << 32
}

/// `Level.succ u`.
pub(in super::super) fn mk_level_succ<C: Core>(rt: &mut Rt<H<C>>, u: Obj<lean::Level>) -> R<Obj<lean::Level>> {
    let data = level_succ_data(rt, u.borrow())?;
    Ok(Obj::<lean::Level>::succ_impl(data, u))
}
/// `Level.max u v`, or `Level.imax u v` when `imax`.
pub(in super::super) fn mk_level_max<C: Core>(rt: &mut Rt<H<C>>, imax: bool, u: Obj<lean::Level>, v: Obj<lean::Level>) -> R<Obj<lean::Level>> {
    let data = level_max_data(rt, imax, u.borrow(), v.borrow())?;
    Ok(if imax { Obj::<lean::Level>::imax_impl(data, u, v) } else { Obj::<lean::Level>::max_impl(data, u, v) })
}
/// `Level.param n`.
pub(in super::super) fn mk_level_param(n: Obj<lean::Name>) -> Obj<lean::Level> {
    Obj::<lean::Level>::param_impl(level_param_data(n.borrow()), n)
}
/// `Level.mvar n`.
pub(in super::super) fn mk_level_mvar(n: Obj<lean::LevelMVarId>) -> Obj<lean::Level> {
    Obj::<lean::Level>::mvar_impl(level_mvar_data(n.borrow()), n)
}

/// `Name.hasMacroScopes`: numeric components ending at the string `_hyg`.
fn has_macro_scopes(mut n: Ref<lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => return v.str().bytes() == b"_hyg",
            NameView::Anonymous => return false,
        }
    }
}

lean_rt::prim! {
    fn name_str[C: Core](rt: H<C>) for lean_rt::overrides::NameStrOverride => (p, s) -> Obj<lean::Name> {
        rt.observe_str(s.borrow().addr());
        Ok(Obj::str(p, s))
    }
}
lean_rt::prim! {
    fn name_num[C: Core](_rt: H<C>) for lean_rt::overrides::NameNumOverride => (p, n) -> Obj<lean::Name> { Ok(Obj::num(p, n)) }
}
lean_rt::prim! {
    fn name_append[C: Core](_rt: H<C>) for lean_rt::overrides::NameAppendCore => (prefix, suffix) -> Obj<lean::Name> {
        Ok(prefix.append(suffix.borrow()))
    }
}
lean_rt::prim! {
    /// `Name.append`, which Lean's code runs when either name has macro scopes.
    fn name_append_hygienic[C: Core](rt: H<C>) for lean_rt::overrides::NameAppend => (prefix, suffix) -> Obj<lean::Name> {
        if has_macro_scopes(prefix.borrow()) || has_macro_scopes(suffix.borrow()) {
            return rt.fallback_fn((prefix, suffix));
        }
        Ok(prefix.borrow().append(suffix.borrow()))
    }
}

/// `Name.mkStrN s₁ … sₙ`.
macro_rules! name_strings {
    ($($f:ident: $sig:ident($($s:ident),+);)*) => {$(
        lean_rt::prim! {
            fn $f[C: Core](_rt: H<C>) for lean_rt::overrides::$sig => ($($s),+) -> Obj<lean::Name> {
                let mut name = Obj::<lean::Name>::anonymous_impl();
                $(name = Obj::str(name, $s);)+
                Ok(name)
            }
        }
    )*};
}
name_strings! {
    name_str1: NameMkStr1(s0);
    name_str2: NameMkStr2(s0, s1);
    name_str3: NameMkStr3(s0, s1, s2);
    name_str4: NameMkStr4(s0, s1, s2, s3);
    name_str5: NameMkStr5(s0, s1, s2, s3, s4);
    name_str6: NameMkStr6(s0, s1, s2, s3, s4, s5);
    name_str7: NameMkStr7(s0, s1, s2, s3, s4, s5, s6);
    name_str8: NameMkStr8(s0, s1, s2, s3, s4, s5, s6, s7);
}

lean_rt::prim! {
    fn sort[C: Core](rt: H<C>) for lean_rt::overrides::MkSort => (u) -> Obj<lean::Expr> { mk_sort(rt, u) }
}

lean_rt::prim! {
    fn sort_1[C: Core](rt: H<C>) for lean_rt::overrides::ExprSortOverride => (u) -> Obj<lean::Expr> { mk_sort(rt, u) }
}
lean_rt::prim! {
    fn fvar[C: Core](_rt: H<C>) for lean_rt::overrides::MkFVar => (id) -> Obj<lean::Expr> { Ok(mk_fvar(id)) }
}

lean_rt::prim! {
    fn fvar_1[C: Core](_rt: H<C>) for lean_rt::overrides::ExprFVarOverride => (id) -> Obj<lean::Expr> { Ok(mk_fvar(id)) }
}
lean_rt::prim! {
    fn mvar[C: Core](_rt: H<C>) for lean_rt::overrides::MkMVar => (id) -> Obj<lean::Expr> { Ok(mk_mvar(id)) }
}

lean_rt::prim! {
    fn mvar_1[C: Core](_rt: H<C>) for lean_rt::overrides::ExprMVarOverride => (id) -> Obj<lean::Expr> { Ok(mk_mvar(id)) }
}
lean_rt::prim! {
    fn constant[C: Core](rt: H<C>) for lean_rt::overrides::MkConst => (n, us) -> Obj<lean::Expr> { mk_const(rt, n, us) }
}

lean_rt::prim! {
    fn constant_1[C: Core](rt: H<C>) for lean_rt::overrides::ExprConstOverride => (n, us) -> Obj<lean::Expr> { mk_const(rt, n, us) }
}
lean_rt::prim! {
    fn level_succ[C: Core](rt: H<C>) for lean_rt::overrides::LevelSuccOverride => (u) -> Obj<lean::Level> { mk_level_succ(rt, u) }
}
lean_rt::prim! {
    fn level_max[C: Core](rt: H<C>) for lean_rt::overrides::LevelMaxOverride => (u, v) -> Obj<lean::Level> { mk_level_max(rt, false, u, v) }
}
lean_rt::prim! {
    fn level_imax[C: Core](rt: H<C>) for lean_rt::overrides::LevelIMaxOverride => (u, v) -> Obj<lean::Level> { mk_level_max(rt, true, u, v) }
}
lean_rt::prim! {
    fn level_param[C: Core](_rt: H<C>) for lean_rt::overrides::LevelParamOverride => (n) -> Obj<lean::Level> { Ok(mk_level_param(n)) }
}
lean_rt::prim! {
    fn level_mvar[C: Core](_rt: H<C>) for lean_rt::overrides::LevelMVarOverride => (n) -> Obj<lean::Level> { Ok(mk_level_mvar(n)) }
}
lean_rt::prim! {
    fn app[C: Core](rt: H<C>) for lean_rt::overrides::ExprAppOverride => (f, a) -> Obj<lean::Expr> { mk_app(rt, f, a) }
}
lean_rt::prim! {
    fn lam[C: Core](rt: H<C>) for lean_rt::overrides::ExprLamOverride => (n, ty, body, bi) -> Obj<lean::Expr> {
        mk_binding(rt, LAM, n, ty, body, bi)
    }
}
lean_rt::prim! {
    fn forall[C: Core](rt: H<C>) for lean_rt::overrides::ExprForallEOverride => (n, ty, body, bi) -> Obj<lean::Expr> {
        mk_binding(rt, FORALL, n, ty, body, bi)
    }
}
lean_rt::prim! {
    fn let_expr[C: Core](rt: H<C>) for lean_rt::overrides::ExprLetEOverride => (n, ty, value, body, nondep) -> Obj<lean::Expr> {
        mk_let(rt, n, ty, value, body, nondep)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(name_str::<C>());
    rt.over_sig(name_num::<C>());
    rt.over_sig(name_append::<C>());
    rt.over_sig(name_append_hygienic::<C>());
    rt.over_sig(name_str1::<C>());
    rt.over_sig(name_str2::<C>());
    rt.over_sig(name_str3::<C>());
    rt.over_sig(name_str4::<C>());
    rt.over_sig(name_str5::<C>());
    rt.over_sig(name_str6::<C>());
    rt.over_sig(name_str7::<C>());
    rt.over_sig(name_str8::<C>());
    rt.over_sig(sort::<C>());
    rt.over_sig(fvar::<C>());
    rt.over_sig(mvar::<C>());
    rt.over_sig(constant::<C>());
    rt.over_sig(sort_1::<C>());
    rt.over_sig(fvar_1::<C>());
    rt.over_sig(mvar_1::<C>());
    rt.over_sig(constant_1::<C>());
    rt.over_sig(level_succ::<C>());
    rt.over_sig(level_max::<C>());
    rt.over_sig(level_imax::<C>());
    rt.over_sig(level_param::<C>());
    rt.over_sig(level_mvar::<C>());
    rt.over_sig(app::<C>());
    rt.over_sig(lam::<C>());
    rt.over_sig(forall::<C>());
    rt.over_sig(let_expr::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::super::handles::term as expr;
    use lean_rt::typed::Fun;

    type Native = crate::meta::Meta;

    fn typed<A: lean_rt::typed::Args, T: lean_rt::typed::Param>(rt: &Rt<H<Native>>, f: u32) -> Fun<A, T> {
        rt.typed_fn(f)
    }

    fn same_level_node(expected: Ref<lean::Level>, actual: Ref<lean::Level>, rt: &mut Rt<H<Native>>) {
        assert_eq!(level_data_of(rt, expected).unwrap(), level_data_of(rt, actual).unwrap());
        let same = match (expected.view(rt).unwrap(), actual.view(rt).unwrap()) {
            (LevelView::Zero, LevelView::Zero) => true,
            (LevelView::Succ(a), LevelView::Succ(b)) => a.field0(rt).unwrap().same(b.field0(rt).unwrap()),
            (LevelView::Max(a), LevelView::Max(b)) => a.field0(rt).unwrap().same(b.field0(rt).unwrap()) && a.field1(rt).unwrap().same(b.field1(rt).unwrap()),
            (LevelView::Imax(a), LevelView::Imax(b)) => a.field0(rt).unwrap().same(b.field0(rt).unwrap()) && a.field1(rt).unwrap().same(b.field1(rt).unwrap()),
            (LevelView::Param(a), LevelView::Param(b)) => a.field0(rt).unwrap().same(b.field0(rt).unwrap()),
            (LevelView::Mvar(a), LevelView::Mvar(b)) => a.field0(rt).unwrap().same(b.field0(rt).unwrap()),
            _ => false,
        };
        assert!(same);
    }

    fn same_expr_node(expected: E, actual: E, rt: &mut Rt<H<Native>>) {
        assert_eq!(expr_data(rt, expected).unwrap(), expr_data(rt, actual).unwrap());
        let same = match (expected.view(rt).unwrap(), actual.view(rt).unwrap()) {
            (ExprView::Sort(a), ExprView::Sort(b)) => a.u(rt).unwrap().same(b.u(rt).unwrap()),
            (ExprView::Const(a), ExprView::Const(b)) => a.decl_name(rt).unwrap().same(b.decl_name(rt).unwrap()) && a.us(rt).unwrap().same(b.us(rt).unwrap()),
            (ExprView::Fvar(a), ExprView::Fvar(b)) => a.fvar_id(rt).unwrap().same(b.fvar_id(rt).unwrap()),
            (ExprView::Mvar(a), ExprView::Mvar(b)) => a.mvar_id(rt).unwrap().same(b.mvar_id(rt).unwrap()),
            (ExprView::Lam(a), ExprView::Lam(b)) => {
                a.binder_name(rt).unwrap().same(b.binder_name(rt).unwrap())
                    && a.binder_type(rt).unwrap().same(b.binder_type(rt).unwrap())
                    && a.body(rt).unwrap().same(b.body(rt).unwrap())
                    && a.binder_info(rt).unwrap() == b.binder_info(rt).unwrap()
            }
            (ExprView::ForallE(a), ExprView::ForallE(b)) => {
                a.binder_name(rt).unwrap().same(b.binder_name(rt).unwrap())
                    && a.binder_type(rt).unwrap().same(b.binder_type(rt).unwrap())
                    && a.body(rt).unwrap().same(b.body(rt).unwrap())
                    && a.binder_info(rt).unwrap() == b.binder_info(rt).unwrap()
            }
            (ExprView::LetE(a), ExprView::LetE(b)) => {
                a.decl_name(rt).unwrap().same(b.decl_name(rt).unwrap())
                    && a.type_(rt).unwrap().same(b.type_(rt).unwrap())
                    && a.value(rt).unwrap().same(b.value(rt).unwrap())
                    && a.body(rt).unwrap().same(b.body(rt).unwrap())
                    && a.nondep(rt).unwrap() == b.nondep(rt).unwrap()
            }
            _ => false,
        };
        assert!(same);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_application_construction_matches_lean_on_views_and_objects() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st().prop();
            layer.rt.with_test_elab(&mut elab, |rt| {
                let app_ir: Fun<(Obj<lean::Expr>, Obj<lean::Expr>), Obj<lean::Expr>> = typed(rt, rt.host.hs.expr_ctor[APP]);
                let sort_ir: Fun<(Obj<lean::Level>,), Obj<lean::Expr>> = typed(rt, rt.host.hs.expr_ctor[SORT]);
                let handle = expr(&mut rt.host, prop);
                let object = rt.call_fn_ir(sort_ir, (Obj::<lean::Level>::zero_impl(),)).unwrap();
                for function in [&handle, &object] {
                    for arg in [&handle, &object] {
                        let expected = rt.call_fn_ir(app_ir, (function.clone(), arg.clone())).unwrap();
                        let actual = rt.mk_app(function.clone(), arg.clone()).unwrap();
                        assert!(eq(rt, actual.borrow(), expected.borrow(), false).unwrap());
                        assert_eq!(expr_data(rt, actual.borrow()).unwrap(), expr_data(rt, expected.borrow()).unwrap());
                        let native = super::super::super::handles::to_expr(&mut rt.host, actual.borrow().erase()).unwrap();
                        assert_eq!(native, rt.elab().m.st().app(prop, prop));
                        if actual.borrow().is_external() {
                            let object = super::super::super::handles::native_expr(rt, actual.borrow()).unwrap();
                            assert!(!object.borrow().is_external() && matches!(object.borrow().view(rt).unwrap(), ExprView::App(_)));
                            assert!(eq(rt, object.borrow(), expected.borrow(), false).unwrap());
                        }
                    }
                }
                drop((handle, object));
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn expression_constructor_wrappers_equal_lean_and_transfer_owned_arguments() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let name = Obj::<lean::Name>::of_str("Constructor.x");
                let mut pairs = Vec::new();
                for wrapper in ["Lean.mkFVar", "Lean.mkMVar"] {
                    let f = super::super::super::fun(rt, wrapper);
                    let f: Fun<(Obj<lean::Name>,), Obj<lean::Expr>> = typed(rt, f);
                    pairs.push((rt.call_fn(f, (name.clone(),)).unwrap(), rt.call_fn_ir(f, (name.clone(),)).unwrap()));
                }
                let f = super::super::super::fun(rt, "Lean.mkSort");
                    let f: Fun<(Obj<lean::Level>,), Obj<lean::Expr>> = typed(rt, f);
                pairs.push((rt.call_fn(f, (Obj::<lean::Level>::zero_impl(),)).unwrap(), rt.call_fn_ir(f, (Obj::<lean::Level>::zero_impl(),)).unwrap()));
                let f = super::super::super::fun(rt, "Lean.mkConst");
                    let f: Fun<(Obj<lean::Name>, Obj<List<lean::Level>>), Obj<lean::Expr>> = typed(rt, f);
                pairs.push((rt.call_fn(f, (name.clone(), Obj::list_of(std::iter::empty()))).unwrap(), rt.call_fn_ir(f, (name.clone(), Obj::list_of(std::iter::empty()))).unwrap()));
                for (actual, expected) in pairs {
                    assert!(eq(rt, actual.borrow(), expected.borrow(), false).unwrap());
                    assert_eq!(expr_data(rt, actual.borrow()).unwrap(), expr_data(rt, expected.borrow()).unwrap());
                }
                assert!(name.is_exclusive());
            });
        }).unwrap().join().unwrap();
    }

    /// The interpreter's inline forms of term queries (`Bi`) against the IR they replace, on terms built by Lean's
    /// constructors and on handles.
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn expression_query_operations_equal_lean_on_objects_and_views() {
        use lean_rt::prog::{Bi, Op, Prog};
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let prop = rt.elab().m.st.prop();
                let handle = expr(&mut rt.host, prop);
                let name = Obj::<lean::Name>::of_str("Query.x");
                let mut pool = vec![handle.clone(), mk_bvar(rt, 3).unwrap(), mk_fvar(name.clone()), mk_mvar(name.clone())];
                for u in [mk_level_param(name.clone()), mk_level_mvar(name.clone())] { pool.push(mk_sort(rt, u).unwrap()); }
                for e in pool.clone() {
                    pool.push(mk_app(rt, e.clone(), handle.clone()).unwrap());
                    for kind in [LAM, FORALL] { pool.push(mk_binding(rt, kind, name.clone(), handle.clone(), e.clone(), 0).unwrap()); }
                    pool.push(mk_let(rt, name.clone(), handle.clone(), handle.clone(), e.clone(), false).unwrap());
                    pool.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), e.clone()).unwrap());
                    pool.push(mk_proj(rt, name.clone(), Obj::small(0), e.clone()).unwrap());
                }
                let mut queries = vec![
                    ("hasFVar", Bi::ExprHas { shift: 40, width: 1 }),
                    ("hasExprMVar", Bi::ExprHas { shift: 41, width: 1 }),
                    ("hasLevelMVar", Bi::ExprHas { shift: 42, width: 1 }),
                    ("hasMVar", Bi::ExprHas { shift: 41, width: 2 }),
                    ("hasLevelParam", Bi::ExprHas { shift: 43, width: 1 }),
                    ("hasLooseBVars", Bi::ExprHas { shift: 44, width: 20 }),
                    ("getAppFn", Bi::ExprAppFn { mdata: false }),
                    ("getAppFn'", Bi::ExprAppFn { mdata: true }),
                    ("getAppNumArgs", Bi::ExprAppNumArgs { mdata: false }),
                    ("getAppNumArgs'", Bi::ExprAppNumArgs { mdata: true }),
                ];
                queries.extend(["isBVar", "isFVar", "isMVar", "isSort", "isConst", "isApp", "isLambda", "isForall", "isLet", "isLit", "isMData", "isProj"].into_iter().enumerate().map(|(tag, name)| (name, Bi::ExprIs(tag as u8))));
                for (name, bi) in queries {
                    let f = super::super::super::fun(rt, &format!("Lean.Expr.{name}"));
                    let probe = Box::leak(Box::new(Prog { ops: vec![Op::Bi2 { x: 1, bi, y: 0, z: 0, n: 1, f }, Op::Ret { y: 1 }], args: vec![], tables: vec![], nvars: 2, np: 1, erased: false }));
                    fn compare<T: lean_rt::typed::Param>(
                        rt: &mut Rt<H<Native>>, id: u32, probe: &'static Prog, pool: &[Obj<lean::Expr>],
                        mut equal: impl FnMut(&mut Rt<H<Native>>, T, T) -> bool, name: &str,
                    ) {
                        let f: Fun<(E<'static>,), T> = typed(rt, id);
                        let expected: Vec<_> = pool.iter().map(|e| rt.call_fn_ir(f, (e.borrow(),)).unwrap()).collect();
                        let original = rt.fns[id as usize].code.replace(probe);
                        let actual: Vec<_> = pool.iter().map(|e| rt.call_fn_ir(f, (e.borrow(),)).unwrap()).collect();
                        rt.fns[id as usize].code = original;
                        for (x, y) in expected.into_iter().zip(actual) { assert!(equal(rt, x, y), "{name}"); }
                    }
                    match bi {
                        Bi::ExprAppFn { .. } => compare(rt, f, probe, &pool, |rt, x: Obj<lean::Expr>, y: Obj<lean::Expr>| eq(rt, x.borrow(), y.borrow(), false).unwrap(), name),
                        Bi::ExprAppNumArgs { .. } => compare(rt, f, probe, &pool, |_, x: Obj<Nat>, y: Obj<Nat>| x.borrow().eq(y.borrow()), name),
                        _ => compare(rt, f, probe, &pool, |_, x: u8, y: u8| x == y, name),
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_constructors_equal_lean_including_large_numerals() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let mut names = vec!["Lean.Name.str._override".to_string(), "Lean.Name.num._override".to_string()];
            names.extend((1..=8).map(|n| format!("Lean.Name.mkStr{n}")));
            names.push("Lean.Name.appendCore".to_string());
            names.push("Lean.Name.append".to_string());
            let fs: Vec<_> = names.iter().map(|n| super::super::super::fun(rt, n)).collect();
            let strings: Vec<_> = ["", "Lean", "λ", "a.b", "_hyg", "x", "123", "last"].into_iter().map(Obj::<Str>::string_of).collect();
            let max = Obj::<Nat>::of_big(u64::MAX.into());
            let large = Obj::<Nat>::of_big(max.borrow().big() + 1);
            let numbers = [Obj::small(0), Obj::small(usize::MAX >> 1), max, large];
            let parent = Obj::<lean::Name>::of_str("Names.test");
            let anonymous = Obj::<lean::Name>::anonymous_impl;
            // Lean's IR of constructor `i` and the native one, on the same arguments.
            let compare = |rt: &mut Rt<H<Native>>, i: usize, run: &dyn Fn(&mut Rt<H<Native>>, u32, bool) -> Obj<lean::Name>| {
                let expected = run(rt, fs[i], true);
                let actual = run(rt, fs[i], false);
                assert_eq!(expected.borrow().hash(), actual.borrow().hash());
                assert!(expected.borrow().eq(actual.borrow()));
            };
            let call2 = |rt: &mut Rt<H<Native>>, f: u32, ir: bool, a: Obj, b: Obj| -> Obj<lean::Name> {
                let f: Fun<(Obj, Obj), Obj<lean::Name>> = rt.typed_fn(f);
                if ir { rt.call_fn_ir(f, (a, b)).unwrap() } else { rt.call_fn(f, (a, b)).unwrap() }
            };
            for p in [anonymous(), parent.clone()] {
                for s in &strings {
                    compare(rt, 0, &|rt, f, ir| call2(rt, f, ir, p.clone().erase(), s.clone().erase()));
                    assert!(Obj::str(p.clone(), s.clone()).borrow().eq(call2(rt, fs[0], true, p.clone().erase(), s.clone().erase()).borrow()));
                }
                for n in &numbers {
                    compare(rt, 1, &|rt, f, ir| call2(rt, f, ir, p.clone().erase(), n.clone().erase()));
                }
            }
            for n in 1..=8 {
                compare(rt, n + 1, &|rt, f, ir| {
                    macro_rules! call {
                        ($($i:literal),+) => {{
                            let args = ($(strings[$i].clone(),)+);
                            let f = typed(rt, f);
                            if ir { rt.call_fn_ir(f, args) } else { rt.call_fn(f, args) }.unwrap()
                        }};
                    }
                    match n {
                        1 => call!(0),
                        2 => call!(0, 1),
                        3 => call!(0, 1, 2),
                        4 => call!(0, 1, 2, 3),
                        5 => call!(0, 1, 2, 3, 4),
                        6 => call!(0, 1, 2, 3, 4, 5),
                        7 => call!(0, 1, 2, 3, 4, 5, 6),
                        8 => call!(0, 1, 2, 3, 4, 5, 6, 7),
                        _ => unreachable!("a name constructor arity"),
                    }
                });
            }
            let mut suffixes = vec![anonymous(), parent.clone()];
            for (s, n) in strings.iter().zip(numbers.iter()) {
                let tail = suffixes.last().unwrap().clone();
                suffixes.push(Obj::num(Obj::str(tail, s.clone()), n.clone()));
            }
            let lt = super::super::super::fun(rt, "Lean.Name.quickLt");
            let lt: Fun<(Ref<lean::Name>, Ref<lean::Name>), u8> = typed(rt, lt);
            let cmp = super::super::super::fun(rt, "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl");
            let cmp: Fun<(Ref<lean::Name>, Ref<lean::Name>), u8> = typed(rt, cmp);
            for prefix in &suffixes {
                for suffix in &suffixes {
                    compare(rt, 10, &|rt, f, ir| {
                        let f: Fun<(Ref<lean::Name>, Obj<lean::Name>), Obj<lean::Name>> = rt.typed_fn(f);
                        if ir { rt.call_fn_ir(f, (prefix.borrow(), suffix.clone())) } else { rt.call_fn(f, (prefix.borrow(), suffix.clone())) }.unwrap()
                    });
                    compare(rt, 11, &|rt, f, ir| call2(rt, f, ir, prefix.clone().erase(), suffix.clone().erase()));
                    let order = prefix.borrow().quick_cmp(suffix.borrow());
                    let expected = rt.call_fn_ir(lt, (prefix.borrow(), suffix.borrow())).unwrap();
                    assert_eq!(expected, u8::from(order.is_lt()));
                    let expected = rt.call_fn_ir(cmp, (prefix.borrow(), suffix.borrow())).unwrap();
                    assert_eq!(expected, (order as i8 + 1) as u8);
                }
            }
            let scoped = Obj::num(Obj::<lean::Name>::of_str("Names.scoped._@.Module._hyg"), Obj::small(17));
            for name in &suffixes {
                compare(rt, 11, &|rt, f, ir| call2(rt, f, ir, name.clone().erase(), scoped.clone().erase()));
                compare(rt, 11, &|rt, f, ir| call2(rt, f, ir, scoped.clone().erase(), name.clone().erase()));
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn atomic_and_level_constructors_equal_lean() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let level1: [Fun<(Obj<lean::Level>,), Obj<lean::Level>>; 1] = [typed(rt, rt.host.hs.level_ctor[1])];
                let level2: [Fun<(Obj<lean::Level>, Obj<lean::Level>), Obj<lean::Level>>; 2] = [typed(rt, rt.host.hs.level_ctor[2]), typed(rt, rt.host.hs.level_ctor[3])];
                let level_name: [Fun<(Obj<lean::Name>,), Obj<lean::Level>>; 2] = [typed(rt, rt.host.hs.level_ctor[4]), typed(rt, rt.host.hs.level_ctor[5])];
                let name = Obj::<lean::Name>::of_str("Level.name");
                let mut levels = vec![Obj::<lean::Level>::zero_impl()];
                for f in level_name { levels.push(rt.call_fn_ir(f, (name.clone(),)).unwrap()); }
                for _ in 0..3 {
                    let u = levels.last().unwrap().clone();
                    levels.push(rt.call_fn_ir(level1[0], (u,)).unwrap());
                }
                for f in level2 { levels.push(rt.call_fn_ir(f, (levels[1].clone(), levels[3].clone())).unwrap()); }
                same_level_node(rt.call_fn_ir(level_name[0], (name.clone(),)).unwrap().borrow(), mk_level_param(name.clone()).borrow(), rt);
                same_level_node(rt.call_fn_ir(level_name[1], (name.clone(),)).unwrap().borrow(), mk_level_mvar(name.clone()).borrow(), rt);
                for u in &levels {
                    same_level_node(rt.call_fn_ir(level1[0], (u.clone(),)).unwrap().borrow(), mk_level_succ(rt, u.clone()).unwrap().borrow(), rt);
                    for v in &levels {
                        for (imax, f) in [(false, level2[0]), (true, level2[1])] {
                            same_level_node(rt.call_fn_ir(f, (u.clone(), v.clone())).unwrap().borrow(), mk_level_max(rt, imax, u.clone(), v.clone()).unwrap().borrow(), rt);
                        }
                    }
                }
                let sort_ir: Fun<(Obj<lean::Level>,), Obj<lean::Expr>> = typed(rt, rt.host.hs.expr_ctor[SORT]);
                let const_ir: Fun<(Obj<lean::Name>, Obj<List<lean::Level>>), Obj<lean::Expr>> = typed(rt, rt.host.hs.expr_ctor[CONST]);
                let var_ir: [Fun<(Obj<lean::Name>,), Obj<lean::Expr>>; 2] = [typed(rt, rt.host.hs.expr_ctor[FVAR]), typed(rt, rt.host.hs.expr_ctor[MVAR])];
                let mut lists = vec![Obj::<List<lean::Level>>::list_of(std::iter::empty())];
                for u in &levels {
                    lists.push(Obj::<List<lean::Level>>::cons(u.clone(), lists.last().unwrap().clone()));
                    same_expr_node(rt.call_fn_ir(sort_ir, (u.clone(),)).unwrap().borrow(), mk_sort(rt, u.clone()).unwrap().borrow(), rt);
                }
                for us in &lists {
                    same_expr_node(rt.call_fn_ir(const_ir, (name.clone(), us.clone())).unwrap().borrow(), mk_const(rt, name.clone(), us.clone()).unwrap().borrow(), rt);
                }
                same_expr_node(rt.call_fn_ir(var_ir[0], (name.clone(),)).unwrap().borrow(), mk_fvar(name.clone()).borrow(), rt);
                same_expr_node(rt.call_fn_ir(var_ir[1], (name.clone(),)).unwrap().borrow(), mk_mvar(name.clone()).borrow(), rt);
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn binding_constructors_equal_lean_on_objects_and_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let native = elab.m.st().prop();
            layer.rt.with_test_elab(&mut elab, |rt| {
                let binders: [Fun<(Obj<lean::Name>, Obj<lean::Expr>, Obj<lean::Expr>, u8), Obj<lean::Expr>>; 2] = [typed(rt, rt.host.hs.expr_ctor[LAM]), typed(rt, rt.host.hs.expr_ctor[FORALL])];
                let let_ir: Fun<(Obj<lean::Name>, Obj<lean::Expr>, Obj<lean::Expr>, Obj<lean::Expr>, u8), Obj<lean::Expr>> = typed(rt, rt.host.hs.expr_ctor[LET]);
                let name = Obj::<lean::Name>::of_str("x");
                // Terms of every depth, loose bound variable range and flags the computed data combines.
                let mut terms = Vec::new();
                for depth in [0, 1, 254, 255] {
                    for range in [0, 1, 2, 1048575] {
                        for flags in [0, 1, 2, 4, 8, 15] {
                            terms.push(Obj::<lean::Expr>::bvar_impl(0xabcdef01 | (depth << 32) | (flags << 40) | (range << 44), Obj::small(0)));
                        }
                    }
                }
                terms.push(expr(&mut rt.host, native));
                for (i, ty) in terms.iter().enumerate() {
                    for body in &terms {
                        let value = &terms[(i + 1) % terms.len()];
                        for (kind, f) in [(LAM, binders[0]), (FORALL, binders[1])] {
                            let bi = (i % 4) as u8;
                            let expected = rt.call_fn_ir(f, (name.clone(), ty.clone(), body.clone(), bi)).unwrap();
                            let actual = mk_binding(rt, kind, name.clone(), ty.clone(), body.clone(), bi).unwrap();
                            assert_eq!(expr_data(rt, actual.borrow()).unwrap(), expr_data(rt, expected.borrow()).unwrap(), "kind {kind}, type {i}");
                            same_expr_node(expected.borrow(), actual.borrow(), rt);
                            let info = |rt: &mut Rt<H<Native>>, e: &Obj<lean::Expr>| match e.borrow().view(rt).unwrap() {
                                ExprView::Lam(v) => v.binder_info(rt).unwrap(),
                                ExprView::ForallE(v) => v.binder_info(rt).unwrap(),
                                _ => unreachable!("a binder"),
                            };
                            assert_eq!(info(rt, &expected), info(rt, &actual));
                        }
                        let nondep = i % 2 == 1;
                        let expected = rt.call_fn_ir(let_ir, (name.clone(), ty.clone(), value.clone(), body.clone(), nondep as u8)).unwrap();
                        let actual = mk_let(rt, name.clone(), ty.clone(), value.clone(), body.clone(), nondep).unwrap();
                        assert_eq!(expr_data(rt, actual.borrow()).unwrap(), expr_data(rt, expected.borrow()).unwrap(), "let, type {i}");
                        same_expr_node(expected.borrow(), actual.borrow(), rt);
                        let ExprView::LetE(v) = expected.borrow().view(rt).unwrap() else { unreachable!("a let") };
                        assert_eq!(v.nondep(rt).unwrap(), nondep);
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instantiate_native_expr_matches_terms_instantiate_without_local_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let closed = {
                let n = elab.m.st().names.of("Inst.closed");
                let c = elab.m.st().cnst(n, &[]);
                elab.m.st().persist(c).unwrap()
            };
            let b0 = elab.m.st().bvar(0);
            let b1 = elab.m.st().bvar(1);
            let b2 = elab.m.st().bvar(2);
            let app0 = elab.m.st().app(closed, b0);
            let app1 = elab.m.st().app(app0, b1);
            let binder = elab.m.st().names.of("x");
            // Under one binder: b0 stays bound, b1 -> subst[0], b2 -> subst[1], b3 -> bvar(1) lowered.
            let b3 = elab.m.st().bvar(3);
            let lhs = elab.m.st().app(b0, b1);
            let rhs = elab.m.st().app(b2, b3);
            let inner = elab.m.st().app(lhs, rhs);
            let lam = elab.m.st().lam(binder, crate::expr::BI::Default, app1, inner);
            let root = elab.m.st().persist(lam).unwrap();
            layer.rt.with_test_elab(&mut elab, |rt| {
                let f0 = mk_fvar(Obj::<lean::Name>::str(Obj::anonymous_impl(), Obj::<Str>::string_of("_f0")));
                let f1 = mk_fvar(Obj::<lean::Name>::str(Obj::anonymous_impl(), Obj::<Str>::string_of("_f1")));
                let handle = super::super::super::handles::term(&mut rt.host, root);
                let subst = [f0.borrow(), f1.borrow()];
                for rev in [false, true] {
                    let local_before = rt.host.hs.local_count();
                    let actual = instantiate_native_expr(rt, root, 0, &subst, rev).unwrap();
                    assert_eq!(rt.host.hs.local_count(), local_before, "native instantiation must not allocate local handles");
                    let expected = super::instantiate(rt, handle.borrow(), 0, &subst, rev).unwrap();
                    assert!(super::eq(rt, actual.borrow(), expected.borrow(), false).unwrap());
                    assert_eq!(expr_data(rt, actual.borrow()).unwrap(), expr_data(rt, expected.borrow()).unwrap());
                }
                drop((handle, f0, f1));
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }
}
