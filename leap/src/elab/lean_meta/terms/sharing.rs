//! Lean's alpha-sharing traversal, retaining its persistent set, pointer cache and admission checks.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::Opt;
use lean_rt::views::{AssocList, AssocListMut, AssocListView, StateResult, StateResultView};

pub(super) type PointerMap<V> = lean::HashMapRaw<lean::Expr, V>;
type AlphaSet = lean::PhmNode<lean::Expr, Any>;
type ShareResult<S> = StateResult<<S as ShareState>::Error, S, lean::Expr>;
type ShareArgs<'a, S> = (Obj<lean::Expr>, Ref<'a, lean::AlphaShareContext>, Obj<S>);

const HASH: &str = "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaHash";
const SHARE: &str = "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go";
const INC: &str = "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.shareCommonAlphaInc.go";
const INSERT: &str = "Std.DHashMap.Internal.Raw₀.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_1._redArg";
const FIND: &str = "Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_1._redArg";
const SET_INSERT: &str = "Lean.PersistentHashMap.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_2._redArg";

pub(super) struct Functions {
    hash: Fun<(E<'static>,), u64>,
    dummy: Fun<(), Obj<lean::Expr>>,
    share: Fun<ShareArgs<'static, lean::AlphaShareState>, Obj<ShareResult<lean::AlphaShareState>>>,
    incremental: Fun<ShareArgs<'static, AlphaSet>, Obj<ShareResult<AlphaSet>>>,
}

impl Functions {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let [hash, dummy, share, incremental] = [HASH, "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.dummy", SHARE, INC]
            .map(|name| super::super::fun(rt, name));
        Self { hash: rt.typed_fn(hash), dummy: rt.typed_fn(dummy), share: rt.typed_fn(share), incremental: rt.typed_fn(incremental) }
    }
}

struct AlphaKeys<'a, C: Core>(&'a mut Rt<H<C>>);

impl<C: Core> super::super::phm::Keys<lean::Expr> for AlphaKeys<'_, C> {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: E) -> R<u64> { alpha_hash_of(self.0, key) }
    fn equal(&mut self, key: E, other: E) -> R<bool> { super::queries::alpha_eq_of(self.0, key, other) }
}

fn alpha_insert_hashed<C: Core>(rt: &mut Rt<H<C>>, set: Obj<AlphaSet>, hash: u64, key: Obj<lean::Expr>, value: Obj) -> R<Obj<AlphaSet>> {
    super::super::phm::phm_insert(&mut AlphaKeys(rt), set, hash, 1, key, value)
}

fn alpha_insert<C: Core>(rt: &mut Rt<H<C>>, set: Obj<AlphaSet>, key: Obj<lean::Expr>, value: Obj) -> R<Obj<AlphaSet>> {
    let hash = alpha_hash_of(rt, key.borrow())?;
    alpha_insert_hashed(rt, set, hash, key, value)
}

// ExprPtr's hash and Raw₀'s bucket scrambling. The map owns the expression itself.
fn pointer_bucket(key: E, len: usize) -> usize {
    let hash = (key.addr() >> 3) as u64;
    let fold = hash ^ (hash >> 32);
    ((fold ^ (fold >> 16)) as usize) & (len - 1)
}

/// The value for `key`, borrowed from the ExprPtr map.
pub(super) fn pointer_find<'a, V>(map: Ref<'a, PointerMap<V>>, key: E) -> Option<Ref<'a, V>> {
    let buckets = map.buckets();
    let mut bucket = buckets.get(pointer_bucket(key, buckets.len())).expect("the pointer bucket");
    while let AssocListView::Cons(entry) = bucket.view() {
        if entry.key().same(key) { return Some(entry.value()); }
        bucket = entry.tail();
    }
    None
}

pub(super) fn pointer_empty<V>() -> Obj<PointerMap<V>> {
    Obj::<PointerMap<V>>::new(Obj::small(0), Obj::array_of((0..8).map(|_| Obj::<AssocList<lean::Expr, V>>::nil())))
}

/// Raw₀.insert for ExprPtr keys, consuming its map, key and value.
pub(super) fn pointer_insert<V>(map: Obj<PointerMap<V>>, key: Obj<lean::Expr>, value: Obj<V>) -> Obj<PointerMap<V>> {
    type Bucket<V> = AssocList<lean::Expr, V>;
    let size = map.borrow().size().to_machine::<usize>().expect("a hash map size fits usize");
    let mut map = map.into_mut();
    let mut buckets = map.replace_buckets(Obj::empty());
    let n = buckets.borrow().len();
    let i = pointer_bucket(key.borrow(), n);
    let bucket = buckets.replace(i, Obj::<Bucket<V>>::nil());
    let mut found = false;
    {
        let mut cur = bucket.borrow();
        while let AssocListView::Cons(entry) = cur.view() {
            if entry.key().same(key.borrow()) {
                found = true;
                break;
            }
            cur = entry.tail();
        }
    }
    if found {
        // Keep the prefix and its order, reusing each exclusive list cell.
        let mut prefix: smallvec::SmallVec<[_; 4]> = smallvec::SmallVec::new();
        let mut rest = bucket;
        loop {
            let AssocListView::Cons(entry) = rest.borrow().view() else { unreachable!("the bucket contains the key") };
            let matching = entry.key().same(key.borrow());
            let AssocListMut::Cons(mut entry) = rest.into_mut() else { unreachable!("a bucket entry") };
            if matching {
                entry.set_key(key);
                entry.set_value(value);
                rest = entry.into_obj();
                break;
            }
            rest = entry.replace_tail(Obj::<Bucket<V>>::nil());
            prefix.push(entry);
        }
        for mut entry in prefix.into_iter().rev() {
            entry.set_tail(rest);
            rest = entry.into_obj();
        }
        buckets.put(i, rest);
    } else {
        buckets.put(i, Obj::<Bucket<V>>::cons(key, value, bucket));
        map.set_size(Obj::small(size + 1));
        if (size + 1) * 4 / 3 > n {
            let mut expanded = Obj::array_of((0..n * 2).map(|_| Obj::<Bucket<V>>::nil()));
            // Raw₀.expand folds buckets in array order and lists head to tail.
            for j in 0..n {
                let mut bucket = buckets.replace(j, Obj::<Bucket<V>>::nil());
                while let AssocListView::Cons(entry) = bucket.borrow().view() {
                    let k = pointer_bucket(entry.key(), n * 2);
                    let AssocListMut::Cons(mut entry) = bucket.into_mut() else { unreachable!("a bucket entry") };
                    bucket = entry.replace_tail(expanded.replace(k, Obj::<Bucket<V>>::nil()));
                    expanded.put(k, entry.into_obj());
                }
            }
            buckets = expanded;
        }
    }
    map.set_buckets(buckets);
    map.into_obj()
}

/// The key of `set` alpha-equivalent to `e`, optionally treating Lean's dummy key as absent.
fn shared_key<'a, C: Core>(rt: &mut Rt<H<C>>, set: Ref<'a, AlphaSet>, hash: u64, e: E, skip_dummy: bool) -> R<Option<E<'a>>> {
    let Some((key, _)) = super::queries::alpha_find(rt, set, hash, e)? else { return Ok(None); };
    if !skip_dummy {
        return Ok(Some(key));
    }
    let is_const = if !key.is_external() {
        key.erase().obj_tag() == CONST
    } else if let Some((k, _)) = key.erase().external_word() && k & 0xff == super::super::handles::K_EXPR {
        super::super::handles::handle_tag(k) == CONST
    } else {
        matches!(key.view(rt)?, ExprView::Const(_))
    };
    if !is_const {
        return Ok(Some(key));
    }
    let dummy = match rt.host.alpha_share_dummy.as_ref() {
        Some(d) => d.borrow(),
        None => {
            let f = fns(rt).sharing.dummy;
            let d = rt.call_fn(f, ())?;
            rt.host.alpha_share_dummy.insert(d).borrow()
        }
    };
    Ok((!key.same(dummy)).then_some(key))
}

#[inline]
fn child_hash<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    let r = e.erase();
    if !r.is_external() {
        let t = r.obj_tag();
        return Ok(if t <= 4 || t == 9 {
            r.scalar_field::<u64>(r.num_objs(), 0) as u32 as u64
        } else {
            (r.addr() >> 3) as u64
        });
    }
    if let Some((k, _)) = r.external_word() && k & 0xff == super::super::handles::K_EXPR {
        let t = super::super::handles::handle_tag(k);
        return Ok(if t <= 4 || t == 9 {
            expr_data(rt, e)? as u32 as u64
        } else {
            (r.addr() >> 3) as u64
        });
    }
    Ok(if matches!(e.view(rt)?, ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Sort(_) | ExprView::Const(_) | ExprView::Lit(_)) {
        expr_data(rt, e)? as u32 as u64
    } else { (r.addr() >> 3) as u64 })
}

/// Components of a composite `Expr` needed to hash and alpha-compare against `state.set`
/// before allocating a rebuilt node.
#[derive(Clone, Copy)]
enum CompositeKey<'a> {
    App(E<'a>, E<'a>),
    Lam(E<'a>, E<'a>),
    ForallE(E<'a>, E<'a>),
    LetE(E<'a>, E<'a>, E<'a>, bool),
    Proj(Ref<'a, lean::Name>, Ref<'a, lean_rt::view::Nat>, E<'a>),
}

#[inline]
fn composite_hash<C: Core>(rt: &mut Rt<H<C>>, key: &CompositeKey<'_>) -> R<Option<u64>> {
    use lean_rt::name::mix_hash;
    Ok(Some(match *key {
        CompositeKey::App(f, a) => mix_hash(child_hash(rt, f)?, child_hash(rt, a)?),
        CompositeKey::Lam(ty, body) | CompositeKey::ForallE(ty, body) => mix_hash(child_hash(rt, ty)?, child_hash(rt, body)?),
        CompositeKey::LetE(ty, val, body, nd) => mix_hash(
            if nd { 17 } else { 19 },
            mix_hash(child_hash(rt, ty)?, mix_hash(child_hash(rt, val)?, child_hash(rt, body)?)),
        ),
        CompositeKey::Proj(type_name, idx, body) => {
            let Some(idx_u64) = idx.to_machine::<u64>() else { return Ok(None); };
            mix_hash(mix_hash(type_name.hash(), idx_u64), child_hash(rt, body)?)
        }
    }))
}

#[inline]
fn composite_matches<C: Core>(rt: &mut Rt<H<C>>, other: E, key: &CompositeKey<'_>) -> R<bool> {
    let r = other.erase();
    if !r.is_external() {
        let tag = r.obj_tag();
        return match *key {
            CompositeKey::App(f, a) => Ok(tag == APP && r.field(0).same(f.erase()) && r.field(1).same(a.erase())),
            CompositeKey::Lam(ty, body) => Ok(tag == LAM && r.field(1).same(ty.erase()) && r.field(2).same(body.erase())),
            CompositeKey::ForallE(ty, body) => Ok(tag == FORALL && r.field(1).same(ty.erase()) && r.field(2).same(body.erase())),
            CompositeKey::LetE(ty, val, body, nd) => Ok(tag == LET
                && (r.scalar_field::<u8>(4, 8) != 0) == nd
                && r.field(1).same(ty.erase())
                && r.field(2).same(val.erase())
                && r.field(3).same(body.erase())),
            CompositeKey::Proj(type_name, idx, body) => {
                if tag != PROJ || !r.field(2).same(body.erase()) { return Ok(false); }
                let ExprView::Proj(b) = other.view(rt)? else { unreachable!("tag 11 is Expr.proj") };
                Ok(lean_rt::name::eq(type_name, b.type_name(rt)?) && idx.eq(b.idx(rt)?))
            }
        };
    }
    if let Some((kh, _)) = r.external_word() && kh & 0xff == super::super::handles::K_EXPR {
        let expected = match key {
            CompositeKey::App(..) => APP,
            CompositeKey::Lam(..) => LAM,
            CompositeKey::ForallE(..) => FORALL,
            CompositeKey::LetE(..) => LET,
            CompositeKey::Proj(..) => PROJ,
        };
        if super::super::handles::handle_tag(kh) != expected {
            return Ok(false);
        }
    }
    match (*key, other.view(rt)?) {
        (CompositeKey::App(f, a), ExprView::App(b)) => Ok(b.fn_(rt)?.same(f) && b.arg(rt)?.same(a)),
        (CompositeKey::Lam(ty, body), ExprView::Lam(b)) => Ok(b.binder_type(rt)?.same(ty) && b.body(rt)?.same(body)),
        (CompositeKey::ForallE(ty, body), ExprView::ForallE(b)) => Ok(b.binder_type(rt)?.same(ty) && b.body(rt)?.same(body)),
        (CompositeKey::LetE(ty, val, body, nd), ExprView::LetE(b)) => Ok(b.nondep(rt)? == nd
            && b.type_(rt)?.same(ty)
            && b.value(rt)?.same(val)
            && b.body(rt)?.same(body)),
        (CompositeKey::Proj(type_name, idx, body), ExprView::Proj(b)) => {
            Ok(b.struct_(rt)?.same(body) && lean_rt::name::eq(type_name, b.type_name(rt)?) && idx.eq(b.idx(rt)?))
        }
        _ => Ok(false),
    }
}

enum CompositeHit {
    Hit(Obj<lean::Expr>),
    Miss(Option<u64>),
}

/// Look up a composite node in `state.set` by its canonicalized children before allocating a rebuilt
/// `Expr`. On a hit, returns the existing canonical key without allocating; on a miss, returns the
/// precomputed hash (when available) so the caller can allocate and insert without hashing again.
#[inline]
fn lookup_composite<C: Core>(
    rt: &mut Rt<H<C>>,
    set: Ref<'_, AlphaSet>,
    pre_hash: Option<u64>,
    changed: bool,
    ckey: &CompositeKey<'_>,
) -> R<CompositeHit> {
    // When no child changed and `pre_hash` was already checked missing in `state.set`, skip the
    // second lookup and let the caller insert `term` directly.
    if !changed && let Some(h) = pre_hash {
        return Ok(CompositeHit::Miss(Some(h)));
    }
    if let Some(h) = composite_hash(rt, ckey)? {
        // Composite keys (`App`/`Lam`/`ForallE`/`LetE`/`Mdata`/`Proj`) can never match Lean's `dummy` `Const`.
        if let Some((existing, _)) = super::super::phm::phm_find(set, h, |other| composite_matches(rt, other, ckey))? {
            return Ok(CompositeHit::Hit(existing.to_owned()));
        }
        return Ok(CompositeHit::Miss(Some(h)));
    }
    Ok(CompositeHit::Miss(None))
}

#[inline]
fn finish_composite_miss<C: Core, S: ShareState>(
    rt: &mut Rt<H<C>>,
    state: Obj<S>,
    r: Obj<lean::Expr>,
    hash: Option<u64>,
) -> R<(Obj<lean::Expr>, bool, Obj<S>)> {
    if let Some(h) = hash {
        let state = S::insert_hashed(rt, state, Some(h), r.clone())?;
        Ok((r, true, state))
    } else {
        S::save_set(rt, state, r, None)
    }
}

fn alpha_hash_of<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<u64> {
    use lean_rt::name::mix_hash;
    let r = e.erase();
    if !r.is_external() {
        let ch_ref = |rt: &mut Rt<H<C>>, f: Ref| -> R<u64> {
            if !f.is_external() {
                let t = f.obj_tag();
                Ok(if t <= 4 || t == 9 {
                    f.scalar_field::<u64>(f.num_objs(), 0) as u32 as u64
                } else {
                    (f.addr() >> 3) as u64
                })
            } else if let Some((k, _)) = f.external_word() && k & 0xff == super::super::handles::K_EXPR {
                let t = super::super::handles::handle_tag(k);
                Ok(if t <= 4 || t == 9 {
                    super::super::handles::expr_data(rt, f)? as u32 as u64
                } else {
                    (f.addr() >> 3) as u64
                })
            } else {
                let t = super::super::handles::case_tag(rt, f)?;
                Ok(if t <= 4 || t == 9 {
                    super::super::handles::expr_data(rt, f)? as u32 as u64
                } else {
                    (f.addr() >> 3) as u64
                })
            }
        };
        return Ok(match r.obj_tag() {
            5 => mix_hash(ch_ref(rt, r.field(0))?, ch_ref(rt, r.field(1))?),
            6 | 7 => mix_hash(ch_ref(rt, r.field(1))?, ch_ref(rt, r.field(2))?),
            8 => {
                let nd = r.scalar_field::<u8>(4, 8) != 0;
                mix_hash(if nd { 17 } else { 19 }, mix_hash(ch_ref(rt, r.field(1))?, mix_hash(ch_ref(rt, r.field(2))?, ch_ref(rt, r.field(3))?)))
            }
            10 => mix_hash(13, ch_ref(rt, r.field(1))?),
            11 => {
                if let ExprView::Proj(v) = e.view(rt)? {
                    if let Some(idx) = v.idx(rt)?.to_machine::<u64>() {
                        let nh = v.type_name(rt)?.hash();
                        let s = v.struct_(rt)?;
                        mix_hash(mix_hash(nh, idx), ch_ref(rt, s.erase())?)
                    } else {
                        let f = fns(rt).sharing.hash;
                        return rt.call_fn_ir(f, (e,));
                    }
                } else {
                    unreachable!("tag 11 is Expr.proj")
                }
            }
            _ => r.scalar_field::<u64>(r.num_objs(), 0) as u32 as u64,
        });
    }
    macro_rules! hash {
        ($value:expr) => {{
            let child = $value?;
            child_hash(rt, child)?
        }};
    }
    Ok(match e.view(rt)? {
        ExprView::App(v) => mix_hash(hash!(v.fn_(rt)), hash!(v.arg(rt))),
        ExprView::Lam(v) => mix_hash(hash!(v.binder_type(rt)), hash!(v.body(rt))),
        ExprView::ForallE(v) => mix_hash(hash!(v.binder_type(rt)), hash!(v.body(rt))),
        ExprView::LetE(v) => mix_hash(if v.nondep(rt)? { 17 } else { 19 }, mix_hash(hash!(v.type_(rt)), mix_hash(hash!(v.value(rt)), hash!(v.body(rt))))),
        ExprView::Mdata(v) => mix_hash(13, hash!(v.expr(rt))),
        ExprView::Proj(v) => {
            if let Some(idx) = v.idx(rt)?.to_machine::<u64>() {
                let nh = v.type_name(rt)?.hash();
                let bh = hash!(v.struct_(rt));
                mix_hash(mix_hash(nh, idx), bh)
            } else {
                let f = fns(rt).sharing.hash;
                return rt.call_fn_ir(f, (e,));
            }
        }
        _ => expr_data(rt, e)? as u32 as u64,
    })
}

trait ShareState: Sized + lean_rt::obj::Erasable + 'static {
    /// The error type of the traversal's monad.
    type Error: 'static;
    const CACHED: bool;
    fn set(state: Ref<Self>) -> Ref<AlphaSet>;
    fn map_nonempty(state: Ref<Self>) -> bool;
    fn cached<'a>(state: Ref<'a, Self>, key: E) -> Option<E<'a>>;
    fn insert_hashed<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, hash: Option<u64>, key: Obj<lean::Expr>) -> R<Obj<Self>>;
    fn go<C: Core>(rt: &Rt<H<C>>) -> Fun<ShareArgs<'static, Self>, Obj<ShareResult<Self>>>;
    fn save_set<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, r: Obj<lean::Expr>, known_missing_hash: Option<u64>) -> R<(Obj<lean::Expr>, bool, Obj<Self>)>;
    fn flush_map(state: Obj<Self>, pending: &mut Vec<(Obj<lean::Expr>, Obj<lean::Expr>)>) -> Obj<Self>;
}

impl ShareState for lean::AlphaShareState {
    type Error = Any;
    const CACHED: bool = true;
    fn set(state: Ref<Self>) -> Ref<AlphaSet> { state.set() }
    fn map_nonempty(state: Ref<Self>) -> bool {
        state.map().size().to_machine::<usize>().unwrap_or(1) != 0
    }
    fn cached<'a>(state: Ref<'a, Self>, key: E) -> Option<E<'a>> { pointer_find(state.map(), key) }
    fn insert_hashed<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, hash: Option<u64>, key: Obj<lean::Expr>) -> R<Obj<Self>> {
        let state = state.into_mut().try_update_set(|set| match hash {
            Some(h) => alpha_insert_hashed(rt, set, h, key, Obj::scalar(0)),
            None => alpha_insert(rt, set, key, Obj::scalar(0)),
        })?;
        Ok(state.into_obj())
    }
    fn go<C: Core>(rt: &Rt<H<C>>) -> Fun<ShareArgs<'static, Self>, Obj<ShareResult<Self>>> { fns(rt).sharing.share }
    fn save_set<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, r: Obj<lean::Expr>, known_missing_hash: Option<u64>) -> R<(Obj<lean::Expr>, bool, Obj<Self>)> {
        let (hash, prev) = match known_missing_hash {
            Some(h) => (h, None),
            None => {
                let h = alpha_hash_of(rt, r.borrow())?;
                let p = shared_key(rt, state.borrow().set(), h, r.borrow(), true)?.map(Ref::to_owned);
                (h, p)
            }
        };
        let fresh = prev.is_none();
        let canonical = prev.unwrap_or(r);
        let mut state = state.into_mut();
        if fresh {
            state = state.try_update_set(|set| alpha_insert_hashed(rt, set, hash, canonical.clone(), Obj::scalar(0)))?;
        }
        Ok((canonical, fresh, state.into_obj()))
    }
    fn flush_map(state: Obj<Self>, pending: &mut Vec<(Obj<lean::Expr>, Obj<lean::Expr>)>) -> Obj<Self> {
        if pending.is_empty() { return state; }
        let mut state = state.into_mut();
        state.update_map(|mut map| {
            for (k, v) in pending.drain(..) {
                map = pointer_insert(map, k, v);
            }
            map
        });
        state.into_obj()
    }
}

fn save_direct<C: Core>(rt: &mut Rt<H<C>>, state: Obj<lean::AlphaShareState>, e: Obj<lean::Expr>, r: Obj<lean::Expr>) -> R<(Obj<lean::Expr>, Obj<lean::AlphaShareState>)> {
    let (canonical, fresh, state) = lean::AlphaShareState::save_set(rt, state, r, None)?;
    let same_ptr = e.borrow().same(canonical.borrow());
    let mut state = state.into_mut();
    state.update_map(|map| {
        let map = pointer_insert(map, e, canonical.clone());
        if fresh && !same_ptr { pointer_insert(map, canonical.clone(), canonical.clone()) } else { map }
    });
    Ok((canonical, state.into_obj()))
}

impl ShareState for AlphaSet {
    /// `AlphaShareCommon.Cache`.
    type Error = lean::HashMapRaw<lean::Expr, Any>;
    const CACHED: bool = false;
    fn set(state: Ref<Self>) -> Ref<AlphaSet> { state }
    fn map_nonempty(_: Ref<Self>) -> bool { false }
    fn cached<'a>(_: Ref<'a, Self>, _: E) -> Option<E<'a>> { None }
    fn insert_hashed<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, hash: Option<u64>, key: Obj<lean::Expr>) -> R<Obj<Self>> {
        match hash {
            Some(h) => alpha_insert_hashed(rt, state, h, key, Obj::scalar(0)),
            None => alpha_insert(rt, state, key, Obj::scalar(0)),
        }
    }
    fn go<C: Core>(rt: &Rt<H<C>>) -> Fun<ShareArgs<'static, Self>, Obj<ShareResult<Self>>> { fns(rt).sharing.incremental }
    fn save_set<C: Core>(rt: &mut Rt<H<C>>, state: Obj<Self>, r: Obj<lean::Expr>, known_missing_hash: Option<u64>) -> R<(Obj<lean::Expr>, bool, Obj<Self>)> {
        let (hash, prev) = match known_missing_hash {
            Some(h) => (h, None),
            None => {
                let h = alpha_hash_of(rt, r.borrow())?;
                let p = shared_key(rt, state.borrow(), h, r.borrow(), true)?.map(Ref::to_owned);
                (h, p)
            }
        };
        if let Some(prev) = prev {
            Ok((prev, false, state))
        } else {
            let state = alpha_insert_hashed(rt, state, hash, r.clone(), Obj::scalar(0))?;
            Ok((r, true, state))
        }
    }
    fn flush_map(state: Obj<Self>, pending: &mut Vec<(Obj<lean::Expr>, Obj<lean::Expr>)>) -> Obj<Self> {
        pending.clear();
        state
    }
}

/// Reusable scratch storage for `ShareLocal` across `AlphaShareCommon.go` calls.
/// Always cleared before storing back on `MetaHost`, so it retains no Lean objects between calls.
#[derive(Default)]
pub(in super::super) struct ShareScratch {
    seen: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    pending_map: Vec<(Obj<lean::Expr>, Obj<lean::Expr>)>,
}

const SHARE_SCRATCH_MAX_CAP: usize = 2048;

/// Per-call Rust scratch state for `visit`:
/// - `seen`: fast pointer cache retaining visited shared keys for the duration of `run`.
/// - `pending_map`: deferred `AlphaShareState.map` inserts for `AlphaShareCommon.go` (`S::CACHED`).
///   `AlphaShareCommon.lean:222` (`shareCommonAlpha`, the sole caller of private `go`) immediately
///   discards `map` on `.ok` and only observes `map` on `.error` (when `checkReducible`/`checkProj`
///   rejects a subterm). Flushing `pending_map` right before throwing preserves exact error `Cache`
///   semantics while avoiding Lean `DHashMap` allocations on every `.ok` traversal.
struct ShareLocal {
    seen: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    pending_map: Vec<(Obj<lean::Expr>, Obj<lean::Expr>)>,
    incoming_map_nonempty: bool,
    can_throw: bool,
}

type VisitResult<S> = Result<(Obj<lean::Expr>, Obj<S>), Obj<ShareResult<S>>>;

fn visit<C: Core, S: ShareState>(
    rt: &mut Rt<H<C>>,
    term: E,
    ctx: Ref<lean::AlphaShareContext>,
    mut state: Obj<S>,
    local: &mut ShareLocal,
) -> R<VisitResult<S>> {
    let addr = term.addr();
    let shared = term.is_shared();
    if shared && !local.seen.is_empty() && let Some((_, cached)) = local.seen.get(&addr) {
        return Ok(Ok((cached.clone(), state)));
    }
    let er = term.erase();
    let (composite, kexpr_no_let) = if !er.is_external() {
        (matches!(er.obj_tag(), APP | LAM | FORALL | LET | MDATA | PROJ), false)
    } else if let Some((k, _)) = er.external_word() && k & 0xff == super::super::handles::K_EXPR {
        let tag = super::super::handles::handle_tag(k);
        let eid = crate::expr::Expr((k >> 32) as u32);
        let no_let = (rt.elab().m.st_ref().ex.flags(eid) & crate::expr::F_LET) == 0;
        (matches!(tag, APP | LAM | FORALL | LET | MDATA | PROJ), no_let)
    } else {
        (
            matches!(term.view(rt)?, ExprView::App(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::LetE(_) | ExprView::Mdata(_) | ExprView::Proj(_)),
            false,
        )
    };
    // `state.map` owns its `ExprPtr` keys, so an exclusive `term` (`!shared`) cannot be present in it.
    if shared && composite && local.incoming_map_nonempty && let Some(cached) = S::cached(state.borrow(), term) {
        let owned = cached.to_owned();
        local.seen.insert(addr, (term.to_owned(), owned.clone()));
        return Ok(Ok((owned, state)));
    }
    // A `K_EXPR` handle's children are handles, never the set's keys, so Lean's traversal rebuilds it on every visit.
    // When checks are off (`!local.can_throw`, so no check can fail and `shareCommonAlpha` discards `map`) and the
    // handle contains no `LetE` (conservatively excluded), if the form it rebuilt to before is already a key of this
    // set, every subterm finds its existing key and inserts nothing.
    let cacheable_handle = composite && kexpr_no_let;
    if cacheable_handle && !local.can_throw && let Some(form) = rt.host.hs.alpha_shared(term).map(Ref::to_owned) && is_key(rt, S::set(state.borrow()), form.borrow())? {
        if shared {
            local.seen.insert(addr, (term.to_owned(), form.clone()));
        }
        return Ok(Ok((form, state)));
    }
    let skip_lookup = if composite && !shared && !er.is_external() {
        // An exclusive composite `term` (`rc == 1`) is not itself in `state.set`. If any `alphaEq`-checked
        // child is also exclusive (`rc == 1`, non-external), no distinct key in `state.set` can point to it.
        let is_excl = |f: Ref<'_>| !f.is_scalar() && !f.is_external() && !f.is_shared();
        match er.obj_tag() {
            APP => is_excl(er.field(0)) || is_excl(er.field(1)),
            LAM | FORALL => is_excl(er.field(1)) || is_excl(er.field(2)),
            LET => is_excl(er.field(1)) || is_excl(er.field(2)) || is_excl(er.field(3)),
            MDATA => is_excl(er.field(1)),
            PROJ => is_excl(er.field(2)),
            _ => false,
        }
    } else if composite
        && let Some((k_full, d)) = er.external_word()
        && k_full & 0xff == super::super::handles::K_EXPR
    {
        let eid = crate::expr::Expr((k_full >> 32) as u32);
        let node = rt.elab().m.st_ref().get(eid);
        let hs = &rt.host.hs;
        let r = term.erase();
        match node {
            crate::expr::E::App(f, a) => {
                (!hs.has_projected_field(r, d, 0) && !hs.has_expr_handle(f))
                    || (!hs.has_projected_field(r, d, 1) && !hs.has_expr_handle(a))
            }
            crate::expr::E::Lam(_, _, t, b) | crate::expr::E::Pi(_, _, t, b) => {
                (!hs.has_projected_field(r, d, 1) && !hs.has_expr_handle(t))
                    || (!hs.has_projected_field(r, d, 2) && !hs.has_expr_handle(b))
            }
            crate::expr::E::Let(_, t, v, b, _) => {
                (!hs.has_projected_field(r, d, 1) && !hs.has_expr_handle(t))
                    || (!hs.has_projected_field(r, d, 2) && !hs.has_expr_handle(v))
                    || (!hs.has_projected_field(r, d, 3) && !hs.has_expr_handle(b))
            }
            crate::expr::E::MData(_, b) => !hs.has_projected_field(r, d, 1) && !hs.has_expr_handle(b),
            crate::expr::E::Proj(_, _, b) => !hs.has_projected_field(r, d, 2) && !hs.has_expr_handle(b),
            _ => false,
        }
    } else {
        false
    };
    let pre_hash = if !skip_lookup {
        let hash = alpha_hash_of(rt, term)?;
        if let Some(found) = shared_key(rt, S::set(state.borrow()), hash, term, !S::CACHED || composite)? {
            let owned = found.to_owned();
            if shared {
                local.seen.insert(addr, (term.to_owned(), owned.clone()));
            }
            return Ok(Ok((owned, state)));
        }
        Some(hash)
    } else {
        None
    };
    macro_rules! child {
        ($old:expr) => {{
            let old = $old?;
            match visit(rt, old, ctx, state, local)? {
                Ok((term, next)) => { state = next; (old, term) }
                Err(error) => return Ok(Err(error)),
            }
        }};
    }
    let view = term.view(rt)?;
    let (form, fresh, state) = match view {
        ExprView::App(v) => {
            let (old_fn, f) = child!(v.fn_(rt));
            let (old_arg, a) = child!(v.arg(rt));
            let changed = !old_fn.same(f.borrow()) || !old_arg.same(a.borrow());
            let hit = lookup_composite(rt, S::set(state.borrow()), pre_hash, changed, &CompositeKey::App(f.borrow(), a.borrow()))?;
            match hit {
                CompositeHit::Hit(existing) => (existing, false, state),
                CompositeHit::Miss(h) => {
                    let r = if changed { mk_app(rt, f, a)? } else { term.to_owned() };
                    finish_composite_miss(rt, state, r, h)?
                }
            }
        }
        ExprView::Lam(v) => {
            let (old_ty, ty) = child!(v.binder_type(rt));
            let (old_body, body) = child!(v.body(rt));
            let changed = !old_ty.same(ty.borrow()) || !old_body.same(body.borrow());
            let hit = lookup_composite(rt, S::set(state.borrow()), pre_hash, changed, &CompositeKey::Lam(ty.borrow(), body.borrow()))?;
            match hit {
                CompositeHit::Hit(existing) => (existing, false, state),
                CompositeHit::Miss(h) => {
                    let r = if changed {
                        let name = v.binder_name(rt)?.to_owned();
                        let info = v.binder_info(rt)?;
                        mk_binding(rt, LAM, name, ty, body, info)?
                    } else {
                        term.to_owned()
                    };
                    finish_composite_miss(rt, state, r, h)?
                }
            }
        }
        ExprView::ForallE(v) => {
            let (old_ty, ty) = child!(v.binder_type(rt));
            let (old_body, body) = child!(v.body(rt));
            let changed = !old_ty.same(ty.borrow()) || !old_body.same(body.borrow());
            let hit = lookup_composite(rt, S::set(state.borrow()), pre_hash, changed, &CompositeKey::ForallE(ty.borrow(), body.borrow()))?;
            match hit {
                CompositeHit::Hit(existing) => (existing, false, state),
                CompositeHit::Miss(h) => {
                    let r = if changed {
                        let name = v.binder_name(rt)?.to_owned();
                        let info = v.binder_info(rt)?;
                        mk_binding(rt, FORALL, name, ty, body, info)?
                    } else {
                        term.to_owned()
                    };
                    finish_composite_miss(rt, state, r, h)?
                }
            }
        }
        ExprView::LetE(v) => {
            let (old_ty, ty) = child!(v.type_(rt));
            let (old_value, value) = child!(v.value(rt));
            let (old_body, body) = child!(v.body(rt));
            let changed = !old_ty.same(ty.borrow()) || !old_value.same(value.borrow()) || !old_body.same(body.borrow());
            let nondep = v.nondep(rt)?;
            let hit = lookup_composite(rt, S::set(state.borrow()), pre_hash, changed, &CompositeKey::LetE(ty.borrow(), value.borrow(), body.borrow(), nondep))?;
            match hit {
                CompositeHit::Hit(existing) => (existing, false, state),
                CompositeHit::Miss(h) => {
                    let r = if changed {
                        let name = v.decl_name(rt)?.to_owned();
                        mk_let(rt, name, ty, value, body, nondep)?
                    } else {
                        term.to_owned()
                    };
                    finish_composite_miss(rt, state, r, h)?
                }
            }
        }
        ExprView::Mdata(v) => {
            let (old, body) = child!(v.expr(rt));
            let changed = !old.same(body.borrow());
            if !changed && let Some(h) = pre_hash {
                finish_composite_miss(rt, state, term.to_owned(), Some(h))?
            } else {
                let h = lean_rt::name::mix_hash(13, child_hash(rt, body.borrow())?);
                let mut data: Option<Ref<lean::KVMap>> = None;
                let existing = super::super::phm::phm_find(S::set(state.borrow()), h, |other| {
                    let r = other.erase();
                    if !r.is_external() {
                        if r.obj_tag() != MDATA || !r.field(1).same(body.borrow().erase()) { return Ok(false); }
                        let d = match data {
                            Some(d) => d,
                            None => *data.insert(v.data(rt)?),
                        };
                        let ExprView::Mdata(b) = other.view(rt)? else { unreachable!("tag 10 is Expr.mdata") };
                        let other_data = b.data(rt)?;
                        return lean_rt::calls::kvmap_eqv(rt, d, other_data);
                    }
                    if let Some((kh, _)) = r.external_word() && kh & 0xff == super::super::handles::K_EXPR
                        && super::super::handles::handle_tag(kh) != MDATA
                    {
                        return Ok(false);
                    }
                    let ExprView::Mdata(b) = other.view(rt)? else { return Ok(false); };
                    if !b.expr(rt)?.same(body.borrow()) { return Ok(false); }
                    let d = match data {
                        Some(d) => d,
                        None => *data.insert(v.data(rt)?),
                    };
                    let other_data = b.data(rt)?;
                    lean_rt::calls::kvmap_eqv(rt, d, other_data)
                })?.map(|(k, _)| k.to_owned());
                match existing {
                    Some(existing) => (existing, false, state),
                    None => {
                        let r = if changed {
                            let d = match data { Some(d) => d, None => v.data(rt)? };
                            mk_mdata(rt, d.to_owned(), body)?
                        } else {
                            term.to_owned()
                        };
                        finish_composite_miss(rt, state, r, Some(h))?
                    }
                }
            }
        }
        ExprView::Const(v) => {
            let reject = if ctx.check_reducible() {
                let name = v.decl_name(rt)?;
                super::queries::is_unfold_reducible_candidate(rt, ctx.env().erase(), name)?
            } else {
                false
            };
            if reject {
                let state = S::flush_map(state, &mut local.pending_map);
                let f = S::go(rt);
                let out = rt.call_fn_ir(f, (term.to_owned(), ctx, state))?;
                return Ok(match out.borrow().view() {
                    StateResultView::Ok(v) => Ok((v.field0().to_owned(), v.field1().to_owned())),
                    StateResultView::Error(_) => Err(out),
                });
            }
            let owned = term.to_owned();
            let state = S::insert_hashed(rt, state, pre_hash, owned.clone())?;
            if shared {
                local.seen.insert(addr, (owned.clone(), owned.clone()));
            }
            return Ok(Ok((owned, state)));
        }
        ExprView::Proj(v) => {
            if ctx.check_proj() {
                let state = S::flush_map(state, &mut local.pending_map);
                let f = S::go(rt);
                let out = rt.call_fn_ir(f, (term.to_owned(), ctx, state))?;
                return Ok(match out.borrow().view() {
                    StateResultView::Ok(v) => Ok((v.field0().to_owned(), v.field1().to_owned())),
                    StateResultView::Error(_) => Err(out),
                });
            }
            let (old, body) = child!(v.struct_(rt));
            let changed = !old.same(body.borrow());
            if !changed && let Some(h) = pre_hash {
                finish_composite_miss(rt, state, term.to_owned(), Some(h))?
            } else {
                let type_name = v.type_name(rt)?;
                let idx = v.idx(rt)?;
                let hit = lookup_composite(rt, S::set(state.borrow()), pre_hash, changed, &CompositeKey::Proj(type_name, idx, body.borrow()))?;
                match hit {
                    CompositeHit::Hit(existing) => (existing, false, state),
                    CompositeHit::Miss(h) => {
                        let r = if changed { mk_proj(rt, type_name.to_owned(), idx.to_owned(), body)? } else { term.to_owned() };
                        finish_composite_miss(rt, state, r, h)?
                    }
                }
            }
        }
        _ => {
            let owned = term.to_owned();
            let state = S::insert_hashed(rt, state, pre_hash, owned.clone())?;
            if shared {
                local.seen.insert(addr, (owned.clone(), owned.clone()));
            }
            return Ok(Ok((owned, state)));
        }
    };
    let e_owned = term.to_owned();
    let same_ptr = e_owned.borrow().same(form.borrow());
    if shared {
        local.seen.insert(addr, (e_owned.clone(), form.clone()));
    }
    if S::CACHED && local.can_throw {
        local.pending_map.push((e_owned.clone(), form.clone()));
        if fresh && !same_ptr {
            local.pending_map.push((form.clone(), form.clone()));
        }
    }
    if cacheable_handle && !same_ptr {
        rt.host.hs.set_alpha_shared(e_owned.erase(), form.clone());
    }
    Ok(Ok((form, state)))
}

/// Whether `e` is itself a key of `set`.
fn is_key<C: Core>(rt: &mut Rt<H<C>>, set: Ref<AlphaSet>, e: E) -> R<bool> {
    let hash = alpha_hash_of(rt, e)?;
    Ok(super::queries::alpha_find(rt, set, hash, e)?.is_some_and(|(key, _)| key.same(e)))
}

fn run<C: Core, S: ShareState>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: Ref<lean::AlphaShareContext>, state: Obj<S>) -> R<Obj<ShareResult<S>>> {
    let scratch = rt.host.alpha_share_scratch.take().unwrap_or_default();
    let mut local = ShareLocal {
        seen: scratch.seen,
        pending_map: scratch.pending_map,
        incoming_map_nonempty: S::map_nonempty(state.borrow()),
        can_throw: ctx.check_reducible() || ctx.check_proj(),
    };
    let res = visit(rt, e.borrow(), ctx, state, &mut local);
    local.seen.clear();
    local.pending_map.clear();
    if local.seen.capacity() <= SHARE_SCRATCH_MAX_CAP && local.pending_map.capacity() <= SHARE_SCRATCH_MAX_CAP {
        rt.host.alpha_share_scratch = Some(ShareScratch { seen: local.seen, pending_map: local.pending_map });
    }
    Ok(match res? {
        Ok((e, state)) => Obj::<ShareResult<_>>::ok(e, state),
        Err(error) => error,
    })
}

lean_rt::prim! {
    fn set_insert[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapInsertAtredArg => (set, key, value) -> Obj<AlphaSet> {
        alpha_insert(rt, set, key, value)
    }
}

lean_rt::prim! {
    fn map_insert[C: Core](_rt: H<C>) for lean_rt::overrides::DHashMapRawInsertAtredArg => (map, key, value) -> Obj<PointerMap<Any>> {
        Ok(pointer_insert(map, key, value))
    }
}

lean_rt::prim! {
    fn map_get[C: Core](_rt: H<C>) for lean_rt::overrides::DHashMapRawConstGetAtredArg => (map, key) -> Obj<Opt<Any>> {
        Ok(pointer_find(map, key).map_or_else(Obj::none, |value| Obj::some(value.to_owned())))
    }
}

lean_rt::prim! {
    fn alpha_hash[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymAlphaHash => (e) -> u64 {
        alpha_hash_of(rt, e)
    }
}

lean_rt::prim! {
    fn save[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymSaveredArg => (e, r, state) -> Obj<ShareResult<lean::AlphaShareState>> {
        let (value, state) = save_direct(rt, state, e, r)?;
        Ok(Obj::<ShareResult<_>>::ok(value, state))
    }
}

lean_rt::prim! {
    fn save_incremental[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymSaveIncredArg => (e, state) -> Obj<ShareResult<AlphaSet>> {
        let (value, _, state) = AlphaSet::save_set(rt, state, e, None)?;
        Ok(Obj::<ShareResult<_>>::ok(value, state))
    }
}

lean_rt::prim! {
    fn save_incremental_full[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymSaveInc => (e, _ctx, state) -> Obj<ShareResult<AlphaSet>> {
        let (value, _, state) = AlphaSet::save_set(rt, state, e, None)?;
        Ok(Obj::<ShareResult<_>>::ok(value, state))
    }
}

lean_rt::prim! {
    fn share[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymGo => (e, ctx, state) -> Obj<ShareResult<lean::AlphaShareState>> {
        run(rt, e, ctx, state)
    }
}

lean_rt::prim! {
    fn share_incremental[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymShareCommonAlphaIncGo => (e, ctx, state) -> Obj<ShareResult<AlphaSet>> {
        run(rt, e, ctx, state)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(alpha_hash::<C>());
    rt.over_sig(map_get::<C>());
    rt.over_sig(map_insert::<C>());
    rt.over_sig(save::<C>());
    rt.over_sig(share::<C>());
    rt.over_sig(share_incremental::<C>());
    rt.over_sig(save_incremental::<C>());
    rt.over_sig(save_incremental_full::<C>());
    rt.over_sig(set_insert::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use crate::elab::lean_meta::{fun, metam::testing::empty_map};
    use lean_rt::views::{PhmEntryView, PhmNodeView};

    fn same_nodes(a: Ref<AlphaSet>, b: Ref<AlphaSet>) {
        match (a.view(), b.view()) {
            (PhmNodeView::Entries(a), PhmNodeView::Entries(b)) => {
                assert_eq!(a.es().len(), b.es().len());
                for (a, b) in a.es().iter().zip(b.es().iter()) {
                    match (a.view(), b.view()) {
                        (PhmEntryView::Null, PhmEntryView::Null) => {}
                        (PhmEntryView::Ref(a), PhmEntryView::Ref(b)) => same_nodes(a.node(), b.node()),
                        (PhmEntryView::Entry(a), PhmEntryView::Entry(b)) => {
                            assert!(a.key().same(b.key()) && a.val().same(b.val()));
                        }
                        _ => panic!("different hash map entries"),
                    }
                }
            }
            (PhmNodeView::Collision(a), PhmNodeView::Collision(b)) => {
                assert_eq!(a.ks().len(), b.ks().len());
                assert_eq!(a.vs().len(), b.vs().len());
                assert!(a.ks().iter().zip(b.ks().iter()).all(|(a, b)| a.same(b)));
                assert!(a.vs().iter().zip(b.vs().iter()).all(|(a, b)| a.same(b)));
            }
            _ => panic!("different hash map nodes"),
        }
    }

    fn same_pointer_maps<V>(a: Ref<PointerMap<V>>, b: Ref<PointerMap<V>>) {
        assert!(a.size().eq(b.size()));
        assert_eq!(a.buckets().len(), b.buckets().len());
        for (mut a, mut b) in a.buckets().iter().zip(b.buckets().iter()) {
            loop {
                match (a.view(), b.view()) {
                    (AssocListView::Nil, AssocListView::Nil) => break,
                    (AssocListView::Cons(x), AssocListView::Cons(y)) => {
                        assert!(x.key().same(y.key()) && x.value().same(y.value()));
                        (a, b) = (x.tail(), y.tail());
                    }
                    _ => panic!("different pointer map buckets"),
                }
            }
        }
    }

    fn same_states<C: Core, S: ShareState>(rt: &mut Rt<H<C>>, x: Obj<ShareResult<S>>, y: Obj<ShareResult<S>>) -> [Obj<S>; 2] {
        let states = match (x.borrow().view(), y.borrow().view()) {
            (StateResultView::Ok(x), StateResultView::Ok(y)) => {
                assert!(eq(rt, x.field0(), y.field0(), true).unwrap());
                [x.field1().to_owned(), y.field1().to_owned()]
            }
            (StateResultView::Error(x), StateResultView::Error(y)) => [x.field1().to_owned(), y.field1().to_owned()],
            _ => panic!("different alpha-sharing results"),
        };
        let (mut a, mut b) = (Vec::new(), Vec::new());
        super::super::super::phm::phm_all(S::set(states[0].borrow()), &mut a);
        super::super::super::phm::phm_all(S::set(states[1].borrow()), &mut b);
        assert_eq!(a.len(), b.len());
        for (e, _) in a {
            assert!(b.iter().any(|&(r, _)| eq(rt, e, r, true).unwrap()));
        }
        states
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn alpha_sharing_preserves_lean_state_and_partial_failures() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let name = Obj::<lean::Name>::of_str("x");
                let sort = constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                let constant = constructors::mk_const(rt, name.clone(), Obj::list_of(std::iter::empty())).unwrap();
                let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap(), sort.clone(), constant];
                // Different metadata on the same body exercises alpha hash collisions.
                for i in 0..8 {
                    let data = Obj::<lean::DataValue>::of_nat(Obj::small(i));
                    let metadata = Obj::<lean::KVMap>::cons(Obj::pair(name.clone(), data), Obj::list_of(std::iter::empty()));
                    pool.push(mk_mdata(rt, metadata, sort.clone()).unwrap());
                }
                for _ in 0..2 {
                    for e in pool.clone() {
                        let terms = [
                            mk_app(rt, e.clone(), e.clone()).unwrap(),
                            mk_binding(rt, LAM, name.clone(), sort.clone(), e.clone(), 0).unwrap(),
                            mk_binding(rt, FORALL, name.clone(), sort.clone(), e.clone(), 0).unwrap(),
                            mk_let(rt, name.clone(), sort.clone(), sort.clone(), e.clone(), false).unwrap(),
                            mk_mdata(rt, Obj::list_of(std::iter::empty()), e.clone()).unwrap(),
                            mk_proj(rt, name.clone(), Obj::small(0), e).unwrap(),
                        ];
                        pool.extend(terms);
                    }
                }
                let f: Fun<(Obj<PointerMap<Any>>, Obj<lean::Expr>, Obj), Obj<PointerMap<Any>>> = {
                    let id = fun(rt, INSERT);
                    rt.typed_fn(id)
                };
                let mut maps = [pointer_empty(), pointer_empty()];
                let mut versions = Vec::new();
                for (i, key) in pool.iter().chain(pool.iter().rev()).enumerate() {
                    let [base, cand] = maps;
                    let expected = rt.call_fn_ir(f, (base, key.clone(), Obj::scalar(i))).unwrap();
                    let actual = pointer_insert(cand, key.clone(), Obj::scalar(i));
                    same_pointer_maps(expected.borrow(), actual.borrow());
                    assert_eq!(pointer_find(actual.borrow(), key.borrow()).map(Ref::unbox), Some(i));
                    maps = [expected, actual];
                    if i % 17 == 0 { versions.push(maps.clone()); }
                }
                for [a, b] in versions { same_pointer_maps(a.borrow(), b.borrow()); }

                let f: Fun<(Obj<AlphaSet>, Obj<lean::Expr>, Obj), Obj<AlphaSet>> = {
                    let id = fun(rt, SET_INSERT);
                    rt.typed_fn(id)
                };
                let mut maps = [empty_map(), empty_map()];
                let mut versions = Vec::new();
                for (i, key) in pool.iter().chain(pool.iter().rev()).enumerate() {
                    let [base, cand] = maps;
                    let expected = rt.call_fn_ir(f, (base, key.clone(), Obj::scalar(i))).unwrap();
                    let actual = alpha_insert(rt, cand, key.clone(), Obj::scalar(i)).unwrap();
                    same_nodes(expected.borrow(), actual.borrow());
                    maps = [expected, actual];
                    if i % 17 == 0 { versions.push(maps.clone()); }
                }
                for [a, b] in versions { same_nodes(a.borrow(), b.borrow()); }

                let (hash, share, incremental) = {
                    let f = &fns(rt).sharing;
                    (f.hash, f.share, f.incremental)
                };
                for reject_proj in [false, true] {
                    let ctx = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, reject_proj);
                    let ctx_unchecked = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let make_state = |set: Obj<AlphaSet>, map: Obj<PointerMap<lean::Expr>>| {
                        Obj::<lean::AlphaShareState>::new(map, set)
                    };
                    let mut shared_set = [empty_map(), empty_map()];
                    let mut inc = [empty_map(), empty_map()];
                    for e in pool.iter().chain(pool.iter().rev()) {
                        let expected_hash = rt.call_fn_ir(hash, (e.borrow(),)).unwrap();
                        assert_eq!(rt.call_fn(hash, (e.borrow(),)).unwrap(), expected_hash);

                        // Match `shareCommonAlpha`: fresh empty `map` per call, discarding `map` on `.ok`
                        // and verifying exact `map` parity on `.error` plus seeded retry with that `map`.
                        let [base_set, cand_set] = shared_set;
                        let base = make_state(base_set, pointer_empty());
                        let cand = make_state(cand_set, pointer_empty());
                        let expected = super::super::testing::lean(rt, share, &[], (e.clone(), ctx.borrow(), base)).unwrap();
                        let actual = rt.call_fn(share, (e.clone(), ctx.borrow(), cand)).unwrap();
                        let was_err = matches!(expected.borrow().view(), StateResultView::Error(_));
                        let [exp_st, act_st] = same_states(rt, expected, actual);
                        if was_err {
                            same_pointer_maps(exp_st.borrow().map(), act_st.borrow().map());
                            // Seeded retry (mirrors `repairAndShare -> shareCommonWithoutChecks e cache`).
                            let retry_exp = super::super::testing::lean(
                                rt, share, &[], (e.clone(), ctx_unchecked.borrow(), exp_st),
                            ).unwrap();
                            let retry_act = rt.call_fn(
                                share, (e.clone(), ctx_unchecked.borrow(), act_st),
                            ).unwrap();
                            let [r_exp, r_act] = same_states(rt, retry_exp, retry_act);
                            shared_set = [r_exp.borrow().set().to_owned(), r_act.borrow().set().to_owned()];
                        } else {
                            shared_set = [exp_st.borrow().set().to_owned(), act_st.borrow().set().to_owned()];
                        }

                        let [base, cand] = inc;
                        let expected = super::super::testing::lean(rt, incremental, &[], (e.clone(), ctx.borrow(), base)).unwrap();
                        let actual = rt.call_fn(incremental, (e.clone(), ctx.borrow(), cand)).unwrap();
                        inc = same_states(rt, expected, actual);
                    }
                }

                // Non-empty error-cache parity and seeded retry:
                // (a) Pointer-identical case: `left` populates multiple `map` entries without rebuilding any node,
                //     so `same_pointer_maps` verifies exact bucket-for-bucket identity on `.error`.
                {
                    let ctx_proj = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, true);
                    let ctx_unchecked = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let b0 = mk_bvar(rt, 0).unwrap();
                    let b1 = mk_bvar(rt, 1).unwrap();
                    let b2 = mk_bvar(rt, 2).unwrap();
                    let shared_leaf_app = mk_app(rt, b0, b1).unwrap();
                    let dup_app = mk_app(rt, shared_leaf_app.clone(), shared_leaf_app.clone()).unwrap();
                    let left_lam = mk_binding(rt, LAM, name.clone(), sort.clone(), dup_app, 0).unwrap();
                    let left = mk_app(rt, left_lam, shared_leaf_app).unwrap();
                    let right_proj = mk_proj(rt, name.clone(), Obj::small(0), b2.clone()).unwrap();
                    let failing_root = mk_app(rt, left.clone(), right_proj).unwrap();

                    let base = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let cand = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let expected = super::super::testing::lean(rt, share, &[], (failing_root.clone(), ctx_proj.borrow(), base)).unwrap();
                    let actual = rt.call_fn(share, (failing_root, ctx_proj.borrow(), cand)).unwrap();
                    assert!(matches!(expected.borrow().view(), StateResultView::Error(_)));
                    assert!(matches!(actual.borrow().view(), StateResultView::Error(_)));
                    let [exp_st, act_st] = same_states(rt, expected, actual);
                    assert!(
                        exp_st.borrow().map().size().small().unwrap() >= 3,
                        "expected non-empty error cache populated by left subtree before projection rejection"
                    );
                    same_pointer_maps(exp_st.borrow().map(), act_st.borrow().map());

                    let repaired_root = mk_app(rt, left, b2).unwrap();
                    let retry_exp = super::super::testing::lean(rt, share, &[], (repaired_root.clone(), ctx_unchecked.borrow(), exp_st)).unwrap();
                    let retry_act = rt.call_fn(share, (repaired_root, ctx_unchecked.borrow(), act_st)).unwrap();
                    assert!(matches!(retry_exp.borrow().view(), StateResultView::Ok(_)));
                    let _ = same_states(rt, retry_exp, retry_act);
                }

                // (b) Rebuilt-node error-cache case: `distinct_leaf_app` has fresh `bvar` children that
                //     canonicalize to `b0`/`b1`, causing `rebuilt_parent` to allocate a new node (`!same_ptr`)
                //     and populate both `(e, form)` and `(form, form)` in the error cache before `right_proj` throws.
                {
                    let ctx_proj = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, true);
                    let ctx_unchecked = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let b0 = mk_bvar(rt, 0).unwrap();
                    let b1 = mk_bvar(rt, 1).unwrap();
                    let b0_dup = mk_bvar(rt, 0).unwrap();
                    let b1_dup = mk_bvar(rt, 1).unwrap();
                    let b2 = mk_bvar(rt, 2).unwrap();
                    let shared_leaf_app = mk_app(rt, b0, b1).unwrap();
                    let distinct_leaf_app = mk_app(rt, b0_dup, b1_dup).unwrap();
                    let rebuilt_parent = mk_app(rt, distinct_leaf_app.clone(), b2.clone()).unwrap();
                    let dup_app = mk_app(rt, shared_leaf_app.clone(), rebuilt_parent.clone()).unwrap();
                    let left_lam = mk_binding(rt, LAM, name.clone(), sort.clone(), dup_app.clone(), 0).unwrap();
                    let left = mk_app(rt, left_lam.clone(), shared_leaf_app.clone()).unwrap();
                    let right_proj = mk_proj(rt, name.clone(), Obj::small(0), b2.clone()).unwrap();
                    let failing_root = mk_app(rt, left.clone(), right_proj).unwrap();

                    let base = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let cand = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let expected = super::super::testing::lean(rt, share, &[], (failing_root.clone(), ctx_proj.borrow(), base)).unwrap();
                    let actual = rt.call_fn(share, (failing_root, ctx_proj.borrow(), cand)).unwrap();
                    assert!(matches!(expected.borrow().view(), StateResultView::Error(_)));
                    assert!(matches!(actual.borrow().view(), StateResultView::Error(_)));
                    let [exp_st, act_st] = same_states(rt, expected, actual);
                    let exp_map = exp_st.borrow().map();
                    let act_map = act_st.borrow().map();
                    assert_eq!(exp_map.size().small(), act_map.size().small());
                    for k in [&shared_leaf_app, &distinct_leaf_app, &rebuilt_parent, &dup_app, &left_lam, &left] {
                        let v_exp = pointer_find(exp_map, k.borrow()).expect("expected map entry");
                        let v_act = pointer_find(act_map, k.borrow()).expect("actual map entry");
                        assert!(eq(rt, v_exp, v_act, true).unwrap());
                        assert_eq!(v_exp.same(k.borrow()), v_act.same(k.borrow()));
                        if !v_act.same(k.borrow()) {
                            let self_exp = pointer_find(exp_map, v_exp);
                            let self_act = pointer_find(act_map, v_act);
                            assert_eq!(self_exp.is_some(), self_act.is_some());
                            if let (Some(se), Some(sa)) = (self_exp, self_act) {
                                assert!(se.same(v_exp) && sa.same(v_act));
                            }
                        }
                    }
                    let rp_act = pointer_find(act_map, rebuilt_parent.borrow()).unwrap();
                    assert!(!rp_act.same(rebuilt_parent.borrow()), "rebuilt_parent must allocate a fresh canonical form");
                    assert!(pointer_find(act_map, rp_act).is_some_and(|v| v.same(rp_act)),
                        "fresh rebuilt form must also be cached as (form, form) in the error map");

                    let repaired_root = mk_app(rt, left, b2).unwrap();
                    let retry_exp = super::super::testing::lean(rt, share, &[], (repaired_root.clone(), ctx_unchecked.borrow(), exp_st)).unwrap();
                    let retry_act = rt.call_fn(share, (repaired_root, ctx_unchecked.borrow(), act_st)).unwrap();
                    assert!(matches!(retry_exp.borrow().view(), StateResultView::Ok(_)));
                    let _ = same_states(rt, retry_exp, retry_act);
                }

                // Warm `K_EXPR` `LetE` handle with a different `type_` than an already-admitted `LetE`:
                // visiting the handle must still visit its `type_` (inserting `type_`'s subterms and running checks).
                {
                    let ctx_unchecked = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let ctx_proj = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, true);
                    let n_let = rt.elab().m.n("x");
                    let n_s = rt.elab().m.n("S");
                    let prop_nat = rt.elab().m.st().sort(crate::level::Level(0));
                    let b0_nat = rt.elab().m.st().bvar(0);
                    let b1_nat = rt.elab().m.st().bvar(1);
                    let proj_ty_nat = rt.elab().m.st().mk(crate::expr::E::Proj(n_s, crate::expr::ProjIndex::Small(0), b1_nat));
                    let let_with_proj_ty = rt.elab().m.st().mk(crate::expr::E::Let(n_let, proj_ty_nat, prop_nat, b0_nat, false));
                    let let_handle = super::super::super::boundary::lean_expr(&mut rt.host, let_with_proj_ty);

                    // Warm `let_handle` with checks disabled against a set already containing a `LetE` with `type_ = Prop`.
                    let b0_obj = mk_bvar(rt, 0).unwrap();
                    let canonical_let = mk_let(rt, name.clone(), sort.clone(), sort.clone(), b0_obj, false).unwrap();
                    let seeded_exp = rt.call_fn(
                        share,
                        (canonical_let.clone(), ctx_unchecked.borrow(), Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map())),
                    ).unwrap();
                    let StateResultView::Ok(seeded_v) = seeded_exp.borrow().view() else { unreachable!() };
                    let seeded_set = seeded_v.field1().set().to_owned();
                    let _warm = rt.call_fn(
                        share,
                        (let_handle.clone(), ctx_unchecked.borrow(), Obj::<lean::AlphaShareState>::new(pointer_empty(), seeded_set.clone())),
                    ).unwrap();

                    // Reuse `seeded_set` (which contains `canonical_let` but not `proj_ty_nat`):
                    // 1) With checks disabled, must still visit `type_` and insert `proj_ty_nat` into `set`.
                    let exp_ok = super::super::testing::lean(
                        rt, share, &[], (let_handle.clone(), ctx_unchecked.borrow(), Obj::<lean::AlphaShareState>::new(pointer_empty(), seeded_set.clone())),
                    ).unwrap();
                    let act_ok = rt.call_fn(
                        share, (let_handle.clone(), ctx_unchecked.borrow(), Obj::<lean::AlphaShareState>::new(pointer_empty(), seeded_set.clone())),
                    ).unwrap();
                    assert!(matches!(exp_ok.borrow().view(), StateResultView::Ok(_)));
                    let _ = same_states(rt, exp_ok, act_ok);

                    // 2) With `checkProj = true`, must still visit `let_handle`'s `type_` and reject `Proj`.
                    let exp_rej = super::super::testing::lean(
                        rt, share, &[], (let_handle.clone(), ctx_proj.borrow(), Obj::<lean::AlphaShareState>::new(pointer_empty(), seeded_set.clone())),
                    ).unwrap();
                    let act_rej = rt.call_fn(
                        share, (let_handle, ctx_proj.borrow(), Obj::<lean::AlphaShareState>::new(pointer_empty(), seeded_set)),
                    ).unwrap();
                    assert!(matches!(exp_rej.borrow().view(), StateResultView::Error(_)));
                    let [e_st, a_st] = same_states(rt, exp_rej, act_rej);
                    same_pointer_maps(e_st.borrow().map(), a_st.borrow().map());
                }

                // `LetE` whose `type_` is itself a `LetE` with the same `value`, `body`, and `nondep`:
                // in Lean 4.37 `alphaEq` includes `type_`, so the outer and inner `LetE` stay distinct.
                {
                    let ctx = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let inner_let = mk_let(rt, name.clone(), sort.clone(), sort.clone(), sort.clone(), false).unwrap();
                    let outer_let = mk_let(rt, name.clone(), inner_let, sort.clone(), sort.clone(), false).unwrap();
                    let base = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let cand = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let expected = super::super::testing::lean(rt, share, &[], (outer_let.clone(), ctx.borrow(), base)).unwrap();
                    let actual = rt.call_fn(share, (outer_let, ctx.borrow(), cand)).unwrap();
                    let _ = same_states(rt, expected, actual);
                }

                // Exclusive-node fast path (`rc == 1` composite with `rc == 1` children):
                // fresh unshared expressions must produce identical results and `set`s.
                {
                    let ctx = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let make_fresh = |rt: &mut Rt<H<Native>>| -> Obj<lean::Expr> {
                        let a = mk_bvar(rt, 0).unwrap();
                        let b = mk_bvar(rt, 1).unwrap();
                        let app1 = mk_app(rt, a, b).unwrap();
                        let c = mk_bvar(rt, 2).unwrap();
                        mk_app(rt, app1, c).unwrap()
                    };
                    let e1 = make_fresh(rt);
                    let e2 = make_fresh(rt);
                    let base = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let cand = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let expected = super::super::testing::lean(rt, share, &[], (e1, ctx.borrow(), base)).unwrap();
                    let actual = rt.call_fn(share, (e2, ctx.borrow(), cand)).unwrap();
                    let _ = same_states(rt, expected, actual);
                }

                // Zero-allocation composite lookup (`App`, `Lam`, `ForallE`, `LetE`, `Mdata`, `Proj`)
                // across both Lean-owned fresh copies and `K_EXPR` handles, including hits and misses
                // on `nondep`, `Mdata` payload, and `Proj` struct/index.
                {
                    let ctx = Obj::<lean::AlphaShareContext>::new(Obj::scalar(0), false, false);
                    let n_x = rt.elab().m.n("x");
                    let n_y = rt.elab().m.n("y");
                    let n_s = rt.elab().m.n("S");
                    let n_t = rt.elab().m.n("T");
                    let name_y = Obj::<lean::Name>::of_str("y");
                    let name_s = Obj::<lean::Name>::of_str("S");
                    let name_t = Obj::<lean::Name>::of_str("T");
                    let kv_empty: Obj<lean::KVMap> = Obj::list_of(std::iter::empty::<Obj<lean_rt::view::Prod<lean::Name, lean::DataValue>>>());
                    let kv_one: Obj<lean::KVMap> = Obj::list_of([Obj::pair(name.clone(), Obj::<lean::DataValue>::of_bool(true))].into_iter());

                    let prop_nat = rt.elab().m.st().sort(crate::level::Level(0));
                    let type0_nat = {
                        let l1 = rt.elab().m.st().lv.succ(crate::level::Level(0));
                        rt.elab().m.st().sort(l1)
                    };
                    let b0_nat = rt.elab().m.st().bvar(0);
                    let kv_empty_nat = rt.elab().m.st().kv(&[]);
                    let kv_one_nat = rt.elab().m.st().kv(&[(n_x, crate::expr::KVal::Bool(true))]);
                    let app_nat = rt.elab().m.st().app(prop_nat, b0_nat);
                    let lam_nat = rt.elab().m.st().mk(crate::expr::E::Lam(n_x, crate::expr::BI::Default, prop_nat, b0_nat));
                    let pi_nat = rt.elab().m.st().mk(crate::expr::E::Pi(n_x, crate::expr::BI::Default, prop_nat, b0_nat));
                    let let_nat = rt.elab().m.st().mk(crate::expr::E::Let(n_x, prop_nat, prop_nat, b0_nat, false));
                    let let_diff_ty_nat = rt.elab().m.st().mk(crate::expr::E::Let(n_y, type0_nat, prop_nat, b0_nat, false));
                    let let_nd_nat = rt.elab().m.st().mk(crate::expr::E::Let(n_y, prop_nat, prop_nat, b0_nat, true));
                    let md0_nat = rt.elab().m.st().mk(crate::expr::E::MData(kv_empty_nat, app_nat));
                    let md1_nat = rt.elab().m.st().mk(crate::expr::E::MData(kv_one_nat, app_nat));
                    let proj0_nat = rt.elab().m.st().mk(crate::expr::E::Proj(n_s, crate::expr::ProjIndex::Small(0), app_nat));
                    let proj1_nat = rt.elab().m.st().mk(crate::expr::E::Proj(n_s, crate::expr::ProjIndex::Small(1), app_nat));
                    let proj_t_nat = rt.elab().m.st().mk(crate::expr::E::Proj(n_t, crate::expr::ProjIndex::Small(0), app_nat));

                    let build_bundle = |rt: &mut Rt<H<Native>>| -> Vec<Obj<lean::Expr>> {
                        let b0_a = mk_bvar(rt, 0).unwrap();
                        let b0_b = mk_bvar(rt, 0).unwrap();
                        let app_l = mk_app(rt, sort.clone(), b0_a).unwrap();
                        let lam_l = mk_binding(rt, LAM, name_y.clone(), sort.clone(), b0_b, 0).unwrap();
                        let b0_c = mk_bvar(rt, 0).unwrap();
                        let pi_l = mk_binding(rt, FORALL, name_y.clone(), sort.clone(), b0_c, 0).unwrap();
                        let b0_d = mk_bvar(rt, 0).unwrap();
                        let let_l = mk_let(rt, name_y.clone(), sort.clone(), sort.clone(), b0_d, false).unwrap();
                        let b0_e = mk_bvar(rt, 0).unwrap();
                        let let_nd_l = mk_let(rt, name.clone(), sort.clone(), sort.clone(), b0_e, true).unwrap();
                        let md0_l = mk_mdata(rt, kv_empty.clone(), app_l.clone()).unwrap();
                        let md1_l = mk_mdata(rt, kv_one.clone(), app_l.clone()).unwrap();
                        let proj0_l = mk_proj(rt, name_s.clone(), Obj::small(0), app_l.clone()).unwrap();
                        let proj1_l = mk_proj(rt, name_s.clone(), Obj::small(1), app_l.clone()).unwrap();
                        let proj_t_l = mk_proj(rt, name_t.clone(), Obj::small(0), app_l.clone()).unwrap();
                        let handles: Vec<_> = [app_nat, lam_nat, pi_nat, let_nat, let_diff_ty_nat, let_nd_nat, md0_nat, md1_nat, proj0_nat, proj1_nat, proj_t_nat]
                            .into_iter()
                            .map(|id| super::super::super::boundary::lean_expr(&mut rt.host, id))
                            .collect();
                        let mut out = vec![app_l, lam_l, pi_l, let_l, let_nd_l, md0_l, md1_l, proj0_l, proj1_l, proj_t_l];
                        out.extend(handles);
                        out
                    };

                    let mut exp_st = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let mut act_st = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    for (e_exp, e_act) in build_bundle(rt).into_iter().zip(build_bundle(rt)) {
                        let expected = super::super::testing::lean(rt, share, &[], (e_exp, ctx.borrow(), exp_st)).unwrap();
                        let actual = rt.call_fn(share, (e_act, ctx.borrow(), act_st)).unwrap();
                        let [next_exp, next_act] = same_states(rt, expected, actual);
                        exp_st = next_exp;
                        act_st = next_act;
                    }
                    // Second pass hits every composite in `state.set` via `lookup_composite`.
                    for (e_exp, e_act) in build_bundle(rt).into_iter().zip(build_bundle(rt)) {
                        let expected = super::super::testing::lean(rt, share, &[], (e_exp, ctx.borrow(), exp_st)).unwrap();
                        let actual = rt.call_fn(share, (e_act, ctx.borrow(), act_st)).unwrap();
                        let [next_exp, next_act] = same_states(rt, expected, actual);
                        exp_st = next_exp;
                        act_st = next_act;
                    }

                    // Lean 4.37 `alphaHash` and `alphaEq` include `LetE.type_`:
                    // 1) Two `LetE` nodes differing only in `type_` must stay distinct and both live in `set`.
                    // 2) A `K_EXPR` `LetE` handle with matching `type_` must hit the second canonical `LetE`.
                    // 3) A `LetE` whose `type_` is a fresh unshared copy (type-only rewrite, with already-canonical
                    //    `value` and `body`) must rewrite `type_` and hit the existing canonical `LetE` in `set`.
                    let level1 = constructors::mk_level_succ(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                    let sort1 = constructors::mk_sort(rt, level1.clone()).unwrap();
                    let b0_1 = mk_bvar(rt, 0).unwrap();
                    let b0_2 = mk_bvar(rt, 0).unwrap();
                    let let_ty0 = mk_let(rt, name.clone(), sort.clone(), sort.clone(), b0_1, false).unwrap();
                    let let_ty1 = mk_let(rt, name_y.clone(), sort1, sort.clone(), b0_2, false).unwrap();
                    let let_ty1_handle = super::super::super::boundary::lean_expr(&mut rt.host, let_diff_ty_nat);
                    let init_exp = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let init_act = Obj::<lean::AlphaShareState>::new(pointer_empty(), empty_map());
                    let r1_exp = super::super::testing::lean(rt, share, &[], (let_ty0.clone(), ctx.borrow(), init_exp)).unwrap();
                    let r1_act = rt.call_fn(share, (let_ty0, ctx.borrow(), init_act)).unwrap();
                    let StateResultView::Ok(v1_act) = r1_act.borrow().view() else { unreachable!() };
                    let first_canon = v1_act.field0().to_owned();
                    let [s1_exp, s1_act] = same_states(rt, r1_exp, r1_act);
                    assert!(is_key(rt, s1_act.borrow().set(), first_canon.borrow()).unwrap(),
                        "first canonical LetE must be present in state.set under its 4.37 alphaHash");
                    let r2_exp = super::super::testing::lean(rt, share, &[], (let_ty1.clone(), ctx.borrow(), s1_exp)).unwrap();
                    let r2_act = rt.call_fn(share, (let_ty1, ctx.borrow(), s1_act)).unwrap();
                    let StateResultView::Ok(v2_act) = r2_act.borrow().view() else { unreachable!() };
                    let second_canon = v2_act.field0().to_owned();
                    assert!(!second_canon.borrow().same(first_canon.borrow()),
                        "second LetE differing in type_ must remain distinct in Lean 4.37");
                    let [s2_exp, s2_act] = same_states(rt, r2_exp, r2_act);
                    assert!(is_key(rt, s2_act.borrow().set(), second_canon.borrow()).unwrap(),
                        "second canonical LetE must be present in state.set under its 4.37 alphaHash");
                    let r3_exp = super::super::testing::lean(rt, share, &[], (let_ty1_handle.clone(), ctx.borrow(), s2_exp)).unwrap();
                    let r3_act = rt.call_fn(share, (let_ty1_handle, ctx.borrow(), s2_act)).unwrap();
                    let StateResultView::Ok(v3_act) = r3_act.borrow().view() else { unreachable!() };
                    assert!(v3_act.field0().same(second_canon.borrow()),
                        "K_EXPR LetE handle with Type 0 must hit the second canonical LetE");
                    let [s3_exp, s3_act] = same_states(rt, r3_exp, r3_act);
                    // Type-only rewrite: `value` and `body` already canonical pointers from `second_canon`,
                    // only `type_` is a freshly allocated `Sort 1`. Build separate copies for reference and
                    // candidate so the candidate enters the `!shared` exclusive-node fast path (`rc == 1`).
                    let ExprView::LetE(sec_view) = second_canon.borrow().view(rt).unwrap() else { unreachable!() };
                    let canon_val = sec_view.value(rt).unwrap().to_owned();
                    let canon_body = sec_view.body(rt).unwrap().to_owned();
                    let make_type_only = |rt: &mut Rt<H<Native>>| -> Obj<lean::Expr> {
                        let fresh_sort1 = constructors::mk_sort(rt, level1.clone()).unwrap();
                        mk_let(rt, name.clone(), fresh_sort1, canon_val.clone(), canon_body.clone(), false).unwrap()
                    };
                    let let_type_only_exp = make_type_only(rt);
                    let let_type_only_act = make_type_only(rt);
                    assert!(!let_type_only_act.borrow().is_shared());
                    let r4_exp = super::super::testing::lean(rt, share, &[], (let_type_only_exp, ctx.borrow(), s3_exp)).unwrap();
                    let r4_act = rt.call_fn(share, (let_type_only_act, ctx.borrow(), s3_act)).unwrap();
                    let StateResultView::Ok(v4_act) = r4_act.borrow().view() else { unreachable!() };
                    assert!(v4_act.field0().same(second_canon.borrow()),
                        "type-only rewrite LetE must hit the existing canonical LetE");
                    let [s4_exp, s4_act] = same_states(rt, r4_exp, r4_act);
                    // Exclusive fresh LetE with exclusive composite type child (not yet in set),
                    // followed by a composite type-only rewrite whose `type_` is a fresh unshared `App`
                    // while `value` and `body` are already canonical pointers.
                    let make_excl_ty = |rt: &mut Rt<H<Native>>, decl: Obj<lean::Name>| -> Obj<lean::Expr> {
                        let fresh_sort1 = constructors::mk_sort(rt, level1.clone()).unwrap();
                        let fresh_ty_app = mk_app(rt, sort.clone(), fresh_sort1).unwrap();
                        mk_let(rt, decl, fresh_ty_app, canon_val.clone(), canon_body.clone(), false).unwrap()
                    };
                    let let_excl_ty_exp = make_excl_ty(rt, name.clone());
                    let let_excl_ty_act = make_excl_ty(rt, name.clone());
                    assert!(!let_excl_ty_act.borrow().is_shared());
                    let r5_exp = super::super::testing::lean(rt, share, &[], (let_excl_ty_exp, ctx.borrow(), s4_exp)).unwrap();
                    let r5_act = rt.call_fn(share, (let_excl_ty_act, ctx.borrow(), s4_act)).unwrap();
                    let StateResultView::Ok(v5_act) = r5_act.borrow().view() else { unreachable!() };
                    let fifth_canon = v5_act.field0().to_owned();
                    let [s5_exp, s5_act] = same_states(rt, r5_exp, r5_act);
                    assert!(is_key(rt, s5_act.borrow().set(), fifth_canon.borrow()).unwrap(),
                        "exclusive-type LetE must be inserted under its 4.37 alphaHash");
                    let let_comp_ty_rewrite_exp = make_excl_ty(rt, name_y.clone());
                    let let_comp_ty_rewrite_act = make_excl_ty(rt, name_y.clone());
                    assert!(!let_comp_ty_rewrite_act.borrow().is_shared());
                    let r6_exp = super::super::testing::lean(rt, share, &[], (let_comp_ty_rewrite_exp, ctx.borrow(), s5_exp)).unwrap();
                    let r6_act = rt.call_fn(share, (let_comp_ty_rewrite_act, ctx.borrow(), s5_act)).unwrap();
                    let StateResultView::Ok(v6_act) = r6_act.borrow().view() else { unreachable!() };
                    assert!(v6_act.field0().same(fifth_canon.borrow()),
                        "composite type-only rewrite LetE must hit the existing canonical LetE");
                    let _ = same_states(rt, r6_exp, r6_act);
                }
            });
        }).unwrap().join().unwrap();
    }
}
