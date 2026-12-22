//! LCNF declaration/signature lookup, in `findExtEntry?`'s IR, exported, local order.
#![forbid(unsafe_code)]
use super::*;

struct CompilerMemoEntry {
    name: State,
    ext_and_sig: usize,
    /// `Some(some_entry)` when an imported entry exists (already wrapped in `Option.some`), or `None` when not imported.
    result: Option<State>,
}

const COMPILER_MEMO_BITS: u32 = 12;

struct CompilerMemo {
    slots: Box<[Option<CompilerMemoEntry>]>,
    filled: Vec<u32>,
}

impl Default for CompilerMemo {
    fn default() -> Self {
        Self { slots: (0..1 << COMPILER_MEMO_BITS).map(|_| None).collect(), filled: Vec::new() }
    }
}

impl CompilerMemo {
    // A hit reuses the allocated Option.some. A collision must therefore
    // depend only on the name and extension, even in a different process.
    #[inline(always)]
    fn slot(name: Ref<'_>, ext_and_sig: usize) -> usize {
        let key = lean_rt::name::hash_any(name) ^ (ext_and_sig as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - COMPILER_MEMO_BITS)) as usize
    }

    #[inline(always)]
    fn get(&self, name: Ref<'_>, ext_and_sig: usize) -> Option<Option<&State>> {
        let e = self.slots[Self::slot(name, ext_and_sig)].as_ref()?;
        (e.ext_and_sig == ext_and_sig && lean_rt::name::eq_any(e.name.ref_handle(), name)).then_some(e.result.as_ref())
    }

    fn insert(&mut self, name: Ref<'_>, ext_and_sig: usize, result: Option<State>) {
        let i = Self::slot(name, ext_and_sig);
        let entry = CompilerMemoEntry { name: State::of(name), ext_and_sig, result };
        if self.slots[i].replace(entry).is_none() {
            self.filled.push(i as u32);
        }
    }

    fn clear(&mut self) {
        for i in std::mem::take(&mut self.filled) {
            self.slots[i as usize] = None;
        }
    }
}

/// Imported compiler entry arrays (`baseExt`, `monoExt`, `impureSigExt`, `specExtension`, `declMapExt`)
/// are sorted by `Name.quickLt`, so lookups binary-search them in place without faulting untouched pages.
/// Imported entry arrays are immutable. Retaining them also makes their addresses stable cache keys.
pub(super) type SimpEnvCacheKey = (Name, usize, usize, usize, usize, bool, bool);
pub(super) type SimpDeclCacheKey = (SimpEnvCacheKey, u8, u64);
#[derive(Default)]
pub(super) struct Entries {
    mod_key: Option<Name>,
    arrays: Vec<State>,
    by_mod: FxHashMap<(usize, usize), (Option<u32>, Option<u32>)>,
    imported_memo: CompilerMemo,
    base_ext: Option<Ref<'static>>,
    mono_ext: Option<Ref<'static>>,
    spec_ext: Option<Ref<'static>>,
    spec_cache_ext: Option<Ref<'static>>,
    impure_sig_ext: Option<Ref<'static>>,
    ir_decl_map_ext: Option<Ref<'static>>,
    pub(super) instance_pext: Option<Ref<'static>>,
    trivial_struct_ext: Option<Ref<'static>>,
    mono_type_ext: Option<Ref<'static>>,
    folder_ext: Option<Ref<'static>>,
    builtin_folders: Option<Ref<'static, lean::SMap<lean::Name, Any>>>,
    simp_decl_cache_key: Option<SimpDeclCacheKey>,
    simp_decl_cache_stamp: Option<super::BuiltStateStamp>,
    simp_decl_cache: hashbrown::HashTable<(Obj<lean::Name>, SimpDeclCacheEntry)>,
    simp_env_cache_key: Option<SimpEnvCacheKey>,
    simp_env_cache_stamp: Option<super::BuiltStateStamp>,
    impl_by_cache: hashbrown::HashTable<(Obj<lean::Name>, Option<Obj<lean::Name>>)>,
    simp_folders_cache: Option<(Obj<lean::SMap<lean::Name, Any>>, bool)>,
    to_lcnf_flags_key: Option<(Name, usize, usize, usize, usize, bool)>,
    to_lcnf_flags_stamp: Option<super::BuiltStateStamp>,
    to_lcnf_flags_cache: FxHashMap<Name, u8>,
    impl_by_cases_on_cache: FxHashMap<Name, bool>,
    pub(super) csimp_ext: Option<Ref<'static>>,
}

#[derive(Clone)]
pub(in crate::elab::lean_meta) enum SimpDeclCacheEntry {
    None,
    NotInlineNormal,
    Code {
        decl: Obj<lean::LcnfDecl>,
        is_if_reduce: bool,
        should_inline_normal: bool,
    },
}

pub(in crate::elab::lean_meta) enum InlineDeclLookup {
    Never,
    NotInlineNormal,
    Code(Obj<lean::LcnfDecl>),
}

impl Entries {
    pub(super) fn clear_module_cache(&mut self) {
        self.mod_key = None;
        crate::shared::clear_vec(&mut self.arrays);
        crate::shared::clear_map(&mut self.by_mod);
        self.imported_memo.clear();
        if self.simp_decl_cache.capacity() > 256 {
            self.simp_decl_cache = hashbrown::HashTable::new();
        } else {
            self.simp_decl_cache.clear();
        }
        self.simp_decl_cache_key = None;
        self.simp_decl_cache_stamp = None;
        if self.impl_by_cache.capacity() > 256 {
            self.impl_by_cache = hashbrown::HashTable::new();
        } else {
            self.impl_by_cache.clear();
        }
        self.simp_folders_cache = None;
        self.simp_env_cache_key = None;
        self.simp_env_cache_stamp = None;
        crate::shared::clear_map(&mut self.to_lcnf_flags_cache);
        crate::shared::clear_map(&mut self.impl_by_cases_on_cache);
        self.to_lcnf_flags_key = None;
        self.to_lcnf_flags_stamp = None;
    }

    pub(super) fn simp_decl_cache_matches(
        &self,
        key: SimpDeclCacheKey,
    ) -> Option<Option<&super::BuiltStateStamp>> {
        (self.simp_decl_cache_key == Some(key)).then_some(self.simp_decl_cache_stamp.as_ref())
    }

    pub(super) fn simp_decl_cache_reset(
        &mut self,
        key: SimpDeclCacheKey,
        stamp: Option<super::BuiltStateStamp>,
    ) {
        self.simp_decl_cache.clear();
        self.simp_decl_cache_key = Some(key);
        self.simp_decl_cache_stamp = stamp;
    }

    pub(super) fn simp_env_cache_matches(
        &self,
        key: SimpEnvCacheKey,
    ) -> Option<Option<&super::BuiltStateStamp>> {
        (self.simp_env_cache_key == Some(key)).then_some(self.simp_env_cache_stamp.as_ref())
    }

    pub(super) fn simp_env_cache_reset(
        &mut self,
        key: SimpEnvCacheKey,
        stamp: Option<super::BuiltStateStamp>,
    ) {
        self.impl_by_cache.clear();
        self.simp_folders_cache = None;
        self.simp_env_cache_key = Some(key);
        self.simp_env_cache_stamp = stamp;
    }

    pub(super) fn impl_by_cache_get(&self, name: Ref<'_, lean::Name>) -> Option<Option<Obj<lean::Name>>> {
        let h = name.hash();
        self.impl_by_cache
            .find(h, |(k, _)| k.borrow().same(name) || lean_rt::name::eq(k.borrow(), name))
            .map(|(_, v)| v.clone())
    }

    pub(super) fn impl_by_cache_insert(&mut self, name: Obj<lean::Name>, val: Option<Obj<lean::Name>>) {
        let h = name.borrow().hash();
        if let Some((_, v)) = self.impl_by_cache.find_mut(h, |(k, _)| {
            k.borrow().same(name.borrow()) || lean_rt::name::eq(k.borrow(), name.borrow())
        }) {
            *v = val;
            return;
        }
        self.impl_by_cache.insert_unique(h, (name, val), |(k, _)| k.borrow().hash());
    }

    pub(super) fn simp_folders_cache_get(&self) -> Option<(Obj<lean::SMap<lean::Name, Any>>, bool)> {
        self.simp_folders_cache.clone()
    }

    pub(super) fn simp_folders_cache_set(&mut self, folders: Obj<lean::SMap<lean::Name, Any>>, builtin_only: bool) {
        self.simp_folders_cache = Some((folders, builtin_only));
    }

    pub(super) fn simp_decl_cache_get(&self, name: Ref<'_, lean::Name>) -> Option<&SimpDeclCacheEntry> {
        let h = name.hash();
        self.simp_decl_cache
            .find(h, |(k, _)| k.borrow().same(name) || lean_rt::name::eq(k.borrow(), name))
            .map(|(_, v)| v)
    }

    pub(super) fn simp_decl_cache_insert(&mut self, name: Obj<lean::Name>, entry: SimpDeclCacheEntry) {
        let h = name.borrow().hash();
        if let Some((_, v)) = self.simp_decl_cache.find_mut(h, |(k, _)| {
            k.borrow().same(name.borrow()) || lean_rt::name::eq(k.borrow(), name.borrow())
        }) {
            *v = entry;
            return;
        }
        self.simp_decl_cache.insert_unique(h, (name, entry), |(k, _)| k.borrow().hash());
    }

    pub(super) fn to_lcnf_flags_matches(&self, key: (Name, usize, usize, usize, usize, bool)) -> Option<Option<&super::BuiltStateStamp>> {
        (self.to_lcnf_flags_key == Some(key)).then_some(self.to_lcnf_flags_stamp.as_ref())
    }

    pub(super) fn to_lcnf_flags_reset(
        &mut self,
        key: (Name, usize, usize, usize, usize, bool),
        stamp: Option<super::BuiltStateStamp>,
    ) {
        self.to_lcnf_flags_cache.clear();
        self.impl_by_cases_on_cache.clear();
        self.to_lcnf_flags_key = Some(key);
        self.to_lcnf_flags_stamp = stamp;
    }

    pub(super) fn impl_by_cases_on_get(&self, name: Name) -> Option<bool> {
        self.impl_by_cases_on_cache.get(&name).copied()
    }

    pub(super) fn impl_by_cases_on_insert(&mut self, name: Name, v: bool) {
        self.impl_by_cases_on_cache.insert(name, v);
    }

    pub(super) fn to_lcnf_flags_get(&self, name: Name) -> Option<u8> {
        self.to_lcnf_flags_cache.get(&name).copied()
    }

    pub(super) fn to_lcnf_flags_insert(&mut self, name: Name, flags: u8) {
        self.to_lcnf_flags_cache.insert(name, flags);
    }

    fn intern_array(&mut self, arr: Ref<'_>) -> u32 {
        let id = self.arrays.len() as u32;
        self.arrays.push(State::of(arr));
        id
    }

    fn find_by_id(&self, id: u32, name: Ref<'_>, signature: bool) -> Option<Obj> {
        Self::find_sorted(self.arrays[id as usize].ref_handle(), name, signature)
    }

    /// Binary search a `Name.quickLt`-sorted compiler entry array (matching Lean's `Array.binSearchAux`),
    /// avoiding full-array scans over deferred `Section::ColdEntries` / `Section::Ir` pages.
    fn find_sorted(array: Ref<'_>, name: Ref<'_>, signature: bool) -> Option<Obj> {
        let len = array.array_size();
        if len == 0 { return None; }
        let target = name.downcast::<lean::Name>().expect("a Lean.Name");
        let th = lean_rt::name::hash(target);
        let (mut lo, mut hi) = (0usize, len - 1);
        loop {
            let mid = lo + (hi - lo) / 2;
            let entry = array.array_get(mid);
            let k = if signature { entry } else { entry.field(0) }.field(0);
            let ord = if k.same(name) {
                std::cmp::Ordering::Equal
            } else {
                match super::name_raw_hash(k).cmp(&th) {
                    std::cmp::Ordering::Equal => {
                        lean_rt::name::quick_cmp_same_hash(k.downcast::<lean::Name>().expect("a Lean.Name"), target)
                    }
                    ord => ord,
                }
            };
            match ord {
                std::cmp::Ordering::Less => {
                    if mid == hi { return None; }
                    lo = mid + 1;
                }
                std::cmp::Ordering::Greater => {
                    if mid == lo { return None; }
                    hi = mid - 1;
                }
                std::cmp::Ordering::Equal => return Some(entry.to_owned()),
            }
        }
    }
}

fn module_entry<C: Core>(_rt: &mut Rt<H<C>>, state: Ref<'_>, module: usize, name: Ref<'_>, sig: bool) -> Option<Obj> {
    let modules = state.field(0);
    if module >= modules.array_size() { return None; }
    Entries::find_sorted(modules.array_get(module), name, sig)
}

fn lookup_ext<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    ext: Ref<'_>,
    name: Ref<'_>,
    sig: bool,
    simple_local: bool,
) -> R<Option<Obj>> {
    let _meter = super::super::meters::enter(super::super::meters::Kind::Environment);
    let checked_env = super::Env::resolve(rt, env)?;
    if !checked_env.engine() { return Ok(None); }
    let kind = 5 + sig as u8 + if simple_local { 2 } else { 0 };
    let env_ext = ext.field(0);
    // Imported entries belong to the base of the environment and are ready even when its checked
    // branch has work pending.
    let ei = ext_idx(env_ext);
    let active_scope = checked_env.scope() == 0 || rt.host.exts.realizations.active() == checked_env.scope();
    let memo_key = (ei << 1) | sig as usize;
    let imported: Obj = if active_scope && !name.is_scalar() {
        let current = rt.elab().module;
        if rt.host.exts.compiler_entries.mod_key != Some(current) {
            rt.host.exts.compiler_entries.clear_module_cache();
            rt.host.exts.compiler_entries.mod_key = Some(current);
        }
        if let Some(hit) = rt.host.exts.compiler_entries.imported_memo.get(name, memo_key) {
            match hit {
                Some(some_entry) => return Ok(Some(some_entry.clone().into_obj())),
                None => Obj::scalar(0),
            }
        } else {
            let mut cacheable = true;
            let result = if let Some(module) = lean_module_idx(rt, name)? {
                let cached = rt.host.exts.compiler_entries.by_mod.get(&(ei, module)).copied();
                let pair = if let Some(pair) = cached {
                    Some(pair)
                } else if let Some((ir_arr, exp_arr)) = single_module_imported_entries(rt, current, env_ext, module)? {
                    let dedup_exp = match (ir_arr, exp_arr) {
                        (Some(a), Some(b)) if a.same(b) => None,
                        (_, b) => b,
                    };
                    let pair = (
                        ir_arr.map(|a| rt.host.exts.compiler_entries.intern_array(a)),
                        dedup_exp.map(|a| rt.host.exts.compiler_entries.intern_array(a)),
                    );
                    rt.host.exts.compiler_entries.by_mod.insert((ei, module), pair);
                    Some(pair)
                } else {
                    cacheable = false;
                    None
                };
                if let Some((ir_id, exp_id)) = pair {
                    let found = ir_id.and_then(|id| rt.host.exts.compiler_entries.find_by_id(id, name, sig))
                        .or_else(|| exp_id.and_then(|id| rt.host.exts.compiler_entries.find_by_id(id, name, sig)));
                    found.map(some_obj)
                } else {
                    let ir = ir_state(rt, current, env_ext)?;
                    match module_entry(rt, ir.ref_handle(), module, name, sig) {
                        Some(entry) => Some(some_obj(entry)),
                        None => {
                            let exported = exts_version(checked_env.exts())?;
                            let imported = state(rt, env_ext, exported)?;
                            module_entry(rt, imported.ref_handle(), module, name, sig).map(some_obj)
                        }
                    }
                }
            } else {
                None
            };
            if cacheable {
                rt.host.exts.compiler_entries.imported_memo.insert(
                    name,
                    memo_key,
                    result.as_ref().map(|o| State::from(o.clone())),
                );
            }
            match result {
                Some(some_entry) => return Ok(Some(some_entry)),
                None => Obj::scalar(0),
            }
        }
    } else {
        let imported_entry = |rt: &mut Rt<H<C>>| -> R<Obj> {
            if let Some(module) = lean_module_idx(rt, name)? {
                let current = rt.elab().module;
                if rt.host.exts.compiler_entries.mod_key != Some(current) {
                    rt.host.exts.compiler_entries.clear_module_cache();
                    rt.host.exts.compiler_entries.mod_key = Some(current);
                }
                let cached = rt.host.exts.compiler_entries.by_mod.get(&(ei, module)).copied();
                let pair = if let Some(pair) = cached {
                    Some(pair)
                } else if let Some((ir_arr, exp_arr)) = single_module_imported_entries(rt, current, env_ext, module)? {
                    let dedup_exp = match (ir_arr, exp_arr) {
                        (Some(a), Some(b)) if a.same(b) => None,
                        (_, b) => b,
                    };
                    let pair = (
                        ir_arr.map(|a| rt.host.exts.compiler_entries.intern_array(a)),
                        dedup_exp.map(|a| rt.host.exts.compiler_entries.intern_array(a)),
                    );
                    rt.host.exts.compiler_entries.by_mod.insert((ei, module), pair);
                    Some(pair)
                } else {
                    None
                };
                let found = if let Some((ir_id, exp_id)) = pair {
                    ir_id.and_then(|id| rt.host.exts.compiler_entries.find_by_id(id, name, sig))
                        .or_else(|| exp_id.and_then(|id| rt.host.exts.compiler_entries.find_by_id(id, name, sig)))
                } else {
                    let ir = ir_state(rt, current, env_ext)?;
                    match module_entry(rt, ir.ref_handle(), module, name, sig) {
                        Some(entry) => Some(entry),
                        None => {
                            let exported = exts_version(checked_env.exts())?;
                            let imported = state(rt, env_ext, exported)?;
                            module_entry(rt, imported.ref_handle(), module, name, sig)
                        }
                    }
                };
                if let Some(entry) = found {
                    return Ok(some_obj(entry));
                }
            }
            Ok(Obj::scalar(0))
        };
        kept_query(rt, checked_env, kind, ext, name, 0, 0, |rt| imported_entry(rt).map(Some), imported_entry)?
    };
    if !imported.borrow().is_scalar() { return Ok(Some(imported)); }

    let mode = env_ext.field(2);
    if !mode.is_scalar() { return Ok(None); }
    let sync = mode.unbox() == 0;
    let checked = if sync { checked_exts_version(rt, env)? } else { 0 };
    let local: Obj = kept_query(rt, checked_env, kind, ext, name, 1, checked, |_| Ok(None), |rt| {
        let version = if sync { checked } else { exts_version(checked_env.exts())? };
        if !may_have_local_ext_state(rt, env_ext, version)? {
            return Ok(Obj::scalar(0));
        }
        let state = state(rt, env_ext, version)?;
        let local_raw = if simple_local { state.ref_handle().field(1).field(1) } else { state.ref_handle().field(1) };
        let local = local_raw.downcast::<lean::PersistentHashMap<lean::Name, Any>>().map_err(Trap)?;
        let name_typed = name.downcast::<lean::Name>().map_err(Trap)?;
        let entry = super::super::phm::phm_find(local, lean_rt::name::hash(name_typed), |other| {
            Ok::<_, std::convert::Infallible>(lean_rt::name::eq(name_typed, other))
        }).unwrap();
        Ok(match entry {
            Some((_, value)) => some_obj(value.to_owned()),
            None => Obj::scalar(0),
        })
    })?;
    Ok(Some(local))
}

fn lookup<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], sig: bool) -> R<u64> {
    let n = a.len();
    let Some([env, ext, name]) = rt.object_args(a, [n - 3, n - 2, n - 1]) else {
        return rt.fallback(a);
    };
    if let Some(res) = lookup_ext(rt, env, ext, name, sig, false)? {
        return Ok(res.into_raw() as u64);
    }
    let checked_env = super::Env::resolve(rt, env)?;
    if checked_env.engine() {
        return realize::with_environment(rt, checked_env, |rt| rt.fallback(a));
    }
    rt.fallback(a)
}

fn cached_ext<C: Core>(
    rt: &mut Rt<H<C>>,
    slot: fn(&mut Entries) -> &mut Option<Ref<'static>>,
    lean_name: &str,
) -> R<Ref<'static>> {
    if let Some(ext) = *slot(&mut rt.host.exts.compiler_entries) {
        return Ok(ext);
    }
    let f = rt.find_str(lean_name).expect("compiler extension");
    let p = rt.call_values(f, Vec::new())?.persist();
    *slot(&mut rt.host.exts.compiler_entries) = Some(p);
    Ok(p)
}

pub(in crate::elab::lean_meta) fn lookup_base_decl_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Obj<lean_rt::view::Opt<lean::LcnfDecl>>>> {
    let ext = cached_ext(rt, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt")?;
    match lookup_ext(rt, env, ext, name.erase(), false, false)? {
        Some(o) => Ok(Some(o.downcast().map_err(Trap)?)),
        None => Ok(None),
    }
}

pub(in crate::elab::lean_meta) fn lookup_mono_decl_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Obj<lean_rt::view::Opt<lean::LcnfDecl>>>> {
    let ext = cached_ext(rt, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt")?;
    match lookup_ext(rt, env, ext, name.erase(), false, false)? {
        Some(o) => Ok(Some(o.downcast().map_err(Trap)?)),
        None => Ok(None),
    }
}

pub(in crate::elab::lean_meta) fn lookup_impure_sig_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Obj<lean_rt::view::Opt<lean::LcnfSignature>>>> {
    let ext = cached_ext(rt, |e| &mut e.impure_sig_ext, "Lean.Compiler.LCNF.impureSigExt")?;
    match lookup_ext(rt, env, ext, name.erase(), true, false)? {
        Some(o) => Ok(Some(o.downcast().map_err(Trap)?)),
        None => Ok(None),
    }
}

/// Read `(params.len(), has_code, is_inline_if_reduce)` from `baseExt` (phase 0) or `monoExt` (phase 1)
/// without running a recursive `Shape` walk over `LcnfDecl` and its `Expr` types.
/// Returns `Ok(None)` if native extension lookup cannot answer, `Ok(Some(None))` if missing.
pub(in crate::elab::lean_meta) fn lookup_decl_meta_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
    phase: u8,
) -> R<Option<Option<(usize, bool, bool)>>> {
    let ext = if phase == 0 {
        cached_ext(rt, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt")?
    } else {
        cached_ext(rt, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt")?
    };
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), false, false)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(None));
    }
    let decl = opt_ref.field(0);
    let arity = decl.field(0).field(3).array_size();
    let val = decl.field(1);
    let has_code = !val.is_scalar() && val.tag() == 0;
    let inline_attr = decl.field(2);
    // InlineAttributeKind.inlineIfReduce has constructor tag 3 (scalar 3).
    let is_if_reduce = !inline_attr.is_scalar() && inline_attr.field(0).is_scalar() && inline_attr.field(0).unbox() == 3;
    Ok(Some(Some((arity, has_code, is_if_reduce))))
}

/// Read only `decl.to_signature().params().len()` from `baseExt` (phase 0) or `monoExt` (phase 1),
/// avoiding a full recursive `Shape` walk over the callee `LcnfDecl` and its `Expr` types.
pub(in crate::elab::lean_meta) fn lookup_decl_arity_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
    phase: u8,
) -> R<Option<usize>> {
    let ext = if phase == 0 {
        cached_ext(rt, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt")?
    } else {
        cached_ext(rt, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt")?
    };
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), false, false)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(None);
    }
    Ok(Some(opt_ref.field(0).field(0).field(3).array_size()))
}

/// Raw `Option (Signature .impure)` lookup in `impureSigExt` without walking `Signature.type_` `Expr`s.
pub(in crate::elab::lean_meta) fn lookup_impure_sig_raw_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Obj>> {
    let ext = cached_ext(rt, |e| &mut e.impure_sig_ext, "Lean.Compiler.LCNF.impureSigExt")?;
    lookup_ext(rt, env, ext, name.erase(), true, false)
}

/// Read `params.len()` from `impureSigExt` without running a `Shape` walk over `LcnfSignature`.
pub(in crate::elab::lean_meta) fn lookup_impure_sig_arity_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<usize>>> {
    let Some(opt) = lookup_impure_sig_raw_in_env(rt, env, name)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(None));
    }
    Ok(Some(Some(opt_ref.field(0).field(3).array_size())))
}

/// Read only `params[i].borrow` flags from `impureSigExt` without running a `Shape` walk over `Expr`s.
pub(in crate::elab::lean_meta) fn lookup_impure_sig_borrows_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<smallvec::SmallVec<[bool; 8]>>>> {
    let Some(opt) = lookup_impure_sig_raw_in_env(rt, env, name)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(None));
    }
    let params = opt_ref.field(0).field(3);
    let n = params.array_size();
    let mut borrows = smallvec::SmallVec::with_capacity(n);
    for i in 0..n {
        borrows.push(params.array_get(i).scalar_field::<bool>(3, 0));
    }
    Ok(Some(Some(borrows)))
}

/// Read only `sig.type_` from `impureSigExt` without walking `params` `Expr`s.
pub(in crate::elab::lean_meta) fn lookup_impure_sig_type_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<Obj<lean::Expr>>>> {
    let Some(opt) = lookup_impure_sig_raw_in_env(rt, env, name)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(None));
    }
    let ty = opt_ref.field(0).field(2).to_owned().downcast().map_err(Trap)?;
    Ok(Some(Some(ty)))
}

/// Read only `decl.to_signature().type_()` from `monoExt` without walking the `LcnfCode` body.
pub(in crate::elab::lean_meta) fn lookup_mono_decl_type_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<Obj<lean::Expr>>>> {
    let ext = cached_ext(rt, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt")?;
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), false, false)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(None));
    }
    let ty = opt_ref.field(0).field(0).field(2).to_owned().downcast().map_err(Trap)?;
    Ok(Some(Some(ty)))
}

/// Check whether `name` is present in `baseExt` (phase 0) or `monoExt` (phase 1) without `Shape` walk.
pub(in crate::elab::lean_meta) fn lookup_decl_exists_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
    phase: u8,
) -> R<Option<bool>> {
    let ext = if phase == 0 {
        cached_ext(rt, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt")?
    } else {
        cached_ext(rt, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt")?
    };
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), false, false)? else {
        return Ok(None);
    };
    Ok(Some(!opt.borrow().is_scalar()))
}

/// Check whether `name` has an entry in `specExtension` without running a `Shape` walk over `SpecEntry`.
pub(in crate::elab::lean_meta) fn has_spec_entry_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<bool>> {
    let ext = cached_ext(rt, |e| &mut e.spec_ext, "Lean.Compiler.LCNF.specExtension")?;
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), true, true)? else {
        return Ok(None);
    };
    Ok(Some(!opt.borrow().is_scalar()))
}

/// Raw `Code.sizeLe` on an untyped `LcnfCode` object (matching `lcnf::code_size_le`), avoiding `Shape` walk.
fn code_size_le_raw(root: Ref<'_>, max: u64) -> bool {
    let mut n: u64 = 0;
    let mut stack: smallvec::SmallVec<[Ref<'_>; 16]> = smallvec::SmallVec::new();
    let mut cur = root;
    loop {
        match cur.tag() {
            // Let(decl, k), Oset(.., k), Uset(.., k), Sset(.., k), SetTag(.., k), Inc(.., k), Dec(.., k), Del(.., k)
            0 => {
                n += 1;
                if n > max { return false; }
                cur = cur.field(1);
                continue;
            }
            // Fun(decl, k) | Jp(decl, k): `decl.value` is field 4 of LcnfFunDecl
            1 | 2 => {
                n += 1;
                if n > max { return false; }
                stack.push(cur.field(1));
                cur = cur.field(0).field(4);
                continue;
            }
            // Jmp(fv, args)
            3 => {
                n += 1;
                if n > max { return false; }
            }
            // Cases(cases): `cases.alts` is field 3 of LcnfCases
            4 => {
                n += 1;
                if n > max { return false; }
                let alts = cur.field(0).field(3);
                for i in 0..alts.array_size() {
                    let alt = alts.array_get(i);
                    let k = match alt.tag() {
                        0 => alt.field(2), // Alt.alt(ctor, params, code)
                        1 => alt.field(1), // Alt.ctorAlt(info, code)
                        _ => alt.field(0), // Alt.default(code)
                    };
                    stack.push(k);
                }
            }
            // Return | Unreach
            5 | 6 => {}
            // Impure Oset(3)/Uset(3)/Sset(5)/SetTag(2)/Inc(2)/Dec(3)/Del(1)
            7 | 8 => {
                n += 1;
                if n > max { return false; }
                cur = cur.field(3);
                continue;
            }
            9 => {
                n += 1;
                if n > max { return false; }
                cur = cur.field(5);
                continue;
            }
            10 | 11 => {
                n += 1;
                if n > max { return false; }
                cur = cur.field(2);
                continue;
            }
            12 => {
                n += 1;
                if n > max { return false; }
                cur = cur.field(3);
                continue;
            }
            13 => {
                n += 1;
                if n > max { return false; }
                cur = cur.field(1);
                continue;
            }
            _ => return false,
        }
        let Some(next) = stack.pop() else { return true; };
        cur = next;
    }
}

/// Raw pre-filter for `inline_candidate`: returns `Ok(None)` if extension lookup cannot answer,
/// `Ok(Some(InlineDeclLookup::Never))` if the decl is missing, extern, or non-`inlineIfReduce` recursive,
/// `Ok(Some(InlineDeclLookup::NotInlineNormal))` if rejected as non-inlinable when `!must_inline`
/// (avoiding a full `LcnfDecl` `Shape` walk on large non-inlinable callees), or `Ok(Some(InlineDeclLookup::Code(decl)))`.
pub(in crate::elab::lean_meta) fn lookup_decl_for_inline_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
    phase: u8,
    small_threshold: u64,
    must_inline: bool,
) -> R<Option<InlineDeclLookup>> {
    let ext = if phase == 0 {
        cached_ext(rt, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt")?
    } else {
        cached_ext(rt, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt")?
    };
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), false, false)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(InlineDeclLookup::Never));
    }
    let decl = opt_ref.field(0);
    let val = decl.field(1);
    if val.is_scalar() || val.tag() != 0 {
        return Ok(Some(InlineDeclLookup::Never));
    }
    let inline_attr = decl.field(2);
    let attr_tag = if inline_attr.is_scalar() {
        None
    } else if inline_attr.field(0).is_scalar() {
        Some(inline_attr.field(0).unbox())
    } else {
        None
    };
    let is_if_reduce = attr_tag == Some(3);
    let recursive = decl.scalar_field::<bool>(3, 0);
    if !is_if_reduce && recursive {
        return Ok(Some(InlineDeclLookup::Never));
    }
    if !must_inline {
        let attr_or_small = match attr_tag {
            Some(0 | 3 | 4) => true,
            Some(1) => false,
            _ => code_size_le_raw(val.field(0), small_threshold),
        };
        if !attr_or_small {
            return Ok(Some(InlineDeclLookup::NotInlineNormal));
        }
    }
    let typed = decl.to_owned().downcast::<lean::LcnfDecl>().map_err(Trap)?;
    Ok(Some(InlineDeclLookup::Code(typed)))
}

/// Resolve `(folders, builtin_only)` for `Lean.Compiler.LCNF.Decl.simp`, caching `folderExt`,
/// `builtinFolders`, and the per-env result without walking `SMap`'s `Shape` when the state
/// shares `builtinFolders`'s underlying maps.
pub(in crate::elab::lean_meta) fn lookup_simp_folders_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
) -> R<Option<(Obj<lean::SMap<lean::Name, Any>>, bool)>> {
    if let Some(cached) = rt.host.exts.compiler_entries.simp_folders_cache_get() {
        return Ok(Some(cached));
    }
    let folder_ext = cached_ext(
        rt,
        |e| &mut e.folder_ext,
        "Lean.Compiler.LCNF.Simp.ConstantFold.folderExt",
    )?;
    let folder_state = persistent_state_default_in(rt, folder_ext, checked_env)?;
    let fs = folder_state.borrow();
    if fs.is_scalar() || fs.tag() != 0 || fs.num_objs() < 2 {
        return Ok(None);
    }
    let builtin_opt = if let Some(bf) = rt.host.exts.compiler_entries.builtin_folders {
        Some(bf)
    } else if let Some(f) = rt.find_str("Lean.Compiler.LCNF.Simp.ConstantFold.builtinFolders") {
        let bf_obj = rt.call_values(f, Vec::new())?;
        if let Ok(typed) = bf_obj.downcast::<lean::SMap<lean::Name, Any>>() {
            let p = typed.persist();
            rt.host.exts.compiler_entries.builtin_folders = Some(p);
            Some(p)
        } else {
            None
        }
    } else {
        None
    };
    let raw_folders = fs.field(1);
    let (folders, builtin_only) = if let Some(bf) = builtin_opt
        && !raw_folders.is_scalar()
        && raw_folders.tag() == 0
        && raw_folders.num_objs() == 2
        && let Some(&stage1_byte) = raw_folders.scalars().first()
        && raw_folders.field(0).same(bf.field1().erase())
        && raw_folders.field(1).same(bf.field2().erase())
    {
        let stage1 = stage1_byte != 0;
        let folders = if stage1 == bf.field0() {
            bf.to_owned()
        } else {
            Obj::<lean::SMap<lean::Name, Any>>::new(
                stage1,
                bf.field1().to_owned(),
                bf.field2().to_owned(),
            )
        };
        (folders, true)
    } else {
        let Ok(pair) = folder_state
            .borrow()
            .downcast::<lean_rt::view::Prod<lean_rt::view::List<Any>, lean::SMap<lean::Name, Any>>>()
        else {
            return Ok(None);
        };
        (pair.snd().to_owned(), false)
    };
    rt.host
        .exts
        .compiler_entries
        .simp_folders_cache_set(folders.clone(), builtin_only);
    Ok(Some((folders, builtin_only)))
}

pub(in crate::elab::lean_meta) fn lookup_ir_decl_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Obj<lean_rt::view::Opt<lean::IrDecl>>>> {
    let ext = cached_ext(rt, |e| &mut e.ir_decl_map_ext, "Lean.IR.declMapExt")?;
    match lookup_ext(rt, env, ext, name.erase(), true, true)? {
        Some(o) => Ok(Some(o.downcast().map_err(Trap)?)),
        None => Ok(None),
    }
}

/// Read only `decl.params.size` from `Lean.IR.declMapExt` without running a `Shape` walk over `IrDecl`.
/// Returns `Ok(None)` if native extension lookup cannot answer, `Ok(Some(None))` if missing, `Ok(Some(Some(arity)))` if present.
pub(in crate::elab::lean_meta) fn lookup_ir_decl_arity_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Option<usize>>> {
    let ext = cached_ext(rt, |e| &mut e.ir_decl_map_ext, "Lean.IR.declMapExt")?;
    let Some(opt) = lookup_ext(rt, env, ext, name.erase(), true, true)? else {
        return Ok(None);
    };
    let opt_ref = opt.borrow();
    if opt_ref.is_scalar() {
        return Ok(Some(None));
    }
    Ok(Some(Some(opt_ref.field(0).field(1).array_size())))
}

pub(in crate::elab::lean_meta) fn lookup_spec_entry_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<Obj<lean_rt::view::Opt<lean::LcnfSpecEntry>>>> {
    let ext = cached_ext(rt, |e| &mut e.spec_ext, "Lean.Compiler.LCNF.specExtension")?;
    match lookup_ext(rt, env, ext, name.erase(), true, true)? {
        Some(o) => Ok(Some(o.downcast().map_err(Trap)?)),
        None => Ok(None),
    }
}

/// Look up `key` in `Lean.Compiler.LCNF.Specialize.specCacheExt` (`SMap Expr Name`) without crossing
/// into Lean IR or walking the whole map. Returns:
/// - `Ok(None)` if native extension lookup cannot answer (caller should fall back to Lean `findSpecCache?`),
/// - `Ok(Some(None))` on cache miss,
/// - `Ok(Some(Some(decl_name)))` on cache hit.
pub(in crate::elab::lean_meta) fn lookup_spec_cache_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    key: Ref<'_, lean::Expr>,
) -> R<Option<Option<Obj<lean::Name>>>> {
    let ext = match rt.host.exts.compiler_entries.spec_cache_ext {
        Some(e) => e,
        None => {
            let Some(f) = rt
                .find_str("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt")
                .or_else(|| rt.find_str("Lean.Compiler.LCNF.Specialize.specCacheExt"))
            else {
                return Ok(None);
            };
            let p = rt.call_values(f, Vec::new())?.persist();
            rt.host.exts.compiler_entries.spec_cache_ext = Some(p);
            p
        }
    };
    let checked_env = Env::resolve(rt, env)?;
    let async_mode = ext.field(0).field(2);
    let reported = !async_mode.is_scalar() && !async_consts::reports_no_states(checked_env);
    let unrecorded = checked_env.is_recording_deps() && env_ext_unrecorded_disallowed(ext.field(0), false);
    if reported || unrecorded || lean_states(checked_env.exts()) {
        return Ok(None);
    }
    let smap_obj = simple_state_of(rt, ext, checked_env, async_mode)?;
    let key_hash = crate::elab::lean_meta::handles::expr_data(rt, key.erase())? & 0xffff_ffff;
    let sr = smap_obj.borrow();
    let stage1 = sr.scalar_field::<u8>(2, 0) != 0;

    let mut eq_key = |rt: &mut Rt<H<C>>, cand: Ref<'_>| -> R<bool> {
        if cand.same(key.erase()) {
            return Ok(true);
        }
        let ch = crate::elab::lean_meta::handles::expr_data(rt, cand)? & 0xffff_ffff;
        if ch != key_hash {
            return Ok(false);
        }
        let cand_e: Ref<'_, lean::Expr> = cand.downcast().map_err(Trap)?;
        crate::elab::lean_meta::terms::expr_eq(rt, cand_e, key, false)
    };

    // In stage 2 (`!stage1`), `SMap.find?` checks `map₂` (`PHashMap`) before `map₁` (`Std.HashMap`).
    if !stage1 {
        let mut node = sr.field(1);
        let mut h = key_hash;
        loop {
            match node.obj_tag() {
                0 => {
                    let entries = node.field(0);
                    let entry = entries.array_get((h & 31) as usize);
                    if entry.is_scalar() {
                        break;
                    }
                    match entry.obj_tag() {
                        0 => {
                            if eq_key(rt, entry.field(0))? {
                                let name: Obj<lean::Name> =
                                    entry.field(1).to_owned().downcast().map_err(Trap)?;
                                return Ok(Some(Some(name)));
                            }
                            break;
                        }
                        1 => {
                            node = entry.field(0);
                            h >>= 5;
                        }
                        _ => break,
                    }
                }
                1 => {
                    let ks = node.field(0);
                    let vs = node.field(1);
                    let n = ks.array_size();
                    for i in 0..n {
                        if eq_key(rt, ks.array_get(i))? {
                            let name: Obj<lean::Name> =
                                vs.array_get(i).to_owned().downcast().map_err(Trap)?;
                            return Ok(Some(Some(name)));
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
    }

    // Check `map₁` (`Std.HashMap.Raw`).
    let map1 = sr.field(0);
    let size = map1.field(0);
    if !(size.is_scalar() && size.unbox() == 0) {
        let buckets = map1.field(1);
        let cap = buckets.array_size();
        if cap == 0 || !cap.is_power_of_two() {
            return Ok(None);
        }
        let fold = key_hash ^ (key_hash >> 32);
        let idx = ((fold ^ (fold >> 16)) as usize) & (cap - 1);
        let mut list = buckets.array_get(idx);
        while !list.is_scalar() {
            if eq_key(rt, list.field(0))? {
                let name: Obj<lean::Name> =
                    list.field(1).to_owned().downcast().map_err(Trap)?;
                return Ok(Some(Some(name)));
            }
            list = list.field(2);
        }
    }

    Ok(Some(None))
}

lean_rt::prim! {
    fn lcnf_get_spec_entry_core[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetSpecEntryCore => (env, name) -> Obj<lean_rt::view::Opt<lean::LcnfSpecEntry>> {
        if let Some(opt) = lookup_spec_entry_in_env(rt, env.borrow(), name.borrow())? {
            return Ok(opt);
        }
        rt.fallback_fn((env, name))
    }
}

fn lookup_core_ext<C: Core, T: lean_rt::verified::Shape>(
    rt: &mut Rt<H<C>>,
    name: Ref<'_, lean::Name>,
    core_st: Ref<'_, lean_rt::view::StRef<lean::CoreState>>,
    slot: fn(&mut Entries) -> &mut Option<Ref<'static>>,
    ext_name: &str,
    sig: bool,
) -> R<Option<Obj<lean_rt::view::Opt<T>>>> {
    let ext = cached_ext(rt, slot, ext_name)?;
    let env = core_st.with_value(rt, |st| st.env().to_owned());
    match lookup_ext(rt, env.borrow(), ext, name.erase(), sig, false)? {
        Some(o) => Ok(Some(o.downcast().map_err(Trap)?)),
        None => Ok(None),
    }
}

lean_rt::prim! {
    fn get_base_decl[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetBaseDecl => (name, core_ctx, core_st, w) -> Obj<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>> {
        if let Some(opt) = lookup_core_ext::<C, lean::LcnfDecl>(rt, name.borrow(), core_st, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt", false)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>>::ok(opt));
        }
        rt.fallback_fn((name, core_ctx, core_st, w))
    }
}
lean_rt::prim! {
    fn get_base_decl_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetBaseDeclRedArg => (name, core_st, w) -> Obj<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>> {
        if let Some(opt) = lookup_core_ext::<C, lean::LcnfDecl>(rt, name.borrow(), core_st, |e| &mut e.base_ext, "Lean.Compiler.LCNF.baseExt", false)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>>::ok(opt));
        }
        rt.fallback_fn((name, core_st, w))
    }
}
lean_rt::prim! {
    fn get_mono_decl[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetMonoDecl => (name, core_ctx, core_st, w) -> Obj<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>> {
        if let Some(opt) = lookup_core_ext::<C, lean::LcnfDecl>(rt, name.borrow(), core_st, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt", false)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>>::ok(opt));
        }
        rt.fallback_fn((name, core_ctx, core_st, w))
    }
}
lean_rt::prim! {
    fn get_mono_decl_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetMonoDeclRedArg => (name, core_st, w) -> Obj<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>> {
        if let Some(opt) = lookup_core_ext::<C, lean::LcnfDecl>(rt, name.borrow(), core_st, |e| &mut e.mono_ext, "Lean.Compiler.LCNF.monoExt", false)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfDecl>>>::ok(opt));
        }
        rt.fallback_fn((name, core_st, w))
    }
}
lean_rt::prim! {
    fn get_impure_sig[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetImpureSig => (name, core_ctx, core_st, w) -> Obj<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfSignature>>> {
        if let Some(opt) = lookup_core_ext::<C, lean::LcnfSignature>(rt, name.borrow(), core_st, |e| &mut e.impure_sig_ext, "Lean.Compiler.LCNF.impureSigExt", true)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfSignature>>>::ok(opt));
        }
        rt.fallback_fn((name, core_ctx, core_st, w))
    }
}
lean_rt::prim! {
    fn get_impure_sig_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetImpureSigRedArg => (name, core_st, w) -> Obj<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfSignature>>> {
        if let Some(opt) = lookup_core_ext::<C, lean::LcnfSignature>(rt, name.borrow(), core_st, |e| &mut e.impure_sig_ext, "Lean.Compiler.LCNF.impureSigExt", true)? {
            return Ok(Obj::<lean::EstOut<Any, Any, lean_rt::view::Opt<lean::LcnfSignature>>>::ok(opt));
        }
        rt.fallback_fn((name, core_st, w))
    }
}
lean_rt::prim! {
    fn ir_find_env_decl[C: Core](rt: H<C>) for lean_rt::overrides::IrFindEnvDecl => (env, name) -> Obj<lean_rt::view::Opt<lean::IrDecl>> {
        let ext = cached_ext(rt, |e| &mut e.ir_decl_map_ext, "Lean.IR.declMapExt")?;
        if let Some(o) = lookup_ext(rt, env.borrow(), ext, name.borrow().erase(), true, true)? {
            return Ok(o.downcast().map_err(Trap)?);
        }
        rt.fallback_fn((env, name))
    }
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use lean_rt::typed::Value;

    #[test]
    fn compiler_memo_shares_equal_names_and_checks_hash_collisions() {
        let name = || lean_rt::name::mk_str(Obj::<lean::Name>::anonymous_impl(), "decl");
        let (a, b) = (name(), name());
        assert!(!a.borrow().same(b.borrow()));
        let collision = Obj::<lean::Name>::str_impl(a.borrow().hash(), Obj::<lean::Name>::anonymous_impl(),
            Obj::<lean_rt::view::Str>::string_of("other"));
        let (a, b, collision) = (a.borrow().erase(), b.borrow().erase(), collision.borrow().erase());
        let mut memo = CompilerMemo::default();
        let entry = State::from(some_obj(a.to_owned()));
        memo.insert(a, 2, Some(entry.clone()));
        assert!(memo.get(b, 2).flatten() == Some(&entry));
        assert!(memo.get(b, 3).is_none());
        assert_eq!(CompilerMemo::slot(a, 2), CompilerMemo::slot(collision, 2));
        assert!(memo.get(collision, 2).is_none());
        memo.insert(collision, 2, None);
        assert!(matches!(memo.get(collision, 2), Some(None)));
        assert!(memo.get(a, 2).is_none());
        memo.clear();
        assert!(memo.get(collision, 2).is_none());
    }

    #[test]
    fn find_sorted_matches_name_quick_cmp_for_sig_and_decl_entries() {
        let mk_name = |parts: &[&str]| -> Obj {
            let mut n = Obj::<lean::Name>::anonymous_impl();
            for &p in parts {
                n = lean_rt::name::mk_str(n, p);
            }
            n.erase()
        };
        let mut names: Vec<(usize, Obj)> = (0..40)
            .map(|i| (i, mk_name(&["Test", "Mod", &format!("decl_{i:02}")])))
            .collect();
        // Also include synthetic hash collisions with identical stored hashes to exercise `quick_cmp_same_hash`.
        let anon = Obj::<lean::Name>::anonymous_impl();
        let collide_base = lean_rt::name::mk_str(lean_rt::name::mk_num(anon.clone(), 5), "x");
        let h = collide_base.borrow().hash();
        let c1 = Obj::<lean::Name>::str_impl(h, lean_rt::name::mk_num(anon.clone(), 6), Obj::<lean_rt::view::Str>::string_of("x")).erase();
        let c2 = Obj::<lean::Name>::str_impl(h, lean_rt::name::mk_num(anon.clone(), 5), Obj::<lean_rt::view::Str>::string_of("y")).erase();
        names.push((40, collide_base.erase()));
        names.push((41, c1));
        names.push((42, c2));
        names.sort_by(|a, b| lean_rt::name::name_quick_cmp(a.1.borrow(), b.1.borrow()));

        // Both signature entries `(name, payload)` and decl entries `((name, payload), body)`.
        for signature in [true, false] {
            for count in [0usize, 1, 5, 8, 9, names.len()] {
                let slice = &names[..count];
                let arr = Obj::array(slice.iter().map(|&(id, ref n)| {
                    let sig = Obj::ctor(0, [n.clone(), Obj::scalar(id)], 0);
                    if signature { sig } else { Obj::ctor(0, [sig, Obj::scalar(id + 100)], 0) }
                }));
                for &(id, ref n) in slice {
                    let found = Entries::find_sorted(arr.borrow(), n.borrow(), signature)
                        .unwrap_or_else(|| panic!("missing id={id} count={count} sig={signature}"));
                    let got_sig = if signature { found.borrow() } else { found.borrow().field(0) };
                    assert_eq!(got_sig.field(1).unbox(), id);
                }
                for absent in ["absent_a", "decl_99", "zzz"] {
                    let miss = mk_name(&["Test", "Mod", absent]);
                    assert!(
                        Entries::find_sorted(arr.borrow(), miss.borrow(), signature).is_none(),
                        "unexpected hit for {absent} count={count} sig={signature}"
                    );
                }
            }
        }
    }

    #[test]
    fn simp_entries_cache_upgrade_and_invalidation() {
        let mut entries = Entries::default();
        let env_k1: SimpEnvCacheKey = (Name(1), 1, 0, 1, 0, false, false);
        let env_k2: SimpEnvCacheKey = (Name(1), 1, 0, 2, 0, false, false);
        let decl_k1: SimpDeclCacheKey = (env_k1, 0, 1);

        entries.simp_decl_cache_reset(decl_k1, None);
        entries.simp_env_cache_reset(env_k1, None);

        let n_big = Obj::<lean::Name>::of_str("BigDef");
        let n_imp = Obj::<lean::Name>::of_str("ImpTarget");

        // Negative cache `NotInlineNormal` can later be upgraded to `None` or `Code` (in-place replace).
        entries.simp_decl_cache_insert(n_big.clone(), SimpDeclCacheEntry::NotInlineNormal);
        assert!(matches!(
            entries.simp_decl_cache_get(n_big.borrow()),
            Some(SimpDeclCacheEntry::NotInlineNormal)
        ));
        entries.simp_decl_cache_insert(n_big.clone(), SimpDeclCacheEntry::None);
        assert!(matches!(
            entries.simp_decl_cache_get(n_big.borrow()),
            Some(SimpDeclCacheEntry::None)
        ));

        // `impl_by_cache` stores both `None` and `Some(target)` and clears on env key reset.
        entries.impl_by_cache_insert(n_big.clone(), Some(n_imp.clone()));
        assert!(entries
            .impl_by_cache_get(n_big.borrow())
            .flatten()
            .is_some_and(|x| lean_rt::name::eq(x.borrow(), n_imp.borrow())));
        let n_plain = Obj::<lean::Name>::of_str("PlainDef");
        entries.impl_by_cache_insert(n_plain.clone(), None);
        assert!(matches!(entries.impl_by_cache_get(n_plain.borrow()), Some(None)));

        // Switching env key invalidates `impl_by_cache` and `simp_folders_cache`, but keeps `simp_decl_cache`
        // until its own reset.
        assert!(entries.simp_env_cache_matches(env_k1).is_some());
        assert!(entries.simp_env_cache_matches(env_k2).is_none());
        entries.simp_env_cache_reset(env_k2, None);
        assert!(entries.impl_by_cache_get(n_big.borrow()).is_none());
        assert!(entries.impl_by_cache_get(n_plain.borrow()).is_none());
        assert!(entries.simp_folders_cache_get().is_none());

        // `clear_module_cache` drops all keys and entries.
        entries.clear_module_cache();
        assert!(entries.simp_decl_cache_matches(decl_k1).is_none());
        assert!(entries.simp_env_cache_matches(env_k2).is_none());
        assert!(entries.simp_decl_cache_get(n_big.borrow()).is_none());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn a_second_runtime_uses_the_same_imports_and_extension_indices() {
        use std::thread::Builder;

        Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            type Layer = super::super::super::Meta<Native>;

            use crate::elab::{Elab, command_worker::CommandWorker, lean_meta};
            use crate::env::{Env, Store};
            use crate::info::Info;
            let fresh = || Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            lean_meta::set_imports(&["Batteries".into()]);
            let mut owner = fresh();
            let runtime = lean_meta::CommandRuntime::capture(&mut owner).unwrap();
            let mut main = Layer::enter(&mut owner).unwrap();
            let expected = extension_names(&mut main.rt).unwrap();
            let registry = lean_rt::calls::pexts_ref(&mut main.rt).unwrap().borrow().addr();
            let ignore = "Batteries.Linter.UnreachableTactic.ignoreTacticKindsRef";
            let ignore_fn = main.rt.find_str(ignore).unwrap();
            let ignore_ref = main.rt.call_values(ignore_fn, Vec::new()).unwrap();
            let ignore_ref_addr = ignore_ref.borrow().addr();
            let ignore_value = ignore_ref.borrow().as_any_ref().expect("ST.Ref").get_owned().borrow().addr();
            assert!(!expected.is_empty());
            let modules = main.rt.host.im.modules().as_ptr() as usize;
            let worker = CommandWorker::start_native(runtime, fresh).unwrap();
            let (started, running) = std::sync::mpsc::channel();
            let (finish, release) = std::sync::mpsc::channel();
            let (send, task) = lean_rt::tasks::background_task(&mut main.rt, move |_, actual: R<FxHashMap<usize, String>>| {
                let actual = actual?;
                assert_eq!(actual, expected);
                Ok(Obj::scalar(actual.len()))
            }).unwrap();
            let job = worker.submit(move |reader| {
                let mut layer = Layer::enter(reader).unwrap();
                let rt = &mut layer.rt;
                assert_eq!(rt.host.im.modules().as_ptr() as usize, modules);
                assert_eq!(lean_rt::calls::pexts_ref(rt).unwrap().borrow().addr(), registry);
                let ignore_fn = rt.find_str(ignore).unwrap();
                let worker_ref = rt.call_values(ignore_fn, Vec::new()).unwrap();
                assert_eq!(worker_ref.borrow().addr(), ignore_ref_addr);
                assert_eq!(worker_ref.borrow().as_any_ref().expect("ST.Ref").get_owned().borrow().addr(), ignore_value);
                started.send(()).unwrap();
                release.recv().unwrap();
                send.finish(extension_names(rt));
            }).unwrap();
            running.recv_timeout(std::time::Duration::from_secs(30)).unwrap();
            finish.send(()).unwrap();
            let get = main.rt.find_str("Task.get").unwrap();
            let count = main.rt.call_values(get, vec![Value::Obj(Obj::scalar(0)), Value::Obj(task)]).unwrap();
            assert!(!count.borrow().same(Ref::scalar(0)));
            job.wait().unwrap();
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn never_extract_matches_lean_for_internal_prefixes_and_local_tags() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = environment(rt, Name::ANON).unwrap().into_obj();
                let attribute = lean_rt::calls::never_extract_attr(rt).unwrap();
                let ext = attribute.borrow().field(1).field(0);
                let exts_ref = super::Env::of(env.borrow()).unwrap().exts();
                let s = state(rt, ext, exts_version(exts_ref).unwrap()).unwrap();
                let tagged = Obj::<lean::Name>::of_str("NeverExtractFixture.tagged").erase();
                let insert = super::super::super::fun(rt, "Lean.NameSet.insert");
                let set = rt.call_values(insert, vec![Value::Obj(s.ref_handle().field(1).to_owned()), Value::Obj(tagged)]).unwrap();
                let next = Obj::ctor(0, [s.ref_handle().field(0).to_owned(), set], 0);
                let version = set_version(rt, exts_ref, ext, next).unwrap();
                let mut kernel = env.borrow().field(0).field(0).copy_ctor();
                kernel.set(3, version);
                let checked = Obj::completed_task(kernel.clone(), rt.tasks.owner_id());
                let mut base = env.borrow().field(0).copy_ctor();
                base.set(0, kernel);
                let mut branch = env.borrow().copy_ctor();
                branch.set(0, base);
                branch.set(2, checked);
                let visit = super::super::super::fun(rt, "_private.Lean.Compiler.NeverExtractAttr.0.Lean.hasNeverExtractAttribute.visit");
                for (text, inherits) in [
                    ("NeverExtractFixture.tagged", true),
                    ("NeverExtractFixture.tagged._aux", true),
                    ("NeverExtractFixture.tagged._aux.child.17", true),
                    ("NeverExtractFixture.tagged.child", false),
                    ("NeverExtractFixture.tagged.child._aux", false),
                    ("NeverExtractFixture._private.tagged._aux", false),
                    ("_private.NeverExtractFixture.tagged", false),
                    ("NeverExtractFixture", false),
                    ("", false),
                ] {
                    let name = Obj::<lean::Name>::of_str(text).erase();
                    for (env, tagged) in [&env, &branch].into_iter().zip([false, true]) {
                        let expected = rt.call_ir_values_scalar(visit, vec![Value::Obj(env.clone()), Value::Obj(name.clone())]).unwrap();
                        let actual = has_never_extract(rt, env.borrow(), name.borrow()).unwrap() as u64;
                        assert_eq!(actual, expected, "{text}");
                        assert_eq!(actual != 0, tagged && inherits, "{text}");
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn compiled_lookups_match_lean_imported_local_and_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = environment(rt, Name::ANON).unwrap().into_obj();
                let sources = imported(rt, Name::ANON).unwrap().srcs.clone();
                for (ext_name, sig) in [("baseExt", false), ("monoExt", false), ("impureSigExt", true)] {
                    let init = super::super::super::fun(rt, &format!("Lean.Compiler.LCNF.{ext_name}"));
                    let ext = rt.call_values(init, Vec::new()).unwrap();
                    let envext = ext.borrow().field(0);
                    let exts_ref = super::Env::of(env.borrow()).unwrap().exts();
                    let exported = state(rt, envext, exts_version(exts_ref).unwrap()).unwrap();
                    // Each import's IR and exported entries as the lookups read them (the states of these extensions
                    // hold no imported entries in a file build).
                    let module = rt.elab().module;
                    let mut names: Vec<(Obj, Option<Obj>)> = Vec::new();
                    for (i, (src, _)) in sources.iter().enumerate() {
                        let Src::Image(image) = src else { continue };
                        let Some((ir_entries, exported_entries)) = single_module_imported_entries(rt, module, envext, i).unwrap() else { continue };
                        for entries in [ir_entries, exported_entries].into_iter().flatten() {
                            let sz = entries.array_size();
                            if sz == 0 { continue; }
                            for idx in [0, sz / 2, sz - 1] {
                                let entry = entries.array_get(idx);
                                let signature = if sig { entry } else { entry.field(0) };
                                let name = signature.field(0);
                                rt.host.exts.extra_owners.insert(NameKey::from_any(name), *image as usize);
                                names.push((name.to_owned(), Some(entry.to_owned())));
                            }
                        }
                        if names.len() >= 120 { break; }
                    }
                    assert!(!names.is_empty(), "{ext_name}");
                    let local = Obj::<lean::Name>::of_str("CompilerLookup.local").erase();
                    let absent = Obj::<lean::Name>::of_str("CompilerLookup.absent").erase();
                    names.extend([(local.clone(), None), (absent, None)]);
                    let f = super::super::super::fun(rt, if sig { "Lean.Compiler.LCNF.getSigCore?._redArg" }
                        else { "Lean.Compiler.LCNF.getDeclCore?._redArg" });
                    let check = |rt: &mut Rt<H<Native>>, env: &Obj, name: &Obj| {
                        let args = || vec![Value::Obj(env.clone()), Value::Obj(ext.clone()), Value::Obj(name.clone())];
                        let expected = rt.call_ir_values(f, args()).unwrap();
                        let actual = rt.call_values(f, args()).unwrap();
                        assert_eq!(actual.borrow().is_scalar(), expected.borrow().is_scalar(), "{ext_name}: {}", name_text(name.borrow()));
                        if !actual.borrow().is_scalar() { assert!(actual.borrow().field(0).same(expected.borrow().field(0))); }
                    };
                    for (name, _) in &names { check(rt, &env, name); }
                    // A successful imported lookup does not need the checked task to be resolved.
                    let pending = lean_rt::tasks::new_promise(rt);
                    let mut with_pending = env.borrow().copy_ctor();
                    with_pending.set(2, pending.borrow().task().to_owned());
                    let ready = rt.call_values(f, vec![Value::Obj(with_pending), Value::Obj(ext.clone()), Value::Obj(names[0].0.clone())]).unwrap();
                    assert!(!ready.borrow().is_scalar());
                    assert!(!pending.borrow().is_resolved());
                    // Add a local entry into a new environment branch; the original stays absent.
                    let entry = names[0].1.clone().unwrap();
                    // The payload is a PHashMap. Build the local binding directly using Lean's insertion.
                    let local_state = exported.ref_handle().field(1).to_owned().downcast::<lean::PersistentHashMap<Any, Any>>().unwrap();
                    struct Names;
                    impl super::super::super::phm::Keys<Any> for Names {
                        type Error = lean_rt::interp::Trap;
                        fn hash(&mut self, n: Ref) -> R<u64> { Ok(lean_rt::name::hash(n.downcast().map_err(Trap)?)) }
                        fn equal(&mut self, a: Ref, b: Ref) -> R<bool> {
                            Ok(lean_rt::name::eq(a.downcast().map_err(Trap)?, b.downcast().map_err(Trap)?))
                        }
                    }
                    let local_hash = lean_rt::name::hash(local.borrow().downcast::<lean::Name>().unwrap());
                    let map = super::super::super::phm::phm_insert::<Any, Any, _>(&mut Names, local_state, local_hash, 1, local.clone(), entry).unwrap().erase();
                    let next = Obj::ctor(0, [exported.ref_handle().field(0).to_owned(), map], 0);
                    let version = set_version(rt, exts_ref, envext, next).unwrap();
                    let mut kernel = env.borrow().field(0).field(0).copy_ctor();
                    kernel.set(3, version);
                    let checked = Obj::completed_task(kernel.clone(), rt.tasks.owner_id());
                    let mut base = env.borrow().field(0).copy_ctor();
                    base.set(0, kernel);
                    let mut branch = env.borrow().copy_ctor();
                    branch.set(0, base);
                    branch.set(2, checked);
                    check(rt, &branch, &local);
                    check(rt, &env, &local);
                    let present = rt.call_values(f, vec![Value::Obj(branch.clone()), Value::Obj(ext.clone()), Value::Obj(local.clone())]).unwrap();
                    assert!(!present.borrow().is_scalar());
                    // Live environment branches keep their states when the importing module releases its
                    // lookup caches. Rebuilding those tables preserves imported and branch-local entries.
                    rt.host.exts.imported_states.clear();
                    rt.host.exts.ir_states.clear();
                    for (name, _) in &names { check(rt, &env, name); }
                    check(rt, &branch, &local);
                    let present = rt.call_values(f, vec![Value::Obj(branch), Value::Obj(ext), Value::Obj(local)]).unwrap();
                    assert!(!present.borrow().is_scalar());
                }
            });
        }).unwrap().join().unwrap();
    }
}

fn declaration<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { lookup(rt, a, false) }
fn signature<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { lookup(rt, a, true) }

lean_rt::prim! {
    /// `hasNeverExtractAttribute (env) (n)`, and its `visit`.
    fn never_extract[C: Core](rt: H<C>, env: Obj, name: Obj) -> bool {
        has_never_extract(rt, env.borrow(), name.borrow())
    }
}

/// `hasNeverExtractAttribute` of `env` and `name` (both borrowed) checks the name, then its prefixes while the name
/// is internal. The first internal component bounds that walk, including its parent as the last candidate.
pub(in crate::elab::lean_meta) fn has_never_extract<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, mut name: Ref<'_>) -> R<bool> {
    let mut stop = name;
    let mut prefix = name;
    while !prefix.is_scalar() {
        let parent = prefix.field(0);
        if prefix.tag() == 1 && prefix.field(1).bytes().first() == Some(&b'_') { stop = parent; }
        prefix = parent;
    }
    let attribute = lean_rt::calls::never_extract_attr(rt)?;
    loop {
        let n = name.downcast::<lean::Name>().map_err(Trap)?.to_owned();
        if lean_rt::calls::has_tag(rt, attribute.borrow(), env.to_owned(), n)? { return Ok(true); }
        if name.same(stop) { return Ok(false); }
        name = name.field(0);
    }
}

/// The optional result preserves Lean's original per-step tracing when requested.
fn run_worklist<C: Core>(rt: &mut Rt<H<C>>, args: &[u64], entry: &str) -> R<u64> {
    let f = super::super::fun(rt, entry);
    let values: Vec<lean_rt::typed::Value> = args.iter().enumerate().map(|(i, &w)| match rt.object_arg(args, i) {
        Some(o) => lean_rt::typed::Value::Obj(o.to_owned()),
        None => lean_rt::typed::Value::Scalar(w),
    }).collect();
    let out = rt.call_values(f, values)?;
    if out.borrow().tag() != 0 { return Ok(out.into_raw() as u64); }
    let result = out.borrow().field(0);
    if result.is_scalar() { return rt.fallback(args); }
    let value = result.field(0).to_owned();
    Ok(Obj::ctor(0, [value], 0).into_raw() as u64)
}

fn branch_worklist<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    run_worklist(rt, args, "Leap.solveBranchAssignments")
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Compiler.LCNF.UnreachableBranches.inferMain", branch_worklist, Own::Borrow);
    rt.over_typed("Lean.hasNeverExtractAttribute", never_extract::<C>());
    rt.over_typed("_private.Lean.Compiler.NeverExtractAttr.0.Lean.hasNeverExtractAttribute.visit", never_extract::<C>());
    // `declaration` and `signature` serve the full and the reduced arity.
    for (name, f) in [("Lean.Compiler.LCNF.getDeclCore?", declaration as Prim<H<C>>),
        ("Lean.Compiler.LCNF.getSigCore?", signature)] {
        rt.over(name, f, Own::Borrow);
        rt.over(&format!("{name}._redArg"), f, Own::Borrow);
    }
    rt.over_sig(get_base_decl::<C>());
    rt.over_sig(get_base_decl_red_arg::<C>());
    rt.over_sig(get_mono_decl::<C>());
    rt.over_sig(get_mono_decl_red_arg::<C>());
    rt.over_sig(get_impure_sig::<C>());
    rt.over_sig(get_impure_sig_red_arg::<C>());
    rt.over_sig(ir_find_env_decl::<C>());
    rt.over_sig(lcnf_get_spec_entry_core::<C>());
}

pub(in crate::elab::lean_meta) fn trivial_struct_ext<C: Core>(rt: &mut Rt<H<C>>) -> R<Ref<'static>> {
    cached_ext(
        rt,
        |e| &mut e.trivial_struct_ext,
        "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
    )
}

pub(in crate::elab::lean_meta) fn mono_type_ext<C: Core>(rt: &mut Rt<H<C>>) -> R<Ref<'static>> {
    cached_ext(rt, |e| &mut e.mono_type_ext, "Lean.Compiler.LCNF.monoTypeExt")
}
