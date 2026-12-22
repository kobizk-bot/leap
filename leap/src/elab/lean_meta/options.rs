//! Options at native/Lean entry points and re-entry: source scopes extend the enclosing Lean snapshot.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use crate::core::Core;
use crate::elab::Elab;
use lean_rt::interp::{Host, R, Rt};
use lean_rt::obj::*;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Str};
use lean_rt::views as lean;
use std::cell::RefCell;
use std::sync::{Arc, Mutex, atomic::{AtomicU64, Ordering}};

// Scope and caller snapshots can originate on different evaluators. Their
// order survives checkout without renumbering the enclosing lexical scopes.
static SNAPSHOTS: AtomicU64 = AtomicU64::new(0);

thread_local! {
    // Native elaboration re-enters the interpreter through its thread-local pointer. Keep this snapshot
    // outside the borrowed runtime so its installation remains observable across native calls.
    // With the count of Lean snapshots made when it was installed: a scope's snapshot made later already has it.
    static INHERITED: RefCell<Option<(Obj<lean::Options>, usize, u64)>> = const { RefCell::new(None) };
    static SMART_UNFOLDING: Obj<lean::Name> = Obj::<lean::Name>::of_str("smartUnfolding");
    static IGNORE_BORROW_ANNOTATION: Obj<lean::Name> = Obj::<lean::Name>::str(Obj::<lean::Name>::of_str("compiler"), Obj::string_of("ignoreBorrowAnnotation"));
    static CHECK_CACHE_HITS: Obj<lean::Name> = Obj::<lean::Name>::str(
        Obj::<lean::Name>::str(Obj::<lean::Name>::of_str("debug"), Obj::string_of("synthInstance")),
        Obj::string_of("checkCacheHits"),
    );
}

/// The options Lean code's snapshot installs while native work runs, with where its source scope starts.
fn inherited() -> Option<(Obj<lean::Options>, usize, u64)> {
    INHERITED.with_borrow(|i| i.clone())
}

/// `Lean.OptionFlags` bits (see `Lean.OptionFlags.ofOptions` in `Lean/CoreM.lean`).
pub(super) const OPT_FLAG_SMART_UNFOLDING: u16 = 0x080;
pub(super) const OPT_FLAG_DIAG: u16 = 0x200;
/// `OptionFlags.ofOptions {}`: bits 0..=7 default `true`; `throwOnStuckAfterApp` (0x100) and `diag` (0x200) default `false`.
pub(super) const OPT_FLAGS_DEFAULT: u16 = 0x0ff;

/// `Core.Context.optionFlags.diag`.
#[inline(always)]
pub(super) fn core_diag(core: Ref<'_, lean::CoreContext>) -> bool {
    (core.option_flags() & OPT_FLAG_DIAG) != 0
}

pub(super) fn ignore_borrow_annotation(core: Ref<'_, lean::CoreContext>) -> bool {
    IGNORE_BORROW_ANNOTATION.with(|key| bool_in(core.to_cold().options(), key.borrow(), false))
}

pub(super) fn check_cache_hits(core: Ref<'_, lean::CoreContext>) -> bool {
    CHECK_CACHE_HITS.with(|key| bool_in(core.to_cold().options(), key.borrow(), false))
}

/// `Core.Context.optionFlags.smartUnfolding`.
pub(super) fn smart_unfolding(core: Ref<'_, lean::CoreContext>) -> bool {
    (core.option_flags() & OPT_FLAG_SMART_UNFOLDING) != 0
}

pub(super) fn smart_unfolding_cached<C: Core>(_rt: &mut Rt<MetaHost<C>>, core: Ref<'_, lean::CoreContext>) -> bool {
    (core.option_flags() & OPT_FLAG_SMART_UNFOLDING) != 0
}

/// The effective value of `tactic.fun_induction.unfolding` (default `true`), respecting both
/// source/project options and enclosing Lean `set_option ... in` scopes (`INHERITED`).
pub(in crate::elab) fn fun_induction_unfolding<C: Core>(elab: &Elab<C>) -> bool {
    thread_local! {
        static KEY: Obj<lean::Name> = {
            let t = Obj::<lean::Name>::of_str("tactic");
            let f = Obj::<lean::Name>::str(t, Obj::string_of("fun_induction"));
            Obj::<lean::Name>::str(f, Obj::string_of("unfolding"))
        };
    }
    if let Some((opts, from, _)) = inherited() {
        if let Some((_, v)) = elab.command.scope.options.source().get(from..)
            .and_then(|tail| tail.iter().rev().find(|(k, _)| k == "tactic.fun_induction.unfolding"))
        {
            return v != "false";
        }
        return KEY.with(|key| bool_in(opts.borrow(), key.borrow(), true));
    }
    elab.scope_option("tactic.fun_induction.unfolding").as_deref() != Some("false")
}

/// The Lean option reader inherited by a native term and the extent of its source option scope.
#[derive(Clone)]
pub(in crate::elab) struct SavedOptions(Option<(Obj<lean::Options>, usize, u64)>);

impl std::fmt::Debug for SavedOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("SavedOptions").field(&self.0.as_ref().map(|(_, from, _)| from)).finish()
    }
}

impl SavedOptions {
    pub(in crate::elab) fn capture() -> Self {
        Self(inherited())
    }

    pub(in crate::elab) fn with<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = INHERITED.replace(self.0.clone());
        let r = f();
        INHERITED.set(outer);
        r
    }
}

/// A command scope's native settings and the immutable Lean Options they project.
#[derive(Clone, Default)]
pub struct ScopeOptions {
    entries: Arc<Vec<(String, String)>>,
    snapshot: Option<Forwarded>,
}

/// The native literal settings depend on both immutable inputs. The roots travel together
/// when this scope moves to a command worker. Each lexical scope keeps its own sequence.
#[derive(Clone)]
struct Forwarded {
    roots: Arc<Mutex<ScopeRoots>>,
    prefix: usize,
    seq: u64,
}

struct ScopeRoots {
    project: PublishedObj<lean::Options>,
    value: PublishedObj<lean::Options>,
}

/// The active Core reader, if a Lean call entered the command.
pub(in crate::elab) struct PublishedOptions(Option<(PublishedObj<lean::Options>, usize, u64)>);

fn publish<C: Core>(rt: &mut Rt<MetaHost<C>>, value: Ref<'_, lean::Options>) -> R<PublishedObj<lean::Options>> {
    let lasting = <MetaHost<C> as Host>::retain_cell_value(rt, 0, value.erase(), bx(0) as usize)?;
    let lasting = lasting.downcast::<lean::Options>().map_err(lean_rt::interp::Trap)?;
    PublishedObj::pure(lasting).map_err(lean_rt::interp::Trap)
}

impl SavedOptions {
    pub(in crate::elab) fn publish<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> R<PublishedOptions> {
        self.0.as_ref().map(|(value, from, seq)| {
            publish(rt, value.borrow()).map(|shared| (shared, *from, *seq))
        }).transpose().map(PublishedOptions)
    }
}

impl PublishedOptions {
    pub(in crate::elab) fn install(self) -> SavedOptions {
        SavedOptions(self.0.map(|(value, from, seq)| (value.into_obj(), from, seq)))
    }
}

impl std::fmt::Debug for ScopeOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.entries.fmt(f)
    }
}

impl ScopeOptions {
    /// Accept Lean's options as a new snapshot even when only the rest of the scope changed.
    /// The native literals are a projection of two immutable values, the project and the scope.
    pub(super) fn forward<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, project: Ref<lean::Options>, value: Ref<lean::Options>) -> R<()> {
        if let Some(s) = &mut self.snapshot && s.prefix == self.entries.len() {
            let roots = s.roots.lock().unwrap();
            if roots.project.acquire().borrow().same(project) && roots.value.acquire().borrow().same(value) {
                s.seq = SNAPSHOTS.fetch_add(1, Ordering::Relaxed) + 1;
                return Ok(());
            }
        }
        let entries = if value.same(project) {
            Vec::new()
        } else {
            let out = lean_rt::calls::scope_option_changes(rt, project.to_owned(), value.to_owned(), Erased)?;
            let pairs = match out.into_result() {
                Ok(pairs) => pairs,
                Err(error) => {
                    let message = lean_rt::calls::io_error_to_string(rt, error)?;
                    return lean_rt::interp::trap(format!("building command scope failed: {}", message.borrow().as_str()));
                }
            };
            pairs.borrow().iter().map(|kv| (kv.fst().as_str().to_owned(), kv.snd().as_str().to_owned())).collect()
        };
        let roots = ScopeRoots { project: publish(rt, project)?, value: publish(rt, value)? };
        let seq = SNAPSHOTS.fetch_add(1, Ordering::Relaxed) + 1;
        self.snapshot = Some(Forwarded { roots: Arc::new(Mutex::new(roots)), prefix: entries.len(), seq });
        self.entries = Arc::new(entries);
        Ok(())
    }

    fn source(&self) -> &[(String, String)] {
        let start = self.snapshot.as_ref().map_or(0, |s| s.prefix);
        &self.entries[start..]
    }

    pub(in crate::elab) fn iter(&self) -> std::slice::Iter<'_, (String, String)> {
        self.entries.iter()
    }

    pub(in crate::elab) fn push(&mut self, setting: (String, String)) {
        Arc::make_mut(&mut self.entries).push(setting);
    }

    pub(in crate::elab) fn pop(&mut self) {
        Arc::make_mut(&mut self.entries).pop();
    }
}

/// `NameMap` lookup in the immutable tree selected by the caller.
fn find<'a, V>(mut tree: Ref<'a, lean::TreeImpl<lean::Name, V>>, key: Ref<'_, lean::Name>) -> Option<Ref<'a, V>> {
    loop {
        let lean::TreeImplView::Inner(node) = tree.view() else { return None };
        match lean_rt::name::quick_cmp(key, node.k()) {
            std::cmp::Ordering::Less => tree = node.l(),
            std::cmp::Ordering::Greater => tree = node.r(),
            std::cmp::Ordering::Equal => return Some(node.v()),
        }
    }
}

/// `getOptionDecl name`: `OptionDecls` uses a name tree ordered by `Name.quickCmp`; read its current root on every
/// query.
fn declaration_in<C: Core>(rt: &mut Rt<MetaHost<C>>, name: Ref<'_, lean::Name>) -> R<Obj<IoResult<Any>>> {
    let registry = match lean_rt::calls::get_option_decls(rt, Erased)?.into_result() {
        Ok(registry) => registry,
        Err(e) => return Ok(Obj::<IoResult<Any>>::error(e)),
    };
    if let Some(value) = find(registry.borrow(), name) {
        return Ok(Obj::<IoResult<Any>>::ok(value.to_owned()));
    }
    let text = lean_rt::calls::name_to_string(rt, name.to_owned(), true)?;
    let error = lean_rt::calls::io_user_error(rt, Obj::<Str>::string_of(&format!("Unknown option `{}`", text.borrow().as_str())))?;
    Ok(Obj::<IoResult<Any>>::error(error))
}

/// The `Bool` option `name` of `opts`, or `default`.
pub(super) fn bool_in(opts: Ref<'_, lean::Options>, name: Ref<'_, lean::Name>, default: bool) -> bool {
    match find(opts.map(), name).map(|v| v.view()) {
        Some(lean::DataValueView::OfBool(b)) => b.v(),
        _ => default,
    }
}

/// `Option.get opts opt` of a `Nat` option: its value in `opts`, else its default.
fn nat_in<'a>(opts: Ref<'a, lean::Options>, opt: Ref<'a, lean::LeanOption<lean_rt::view::Nat>>) -> Ref<'a, lean_rt::view::Nat> {
    match find(opts.map(), opt.name()).map(|v| v.view()) {
        Some(lean::DataValueView::OfNat(n)) => n.v(),
        _ => opt.def_value(),
    }
}

lean_rt::prim! {
    /// `getOptionDecl (name) : IO OptionDecl`.
    fn declaration[C: Core](rt: MetaHost<C>) for lean_rt::overrides::GetOptionDecl => (name, _w) -> Obj<IoResult<Any>> {
        declaration_in(rt, name.borrow())
    }
}

lean_rt::prim! {
    /// `Option.get (opts : @&) (opt : @&)` of a `Bool` option.
    fn bool_option[C: Core](rt: MetaHost<C>, opts: Ref, opt: Ref) -> u8 {
        let opts = opts.downcast::<lean::Options>().map_err(lean_rt::interp::Trap)?;
        let opt = opt.downcast::<lean::LeanOption<lean_rt::view::Bool>>().map_err(lean_rt::interp::Trap)?;
        Ok(bool_in(opts, opt.name(), opt.def_value().get()) as u8)
    }
}

lean_rt::prim! {
    /// `Option.get (opts : @&) (opt : @&)` of a `Nat` option.
    fn nat_option[C: Core](rt: MetaHost<C>, opts: Ref, opt: Ref) -> Obj<lean_rt::view::Nat> {
        let opts = opts.downcast::<lean::Options>().map_err(lean_rt::interp::Trap)?;
        let opt = opt.downcast::<lean::LeanOption<lean_rt::view::Nat>>().map_err(lean_rt::interp::Trap)?;
        Ok(nat_in(opts, opt).to_owned())
    }
}

lean_rt::prim! {
    /// `Options.getBool (opts : @&) (k : @&) (defVal)`.
    fn get_bool[C: Core](rt: MetaHost<C>) for lean_rt::overrides::OptionsGetBool => (opts, name, default) -> bool {
        Ok(bool_in(opts, name, default))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(declaration::<C>());
    rt.over_sig(get_bool::<C>());
    // This core specialization fixes `KVMap.Value Bool` to Lean's built-in dictionary.
    rt.over_typed("Lean.Option.get._at_.Lean.Meta.Simp.userPreSimprocs.spec_0", bool_option::<C>());
    rt.over_typed("Lean.Option.get._at_.Lean.Core.getMaxHeartbeats.spec_0", nat_option::<C>());
}

#[derive(serde::Deserialize)]
struct SettingsWithCliDefines {
    settings: Vec<serde_json::Value>,
    #[serde(default)]
    package: serde_json::Value,
    #[serde(default, rename = "cliDefines")]
    cli_defines: Vec<(String, String)>,
    #[serde(default, rename = "cliDefineError")]
    cli_define_error: Option<String>,
}

/// Exact equivalent of Lean's `key.replacePrefix `weak .anonymous`.
fn strip_weak_prefix(name: Ref<'_, lean::Name>) -> Obj<lean::Name> {
    match name.view() {
        lean::NameView::Anonymous => lean_rt::name::anonymous().to_owned(),
        lean::NameView::Str(s) => {
            if matches!(s.pre().view(), lean::NameView::Anonymous) && s.str().as_str() == "weak" {
                lean_rt::name::anonymous().to_owned()
            } else {
                Obj::<lean::Name>::str(strip_weak_prefix(s.pre()), s.str().to_owned())
            }
        }
        lean::NameView::Num(n) => Obj::<lean::Name>::num(strip_weak_prefix(n.pre()), n.i().to_owned()),
    }
}

/// Apply stock Lean 4.36's two-phase `-D` handling before `LeapMeta.importOptions`:
/// - Phase 1 (`Lean/Shell.lean:264-276`): for each CLI/Lake `-D name=val` in order, if the exact `name`
///   is already registered in the frontend's built-in `OptionDecls`, validate and parse `val` immediately
///   via `Lean.Language.Lean.setOption`; otherwise store `val` as a raw string (last value per exact key wins).
/// - Phase 1.5 (`Lean/Elab/Frontend.lean:306`): merge Lake's `setup.options` over CLI options by exact key,
///   preserving distinct `weak.` vs non-`weak.` keys for `LeapMeta.moduleOptions` / `reparseOptions`.
/// - Visibility: mark each CLI entry `frontend` iff its canonical name (with one leading `weak.` stripped,
///   matching `LakeOptions.lean:53`) is in the captured frontend `OptionDecls`, so library options still go
///   through `LeapMeta.moduleOptions`'s import and IR-phase visibility check.
fn resolve_cli_defines<C: Core>(rt: &mut Rt<MetaHost<C>>, settings: &str) -> R<Option<String>> {
    if !settings.contains("\"cliDefines\"") && !settings.contains("\"cliDefineError\"") {
        return Ok(None);
    }
    let parsed: SettingsWithCliDefines = serde_json::from_str(settings)
        .map_err(|e| lean_rt::interp::Trap(format!("invalid module settings JSON: {e}")))?;
    if let Some(err) = parsed.cli_define_error {
        return Err(lean_rt::interp::Trap(err));
    }
    if parsed.cli_defines.is_empty() {
        return Ok(None);
    }
    let frontend_decls = rt.host.frontend_option_decls.clone().ok_or_else(|| {
        lean_rt::interp::Trap("frontend option declarations snapshot not initialized".to_owned())
    })?;
    let empty_opts = lean_rt::calls::options_empty(rt)?;

    let mut cli_entries: Vec<(Obj<lean::Name>, String, serde_json::Value, bool)> = Vec::new();
    for (raw_name, raw_val) in &parsed.cli_defines {
        let exact_name = lean_rt::calls::string_to_name(rt, Obj::<Str>::string_of(raw_name))?;
        let emit_name = if matches!(exact_name.borrow().view(), lean::NameView::Anonymous) {
            String::new()
        } else {
            lean_rt::name::to_string(exact_name.borrow())
        };
        let (json_val, is_frontend) = if let Some(decl) = find(frontend_decls.borrow(), exact_name.borrow()) {
            let decl = decl.to_owned();
            let out = lean_rt::calls::language_set_option(
                rt,
                empty_opts.clone(),
                decl,
                exact_name.clone(),
                Obj::<Str>::string_of(raw_val),
                Erased,
            )?;
            let parsed_opts = super::io_value(rt, out, "CLI -D options")?;
            let json_val = match find(parsed_opts.borrow().map(), exact_name.borrow()).map(|v| v.view()) {
                Some(lean::DataValueView::OfBool(b)) => serde_json::Value::Bool(b.v()),
                Some(lean::DataValueView::OfNat(n)) => match n.v().to_machine::<u64>() {
                    Some(u) => serde_json::Value::Number(u.into()),
                    None => serde_json::Value::String(raw_val.clone()),
                },
                Some(lean::DataValueView::OfString(_)) => serde_json::Value::String(raw_val.clone()),
                _ => {
                    return Err(lean_rt::interp::Trap(format!(
                        "CLI -D options: unexpected parsed value for `{raw_name}`"
                    )));
                }
            };
            (json_val, true)
        } else {
            let canonical = strip_weak_prefix(exact_name.borrow());
            let is_frontend = find(frontend_decls.borrow(), canonical.borrow()).is_some();
            (serde_json::Value::String(raw_val.clone()), is_frontend)
        };
        if let Some(slot) = cli_entries
            .iter_mut()
            .find(|(k, _, _, _)| lean_rt::name::quick_cmp(k.borrow(), exact_name.borrow()) == std::cmp::Ordering::Equal)
        {
            slot.1 = emit_name;
            slot.2 = json_val;
            slot.3 = is_frontend;
        } else {
            cli_entries.push((exact_name, emit_name, json_val, is_frontend));
        }
    }

    let mut lake_keys: Vec<Obj<lean::Name>> = Vec::with_capacity(parsed.settings.len());
    for entry in &parsed.settings {
        let Some(name_str) = entry.get("name").and_then(|n| n.as_str()) else {
            return Err(lean_rt::interp::Trap("invalid Lake setup setting: missing string `name`".to_owned()));
        };
        lake_keys.push(lean_rt::calls::string_to_name(rt, Obj::<Str>::string_of(name_str))?);
    }

    let mut merged: Vec<serde_json::Value> = Vec::with_capacity(cli_entries.len() + parsed.settings.len());
    for (key, name_str, json_val, is_frontend) in cli_entries {
        let overridden = lake_keys
            .iter()
            .any(|lk| lean_rt::name::quick_cmp(lk.borrow(), key.borrow()) == std::cmp::Ordering::Equal);
        if !overridden {
            merged.push(serde_json::json!({
                "name": name_str,
                "value": json_val,
                "frontend": is_frontend,
            }));
        }
    }
    merged.extend(parsed.settings);
    let out = serde_json::json!({
        "settings": merged,
        "package": parsed.package,
    });
    Ok(Some(out.to_string()))
}

/// Keep the raw setup snapshot for import initializers, extension states and imported realizations.
/// Commands receive the reparsed snapshot after import.
pub(super) fn prepare_import<C: Core>(rt: &mut Rt<MetaHost<C>>, settings: &str) -> R<()> {
    if rt.host.file_setup.as_ref().map(|(json, _)| json.as_str()) == Some(settings) { return Ok(()); }
    let effective = resolve_cli_defines(rt, settings)?;
    env::forget_import_option_states(rt);
    let input = effective.as_deref().unwrap_or(settings);
    let out = lean_rt::calls::import_options(rt, Obj::<Str>::string_of(input), Erased)?;
    let setup = super::io_value(rt, out, "Lake setup options")?;
    rt.host.file_setup = Some((settings.to_owned(), setup));
    Ok(())
}

pub(super) fn in_server<C: Core>(rt: &Rt<MetaHost<C>>) -> bool {
    let Some((_, setup)) = &rt.host.file_setup else { return false };
    let key = lean_rt::name::mk_str(Obj::<lean::Name>::of_str("Elab"), "inServer");
    bool_in(setup.borrow().options(), key.borrow(), false)
}

pub(super) fn header<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::Options>> {
    if let Some((_, setup)) = &rt.host.file_setup {
        return Ok(setup.borrow().options().to_owned());
    }
    lean_rt::calls::options_empty(rt)
}

/// Configure the module only after its imported initializers have registered their options.
pub(super) fn apply_module<C: Core>(rt: &mut Rt<MetaHost<C>>, environment: &env::State) -> R<()> {
    let setup = rt.host.file_setup.as_ref().expect("prepared file options").1.clone();
    let out = lean_rt::calls::module_options(rt, environment.ref_handle().to_owned(), setup.borrow(), Erased)?;
    let entries = super::io_value(rt, out, "module options")?;
    rt.elab().project_options = entries.borrow().iter().map(|pair| (pair.fst().as_str().to_owned(), pair.snd().as_str().to_owned())).collect();
    Ok(())
}

/// Set the package supplied by Lake in the current module's environment.
pub(super) fn install_package<C: Core>(rt: &mut Rt<MetaHost<C>>, environment: env::State) -> R<env::State> {
    let setup = rt.host.file_setup.as_ref().expect("prepared file setup").1.clone();
    let output = env::State::from(lean_rt::calls::install_module_package(rt, environment.ref_handle().to_owned(), setup)?.erase());
    let changed = env::changed_extensions(rt, environment.ref_handle(), super::env::Env::of(output.ref_handle())?)?;
    let indices: Vec<_> = changed.into_iter().map(|(_, _, index)| index).collect();
    env::carry(rt, super::env::Env::of(output.ref_handle())?, &indices)?;
    Ok(output)
}

/// Options used when importing the module, before any source command changes them.
pub(super) fn imported<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::Options>> {
    if rt.host.file_setup.is_some() { return header(rt); }
    memoized(rt, Vec::new())
}

/// The caller's owned options, including source scopes added since the enclosing native entry.
pub(super) fn caller<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::Options>> {
    let scope = rt.elab().command.scope.options.clone();
    caller_scope(rt, &scope)
}

pub(super) fn caller_scope<C: Core>(rt: &mut Rt<MetaHost<C>>, scope: &ScopeOptions) -> R<Obj<lean::Options>> {
    // The caller's options and the settings added since, unless a Lean command gave the scope its options since then
    // (the command ran in them).
    let Some((base, from, _)) = inherited().filter(|&(_, _, seq)| !scope.snapshot.as_ref().is_some_and(|s| s.seq > seq)) else {
        return of_scope(rt, scope);
    };
    let entries: Vec<_> = scope.source().iter().skip(from).cloned().collect();
    extend(rt, base, &entries)
}

/// Extend the typed caller scope or the project setup with its subsequent source settings.
pub(super) fn of_scope<C: Core>(rt: &mut Rt<MetaHost<C>>, scope: &ScopeOptions) -> R<Obj<lean::Options>> {
    if let Some(s) = &scope.snapshot {
        let base = s.roots.lock().unwrap().value.acquire();
        extend(rt, base, scope.source())
    } else {
        memoized(rt, scope.entries.as_ref().clone())
    }
}

/// The project's options extended with the source scope's `scope` (owned): Lean's `Options` are values, so each
/// combination is made once.
fn memoized<C: Core>(rt: &mut Rt<MetaHost<C>>, scope: Vec<(String, String)>) -> R<Obj<lean::Options>> {
    let key = (rt.elab().project_options.to_vec(), scope);
    if let Some(o) = rt.host.options_memo.get(&key) {
        return Ok(o.clone());
    }
    let base = lean_rt::calls::options_empty(rt)?;
    let mut entries = key.0.clone();
    entries.extend(key.1.iter().cloned());
    let o = extend(rt, base, &entries)?;
    rt.host.options_memo.insert(key, o.clone());
    Ok(o)
}

#[cfg(test)]
mod branch_tests {
    use super::*;

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn options_snapshot_reaches_command_runtime() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::elab::{Elab, command_worker::CommandWorker};
            use crate::env::{Env, Store};
            use crate::info::Info;
            use crate::meta::Meta as NativeMeta;

            super::super::set_imports(&["Lean".into()]);
            let fresh = || Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            let mut main = fresh();
            main.command.scope.options.push(("Elab.async".into(), "false".into()));
            let (plain, inherited) = {
                let mut meta = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                let rt = &mut meta.rt;
                let scope = rt.elab().command.scope.options.clone();
                let value = of_scope(rt, &scope).unwrap();
                let project = of_scope(rt, &ScopeOptions::default()).unwrap();
                let mut scope = ScopeOptions::default();
                scope.forward(rt, project.borrow(), value.borrow()).unwrap();
                rt.elab().command.scope.options = scope;
                let plain = SavedOptions::capture().publish(rt).unwrap();
                let mut override_scope = ScopeOptions::default();
                override_scope.push(("Elab.async".into(), "true".into()));
                let override_value = of_scope(rt, &override_scope).unwrap();
                let inherited = with_snapshot(override_value, 0, || {
                    SavedOptions::capture().publish(rt)
                }).unwrap();
                (plain, inherited)
            };
            let runtime = super::super::CommandRuntime::capture(&mut main).unwrap();
            let worker = CommandWorker::start_native(runtime, fresh).unwrap();
            for (packet, expected) in [(plain, 0), (inherited, 1)] {
                let scope = main.command.scope.options.clone();
                worker.submit(move |e| {
                    let saved = packet.install();
                    e.command.scope.options = scope;
                    let mut meta = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                    saved.with(|| {
                        let rt = &mut meta.rt;
                        let scope = rt.elab().command.scope.options.clone();
                        let value = caller_scope(rt, &scope).unwrap();
                        let key = lean_rt::name::mk_str(Obj::<lean::Name>::of_str("Elab"), "async");
                        assert_eq!(bool_in(value.borrow(), key.borrow(), true), expected != 0);
                        assert_eq!(scope.iter().count(), 1);
                    });
                }).unwrap().wait().unwrap();
            }
        }).unwrap().join().unwrap();
    }
}

fn extend<C: Core>(rt: &mut Rt<MetaHost<C>>, base: Obj<lean::Options>, entries: &[(String, String)]) -> R<Obj<lean::Options>> {
    if entries.is_empty() { return Ok(base); }
    let entries = Obj::array_of(entries.iter().map(|(key, value)| Obj::pair(Obj::<Str>::string_of(key), Obj::<Str>::string_of(value))));
    let out = lean_rt::calls::scope_options(rt, base, entries.borrow(), lean_rt::typed::Erased)?;
    out.into_result().or_else(|e| env::io_error_trap(rt, e.into_raw(), "environment options"))
}

/// Execute native work with an owned option snapshot; restore the enclosing snapshot on every result.
pub(super) fn with_inherited<C: Core, T>(rt: &mut Rt<MetaHost<C>>, opts: Obj<lean::Options>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let from = rt.elab().command.scope.options.source().len();
    with_snapshot(opts, from, || f(rt))
}

/// Apply the caller's option changes to the native frame, preserving its other settings.
pub(super) fn with_native<C: Core, T>(rt: &mut Rt<MetaHost<C>>, opts: Obj<lean::Options>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let base = caller(rt)?;
    with_native_from(rt, base, opts, f)
}

pub(super) fn with_native_from<C: Core, T>(rt: &mut Rt<MetaHost<C>>, base: Obj<lean::Options>, opts: Obj<lean::Options>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let outer = *rt.elab().m.opts();
    let (ba, oa) = (base.borrow().addr(), opts.borrow().addr());
    if ba != oa {
        let cached = rt.host.option_diff_cache.as_ref()
            .filter(|(cb, co, _)| cb.borrow().addr() == ba && co.borrow().addr() == oa)
            .map(|(_, _, pairs)| pairs.clone());
        if let Some(pairs) = cached {
            let native = rt.elab().m.opts_mut();
            for (k, v) in pairs.iter() {
                native.set(k.as_str(), v.as_str());
            }
        } else {
            let result = lean_rt::calls::changed_native_options(rt, base.clone(), opts.clone(), Erased)?;
            let changes = super::io_value(rt, result, "native option changes")?;
            let mut pairs = Vec::with_capacity(changes.borrow().len());
            {
                let native = rt.elab().m.opts_mut();
                for pair in changes.borrow().iter() {
                    let (k, v) = (pair.fst().as_str(), pair.snd().as_str());
                    native.set(k, v);
                    pairs.push((k.to_owned(), v.to_owned()));
                }
            }
            rt.host.option_diff_cache = Some((base, opts.clone(), std::rc::Rc::from(pairs)));
        }
    }
    let result = with_inherited(rt, opts, f);
    *rt.elab().m.opts_mut() = outer;
    Ok(result)
}

fn with_snapshot<T>(opts: Obj<lean::Options>, from: usize, f: impl FnOnce() -> T) -> T {
    let outer = INHERITED.replace(Some((opts, from, SNAPSHOTS.load(Ordering::Relaxed))));
    let result = f();
    INHERITED.set(outer);
    result
}

/// A native elaborator call made from CoreM retains the reader's options and takes up the declarations its
/// nested Lean frames keep into the caller's Core state.
pub(super) fn with_core<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, lean_rt::view::StRef<lean::CoreState>>, f: impl FnOnce(&mut Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    with_core_rt(rt, ctx, csref, |rt| Ok(f(rt.elab())))
}

pub(super) fn with_core_rt<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, lean_rt::view::StRef<lean::CoreState>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    // The records of what Lean code dropped with an environment the caller went back from (`SavedState.restore`) leave
    // before the work, which takes its records in a layer of its own; the engine does not see its constants
    // (`enter_caller`).
    let (engine, epoch) = {
        let env = super::boundary::state_env(csref);
        let e = super::env::Env::of(env.borrow())?;
        (e.engine(), e.epoch())
    };
    if engine {
        super::layers::select_environment(rt, epoch, super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
        super::take_up_before_native(rt, csref)?;
    }
    let opts = lean_rt::calls::core_options(rt, ctx)?;
    let outer = rt.host.replace_core_state(Some(csref.to_owned()));
    // The native elaborator names auxiliary declarations with the caller's generator, and gives it back advanced.
    super::boundary::decl_ngen_from_core(&mut rt.host, csref)?;
    super::frame::take_macro_scope(csref)?;
    // In the environment of the caller's Core state.
    let env = super::boundary::state_env(csref);
    let exporting = {
        let checked = super::env::Env::of(env.borrow())?;
        if engine {
            env::select_constants_epoch(rt, checked);
        }
        rt.elab().replace_exporting(checked.exporting())
    };
    // Lean code's exporting environment: in the public scope, where the view follows the flag (a definition whose body
    // is not exposed seen as its axiom while exporting), as for the module's own signatures.
    let public_scope = rt.elab().m.enter_public_view();
    let caller = super::messages::Caller::Core(csref.to_owned());
    let scope = (rt.host.message_scope.as_ref() != Some(&caller)).then(|| super::messages::enter(rt, caller));
    let outer_frames = std::mem::take(&mut rt.host.exts.frames_epoch);
    let layer = engine.then(|| super::layers::enter(rt));
    let depth = super::boundary::core_recursion_depth(ctx);
    let budget = super::boundary::core_heartbeat_budget(ctx);
    let run = |rt: &mut Rt<MetaHost<C>>| with_native(rt, opts, |rt| {
        let elab = rt.elab();
        let outer_depth = elab.m.replace_recursion_depth(depth);
        let outer_budget = elab.m.replace_core_budget(budget);
        let result = f(rt);
        rt.elab().m.replace_core_budget(outer_budget);
        rt.elab().m.replace_recursion_depth(outer_depth);
        result
    });
    // Lean code inside a term elaborator and a command shares the caller's environment with native work.
    let share_extensions = engine && super::file_build();
    let view = super::enter_caller(rt, csref);
    let result = super::overlay::with(rt, env, |rt| if share_extensions { env::with_caller_extensions(rt, csref, run) } else { run(rt) });
    super::leave_caller(rt, view);
    let adopted = if engine { env::adopt_frames_epoch(rt, csref) } else { Ok(()) };
    let left = match layer { Some(layer) => super::layers::leave_into(rt, layer, csref), None => Ok(()) };
    rt.host.exts.frames_epoch = outer_frames;
    let messages = scope.map(|s| super::messages::leave(rt, s)).transpose();
    rt.elab().m.leave_view(public_scope);
    // The elaborator's own flag as it was before the Lean code ran (in a public scope its view with it).
    rt.elab().set_exporting(exporting);
    let ngen = super::boundary::decl_ngen_to_core(rt, csref);
    let scope = ngen.and_then(|()| super::frame::give_macro_scope(rt, csref));
    rt.host.replace_core_state(outer);
    adopted?;
    left?;
    messages?;
    scope?;
    result?
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn core_option_queries_match_lean_for_missing_and_mistyped_values() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use lean_rt::typed::Fun;
            use lean_rt::view::{Bool, Nat};
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let fun = |rt: &mut Rt<MetaHost<Native>>, n| super::super::fun(rt, n);
            let f = fun(rt, "Lean.Options.getBool");
            let get: Fun<(Ref<'_, lean::Options>, Ref<'_, lean::Name>, u8), u8> = rt.typed_fn(f);
            let f = fun(rt, "Lean.Option.get._at_.Lean.Meta.Simp.userPreSimprocs.spec_0");
            let option_get: Fun<(Ref<'_, lean::Options>, Ref<'_, lean::LeanOption<Bool>>), u8> = rt.typed_fn(f);
            let f = fun(rt, "Lean.Option.get._at_.Lean.Core.getMaxHeartbeats.spec_0");
            let nat_get: Fun<(Ref<'_, lean::Options>, Ref<'_, lean::LeanOption<Nat>>), Obj<Nat>> = rt.typed_fn(f);
            let dotted = |a: &str, b: &str| lean_rt::name::mk_str(Obj::<lean::Name>::of_str(a), b);
            let (name, absent) = (dotted("native", "option"), dotted("native", "absent"));
            let values = [
                Obj::<lean::DataValue>::of_string(Obj::<Str>::string_of("not a Bool")),
                Obj::<lean::DataValue>::of_bool(false),
                Obj::<lean::DataValue>::of_bool(true),
                Obj::<lean::DataValue>::of_nat(Obj::<Nat>::of_big(num_bigint::BigInt::from(1u8) << 100)),
            ];
            let leaf = Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf;
            let mut maps = vec![leaf()];
            maps.extend(values.into_iter().map(|v| Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::inner(Obj::<Nat>::small(1), name.clone(), v, leaf(), leaf())));
            for map in maps {
                let opts = Obj::<lean::Options>::new(map, false);
                for key in [&name, &absent] {
                    for default in [false, true] {
                        let expected = rt.call_fn_ir(get, (opts.borrow(), key.borrow(), default as u8)).unwrap();
                        assert_eq!(expected != 0, bool_in(opts.borrow(), key.borrow(), default));
                        let option = Obj::<lean::LeanOption<Bool>>::new(key.clone(), Obj::<Bool>::bool_of(default));
                        let expected = rt.call_fn_ir(option_get, (opts.borrow(), option.borrow())).unwrap();
                        assert_eq!(expected != 0, bool_in(opts.borrow(), option.borrow().name(), default));
                        let option = Obj::<lean::LeanOption<Nat>>::new(key.clone(), Obj::<Nat>::of_big(num_bigint::BigInt::from(default as u8 + 1) << 90));
                        let expected = rt.call_fn_ir(nat_get, (opts.borrow(), option.borrow())).unwrap();
                        assert_eq!(expected.borrow().big(), nat_in(opts.borrow(), option.borrow()).big());
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn option_declarations_match_lean_for_registered_and_unknown_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let registry = lean_rt::calls::get_option_decls(rt, Erased).unwrap().into_result().ok().expect("the option declarations");
            let mut pending = vec![registry.borrow()];
            let mut names = Vec::new();
            while let Some(tree) = pending.pop() {
                let lean::TreeImplView::Inner(node) = tree.view() else { continue };
                names.push(node.k().to_owned());
                pending.extend([node.l(), node.r()]);
            }
            assert!(names.len() > 100);
            let dotted = |s: &str| s.split('.').fold(Obj::<lean::Name>::anonymous_impl(), |n, c| lean_rt::name::mk_str(n, c));
            names.extend(["", "unknown option.with spaces", "unregistered.λ", "unregistered.0"].map(dotted));
            let function = super::super::fun(rt, "Lean.getOptionDecl");
            let function: lean_rt::typed::Fun<(Obj<lean::Name>, Erased), Obj<IoResult<Any>>> = rt.typed_fn(function);
            for name in names {
                let expected = rt.call_fn_ir(function, (name.clone(), Erased)).unwrap();
                let actual = declaration_in(rt, name.borrow()).unwrap();
                match (expected.into_result(), actual.into_result()) {
                    (Ok(a), Ok(b)) => assert_eq!(a.borrow().addr(), b.borrow().addr()),
                    (Err(a), Err(b)) => {
                        assert_eq!(a.borrow().obj_tag(), b.borrow().obj_tag());
                        assert_eq!(a.borrow().field(0).str(), b.borrow().field(0).str());
                    }
                    _ => panic!("getOptionDecl's outcome differs"),
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_reentry_preserves_the_lean_recursion_reader() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::{boundary, frame, fun, Meta};
            use crate::core::RecursionDepth;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let rt = &mut layer.rt;
            rt.with_test_elab(&mut elab, |rt| {
                let default = rt.elab().m.replace_recursion_depth(RecursionDepth { current: 7, limit: Some(8) });
                let spec = frame::spec(rt, frame::FrameIn {
                    lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<lean_rt::views::Syntax>::missing(), command: false,
                }).unwrap();
                let ctx = lean_rt::calls::frame_spec_core_context(rt, spec.clone(), Erased).unwrap();
                let ctx = super::super::io_value(rt, ctx, "Core context").unwrap();
                let state = lean_rt::calls::frame_spec_core_state(rt, spec.borrow(), Erased).unwrap();
                let state = rt.new_ref(state);
                rt.elab().m.replace_recursion_depth(default);

                let (core_ctx, core_ref) = (ctx.borrow(), state.borrow());
                with_core(rt, core_ctx, core_ref, |elab| {
                    assert_eq!(elab.m.recursion_depth().current, 7);
                    assert_eq!(elab.m.recursion_depth().limit, Some(8));
                    assert_ne!(elab.m.opts().max_rec_depth, 8);
                    elab.m.inc_rec_depth()?;
                    // The limit, a runtime exception, caught as `tryCatchRuntimeEx` would.
                    assert!(elab.m.inc_rec_depth().unwrap_err().catch_runtime().is_ok());
                    elab.m.dec_rec_depth();
                    Ok(())
                }).unwrap().unwrap();
                let exhausted = boundary::core_at_depth(ctx.borrow(), 8);
                let result = with_core(rt, exhausted.borrow(), core_ref, |elab| elab.m.inc_rec_depth()).unwrap();
                assert!(result.unwrap_err().catch_runtime().is_ok());
                assert_eq!(rt.elab().m.recursion_depth().current, 0);
                assert_eq!(rt.elab().m.recursion_depth().limit, None);
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_reentry_applies_lean_option_changes_and_restores_nested_errors() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let rt = &mut layer.rt;
            rt.with_test_elab(&mut elab, |rt| {
                rt.elab().m.opts_mut().elab_async = true;
                let base = caller(rt).unwrap();
                let changes = [("backward.isDefEq.respectTransparency".into(), "false".into())];
                let changed = extend(rt, base.clone(), &changes).unwrap();
                with_native(rt, changed, |rt| {
                    assert!(!rt.elab().m.opts().respect_transparency);
                    let inner = with_native(rt, base.clone(), |rt| {
                        assert!(rt.elab().m.opts().respect_transparency);
                        assert!(rt.elab().m.opts().elab_async);
                        Err::<(), _>("native elaboration failed")
                    }).unwrap();
                    assert!(inner.is_err());
                    assert!(!rt.elab().m.opts().respect_transparency);
                }).unwrap();
                assert!(rt.elab().m.opts().respect_transparency);
                assert!(rt.elab().m.opts().elab_async);
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn forwarded_command_options_keep_unregistered_values_and_project_resets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let rt = &mut layer.rt;
            rt.with_test_elab(&mut elab, |rt| {
                rt.elab().project_options.push(("maxSynthPendingDepth".into(), "1".into()));
                let name = Obj::<lean::Name>::of_str("elaboratingComputedFields");
                let set_bool = super::super::fun(rt, "Lean.Options.setBool");
                let set_bool: lean_rt::typed::Fun<(Obj<lean::Options>, Obj<lean::Name>, u8), Obj<lean::Options>> = rt.typed_fn(set_bool);
                let empty = lean_rt::calls::options_empty(rt).unwrap();
                let options = rt.call_fn(set_bool, (empty, name.clone(), 1)).unwrap();
                let project = of_scope(rt, &ScopeOptions::default()).unwrap();
                let mut scope = ScopeOptions::default();
                scope.forward(rt, project.borrow(), options.borrow()).unwrap();
                let entries = scope.entries.clone();
                let seq = scope.snapshot.as_ref().unwrap().seq;
                rt.elab().command.scope.options = scope;
                let scopes = super::super::scopes::all(rt).unwrap();
                super::super::scopes::set_native(rt, scopes.borrow()).unwrap().unwrap();
                let scope = rt.elab().command.scope.options.clone();
                assert!(Arc::ptr_eq(&entries, &scope.entries));
                assert!(scope.snapshot.as_ref().unwrap().seq > seq);
                let roundtrip = caller(rt).unwrap();
                assert_eq!(roundtrip.borrow().addr(), options.borrow().addr());
                let mut native = crate::meta::Opts::default();
                native.max_synth_pending_depth = 1;
                for (key, value) in rt.elab().command.scope.options.iter() { native.set(key, value); }
                assert_eq!(native.max_synth_pending_depth, crate::meta::Opts::default().max_synth_pending_depth);
                rt.elab().command.scope.options.push(("autoImplicit".into(), "false".into()));
                let extended = caller(rt).unwrap();
                assert!(bool_in(extended.borrow(), name.borrow(), false));
                let auto = Obj::<lean::Name>::of_str("autoImplicit");
                assert!(!bool_in(extended.borrow(), auto.borrow(), true));

                // A source suffix is absent from Lean's returned snapshot. A different project
                // also needs its own projection even when the scope options are identical.
                let mut scope = rt.elab().command.scope.options.clone();
                scope.forward(rt, project.borrow(), options.borrow()).unwrap();
                assert_eq!(scope.entries, entries);
                let empty = lean_rt::calls::options_empty(rt).unwrap();
                scope.forward(rt, empty.borrow(), options.borrow()).unwrap();
                assert!(!scope.iter().any(|(key, _)| key == "maxSynthPendingDepth"));
                assert!(scope.iter().any(|(key, value)| key == "elaboratingComputedFields" && value == "true"));
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn nested_native_entries_restore_options_after_error() {
        assert!(inherited().is_none());
        let options = || Obj::<lean::Options>::new(Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf(), false);
        let (outer, inner) = (options(), options());
        let (outer_at, inner_at) = ((outer.borrow().addr(), 3), (inner.borrow().addr(), 5));
        let installed = || inherited().map(|(o, from, _)| (o.borrow().addr(), from));
        let result: Result<(), &str> = with_snapshot(outer, 3, || {
            assert_eq!(installed(), Some(outer_at));
            let result: Result<(), &str> = with_snapshot(inner, 5, || {
                assert_eq!(installed(), Some(inner_at));
                Err("failed native elaboration")
            });
            assert_eq!(installed(), Some(outer_at));
            result
        });
        assert_eq!(result, Err("failed native elaboration"));
        assert!(inherited().is_none());
    }
}
