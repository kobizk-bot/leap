//! `Environment.asyncConstsMap`: the current module's constants as Lean's elaboration added them, in each visibility
//! level's collection (`AsyncConsts`), which `Environment.getLocalConstantInfos` walks.
//!
//! The engine's environments make the field a `VisibilityMap` of two views, external objects that stand for the
//! collections of the constants an environment's constants object sees ([`async_entries`]) and materialize them when
//! Lean code first reads one: `Leap.addAsyncConsts` adds them with Lean's `AsyncConsts.add`. A collection Lean code made
//! itself (`Environment.addDeclCore` adding to the one it read) is the base the view of the next constants object adds
//! what it lacks to. The view table keeps a reference to every view Lean code can reach, so that the IR's in-place
//! updates (`reset`) never take a view for a constructor of their own; a view only the table holds is released.
#![forbid(unsafe_code)]

use super::*;

/// External objects standing for one level's collection of `asyncConstsMap` (`AsyncConsts`).
pub const K_ASYNC_CONSTS: usize = 17;

struct View {
    /// The constants object whose constants the collection has (owned).
    consts: Option<Obj>,
    public: bool,
    /// The collection Lean code made that the constants are added to (owned), if any.
    base: Option<Obj>,
    /// The materialized collection of a view with a base (in `cache`), with the revision of the native constant
    /// index it was made at; a view without one shares its constants object's (`Constants::async_consts`).
    materialized: std::cell::Cell<(usize, usize)>,
    cache: lean_rt::obj::Holder,
    retired: std::rc::Rc<std::cell::RefCell<Vec<State>>>,
}

impl lean_rt::containers::ExternalKind for View {
    const KIND: usize = K_ASYNC_CONSTS;
}

impl Drop for View {
    fn drop(&mut self) {
        let mut retired = self.retired.borrow_mut();
        if let Some(consts) = self.consts.take() { retired.push(State::from(consts)); }
        if let Some(base) = self.base.take() { retired.push(State::from(base)); }
        retired.extend(self.cache.drain_objects().map(State::from));
    }
}

fn view_of<'a>(o: Ref<'a>) -> Option<&'a View> {
    o.external::<View>().map(|v| v.get())
}

/// The last collection materialized without a base at each level, with the constants it has: a later one that extends
/// them adds only the rest.
pub(super) struct Cached {
    module: u32,
    entries: Vec<EntryKey>,
    value: State,
}

/// A constant of the collection: its name and native index, with those of its branch's constants.
#[derive(PartialEq, Eq, Clone)]
pub(super) struct EntryKey {
    constant: (Name, Option<usize>),
    branch: Vec<(Name, Option<usize>)>,
}

/// `asyncConstsMap` (a `VisibilityMap AsyncConsts`, owned) of an environment with constants `consts` (borrowed) whose
/// collections were those of `previous` (borrowed), or none for a scalar.
pub(super) fn async_consts_map(exts: &mut Exts, consts: Ref<'_>, previous: Ref<'_>) -> Obj {
    let levels = [0usize, 1].map(|public| {
        let base = base_of(if previous.is_scalar() { previous } else { previous.field(public) }).map(Ref::to_owned);
        view(exts, consts.to_owned(), public == 1, base)
    });
    Obj::ctor(0, levels, 0)
}

pub(super) fn view(exts: &mut Exts, consts: Obj, public: bool, base: Option<Obj>) -> Obj {
    let view = View {
        consts: Some(consts),
        public,
        base,
        materialized: std::cell::Cell::new((0, 0)),
        cache: lean_rt::obj::Holder::default(),
        retired: exts.retired_objects.clone(),
    };
    let o = Obj::<lean_rt::containers::External<View>>::new(view).erase();
    exts.async_views.push(State::of(o.borrow()));
    o
}

pub(super) fn parts(o: Ref<'_>) -> (bool, Ref<'_>, Option<Ref<'_>>) {
    let v = o.external::<View>().expect("async constants view").get();
    (v.public, v.consts.as_ref().expect("view constants").borrow(), v.base.as_ref().map(Obj::borrow))
}

/// The base a collection `level` (borrowed) of an environment's `asyncConstsMap` gives the collections that follow it
/// (borrowed): a view's base, the collection Lean code made, or `None`.
fn base_of<'a>(level: Ref<'a>) -> Option<Ref<'a>> {
    if level.is_scalar() { return None; }
    match view_of(level) {
        Some(view) => view.base.as_ref().map(Obj::borrow),
        None => Some(level),
    }
}

/// `asyncConstsMap` (borrowed) as an environment template keeps it, without the constants objects of its views.
pub(super) fn template_async_consts_map(map: Ref<'_>) -> Obj {
    let levels = [0, 1].map(|i| match base_of(map.field(i)) {
        None => Obj::scalar(0),
        Some(base) => base.to_owned(),
    });
    Obj::ctor(0, levels, 0)
}

/// Whether the collection of `asyncConstsMap` environment `env` (borrowed) reads is one the engine makes, whose constants
/// report no extension states (`AsyncConst.exts?`) and are not realized on another branch (`isRealized`).
pub(super) fn reports_no_states(env: super::Env<'_>) -> bool {
    let level = env.full().then(|| env.get().field(3).field(usize::from(env.exporting())));
    level.and_then(view_of).is_some_and(|view| view.base.is_none())
}

/// Field `i` of the collection view `o` (borrowed; the field is borrowed from it).
pub(in crate::elab::lean_meta) fn view_field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    let view = view_of(o).expect("a view of `asyncConstsMap`");
    let consts = view.consts.as_ref().expect("live view constants").borrow();
    let constants = constants_ref(consts);
    let (cell, cache) = if view.base.is_none() {
        (&constants.async_consts[view.public as usize], &constants.cache)
    } else {
        (&view.materialized, &view.cache)
    };
    // The native elaborator adds constants the constants object sees without a new epoch.
    let made = super::realize::with_constants(rt, consts, |rt| {
        let revision = rt.elab().m.env().revision();
        let (made_at, addr) = cell.get();
        if made_at == revision && let Some(existing) = cache.get(addr) {
            return Ok(existing);
        }
        let value = materialize(rt, view)?;
        let kept = cache.keep(value);
        cell.set((revision, kept.addr()));
        Ok(kept)
    })?;
    Ok(made.field(i))
}

/// The collection of `view` (owned).
fn materialize<C: Core>(rt: &mut Rt<H<C>>, view: &View) -> R<Obj> {
    let level = view.public as usize;
    let consts = view.consts.as_ref().expect("live view constants").borrow();
    let entries = async_entries(rt, consts, view.public)?;
    let mut keys = Vec::with_capacity(entries.len());
    for (n, branch) in &entries {
        let constant = key(rt, *n);
        keys.push(EntryKey { constant, branch: branch.iter().map(|&b| key(rt, b)).collect() });
    }
    let module = rt.elab().module.0;
    let (from, done) = if let Some(base) = &view.base {
        (base.clone(), 0)
    } else {
        let cached = match &rt.host.exts.async_cache[level] {
            Some(c) if c.module == module && keys.starts_with(&c.entries) => Some((c.value.clone(), c.entries.len())),
            _ => None,
        };
        match cached {
            Some((value, done)) => (value.into_obj(), done),
            None => {
                let f = super::super::fun(rt, "_private.LeapMeta.0.Leap.emptyAsyncConsts");
                (helper_obj(rt, f, [])?, 0)
            }
        }
    };
    let mut items = Vec::with_capacity(entries.len() - done);
    for (n, branch) in &entries[done..] {
        let info = async_constant(rt, consts, *n, view.public)?.expect("a constant of the collection").into_obj();
        let branch = branch.iter().map(|&b| {
            Ok(async_constant(rt, consts, b, view.public)?.expect("a constant of the branch").into_obj())
        }).collect::<R<Vec<Obj>>>()?;
        items.push(Obj::ctor(0, [info, Obj::array_of(branch.into_iter()).erase()], 0));
    }
    let items = Obj::array_of(items.into_iter()).erase();
    let f = super::super::fun(rt, "_private.LeapMeta.0.Leap.addAsyncConsts");
    let value = helper_obj(rt, f, [from, items])?;
    if view.base.is_none() {
        rt.host.exts.async_cache[level] = Some(Cached { module, entries: keys, value: State::of(value.borrow()) });
    }
    Ok(value)
}

fn key<C: Core>(rt: &mut Rt<H<C>>, n: Name) -> (Name, Option<usize>) {
    (n, rt.elab().m.env().index_of(n))
}

/// The constant `n` (borrowed) as an environment with constants `consts` at the given level sees it.
fn async_constant<C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'_>, n: Name, public: bool) -> R<Option<State>> {
    if kernel_only_binding(rt, consts, n) { return Ok(None); }
    if let Some(value) = retired_constant(rt, consts, n, public) { return Ok(value); }
    if rt.host.exts.hidden_at(consts, n) { return Ok(None); }
    if public && rt.elab().command.private_realizations.contains(&n) { return Ok(None); }
    super::super::proof_worker::Owners::demand(rt, n, public)?;
    Ok(if public { public_constant(&mut rt.host, n) } else { constant_info(&mut rt.host, n) })
}

/// The current module's constants an environment with constants `consts` sees at a level, as its collection has them:
/// in the order the module added them, each with its branch's constants, the theorem a branch elaborated where its
/// branch began (Lean adds it with `addConstAsync` before elaborating its proof) and the branch's constants only with
/// it.
fn async_entries<C: Core>(rt: &mut Rt<H<C>>, consts: Ref<'_>, public: bool) -> R<Vec<(Name, Vec<Name>)>> {
    let module = rt.elab().module;
    let mut names = rt.elab().m.module_constants(module, true);
    // Constants this snapshot of the command retains that the native index no longer has, in the order they were
    // bound.
    let indexed: FxHashSet<Name> = names.iter().copied().collect();
    let constants = constants_ref(consts);
    let mut retained: Vec<(usize, Name)> = constants.bindings.iter()
        .filter(|&(&n, b)| b.module == module && !indexed.contains(&Name(n)))
        .map(|(&n, b)| (b.epoch, Name(n))).collect();
    retained.sort_unstable();
    names.extend(retained.into_iter().map(|(_, n)| n));
    let names = declaration_order(rt, names);
    let branches = rt.elab().command.proof_branches.clone();
    let mut theorem_of: FxHashMap<Name, Name> = FxHashMap::default();
    for &n in &names {
        if let Some(branch) = branches.get(&n) {
            for &b in branch.iter() { theorem_of.insert(b, n); }
        }
    }
    let mut out = Vec::new();
    let mut placed = FxHashSet::default();
    for n in names {
        let top = theorem_of.get(&n).copied().unwrap_or(n);
        if placed.contains(&top) || async_constant(rt, consts, top, public)?.is_none() { continue; }
        if top == n && !branches.contains_key(&n) {
            placed.insert(n);
            out.push((n, Vec::new()));
            continue;
        }
        if top != n && async_constant(rt, consts, n, public)?.is_none() { continue; }
        placed.insert(top);
        let mut seen = FxHashSet::default();
        let mut branch = Vec::new();
        for &b in branches[&top].iter() {
            if seen.insert(b) && async_constant(rt, consts, b, public)?.is_some() { branch.push(b); }
        }
        out.push((top, branch));
    }
    Ok(out)
}

/// `names` in the order Lean's `addDecl` adds them: an inductive block's constants as `Declaration.getNames` lists them,
/// each type followed by its recursor and its constructors.
fn declaration_order<C: Core>(rt: &mut Rt<H<C>>, names: Vec<Name>) -> Vec<Name> {
    let present: FxHashSet<Name> = names.iter().copied().collect();
    let mut placed = FxHashSet::default();
    let mut out = Vec::with_capacity(names.len());
    for n in names {
        if !placed.insert(n) { continue; }
        let m = &rt.elab().m;
        let types = match m.find(n).map(|c| &c.kind) {
            Some(Kind::Induct { all, .. }) => all.clone(),
            Some(Kind::Ctor { induct, .. }) => match m.find(*induct).map(|c| &c.kind) {
                Some(Kind::Induct { all, .. }) => all.clone(),
                _ => Vec::new(),
            },
            Some(Kind::Rec { all, .. }) if all.iter().any(|&t| m.st_ref().names.find_str(t, "rec") == Some(n)) => all.clone(),
            _ => Vec::new(),
        };
        if types.is_empty() {
            out.push(n);
            continue;
        }
        let mut block = Vec::new();
        for t in types {
            let Some(Kind::Induct { ctors, .. }) = m.find(t).map(|c| &c.kind) else { continue };
            let rec = m.st_ref().names.find_str(t, "rec");
            block.extend([Some(t), rec].into_iter().flatten().chain(ctors.iter().copied()));
        }
        for b in block {
            if present.contains(&b) && (b == n || placed.insert(b)) { out.push(b); }
        }
    }
    out
}
