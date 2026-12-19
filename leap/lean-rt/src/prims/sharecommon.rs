//! Pointer sharing for Lean runtime objects. The stateful variant uses the map and set operations
//! supplied by `ShareCommon.StateFactory`; the one-call variant keeps them in Rust for its call. Objects compare and
//! hash as Lean's sharing does ([`Ref::share_eq`], [`Ref::share_hash`]).
#![forbid(unsafe_code)]
use super::*;
use rustc_hash::FxHashMap;

/// Whether sharing leaves `o` as it is: a scalar, or a closure, thunk, task, promise, reference or external object.
fn ignored(o: Ref<'_>) -> bool {
    o.is_scalar() || matches!(o.object_kind(), ObjKind::Closure | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise | ObjKind::Ref | ObjKind::External)
}

struct Quick {
    /// The shared form of each object visited, by its address in the input (which the call keeps alive).
    cache: FxHashMap<usize, Obj>,
    /// The shared objects by their hash.
    set: FxHashMap<u64, Vec<Obj>>,
}

impl Quick {
    fn intern(&mut self, a: Obj) -> Obj {
        // Hashing and comparing a string reads its bytes, as Lean code inspecting it would.
        crate::interp::observe_str_capi(a.borrow().addr());
        let bucket = self.set.entry(a.borrow().share_hash()).or_default();
        if let Some(found) = bucket.iter().find(|o| o.borrow().share_eq(a.borrow())) {
            return found.clone();
        }
        bucket.push(a.clone());
        a
    }

    fn visit(&mut self, a: Ref<'_>) -> Obj {
        if ignored(a) {
            return a.to_owned();
        }
        if let Some(found) = self.cache.get(&a.addr()) {
            return found.clone();
        }
        let result = match a.object_kind() {
            ObjKind::Array => {
                let children: Vec<Obj> = a.children().map(|c| self.visit(c)).collect();
                self.intern(Obj::array(children.into_iter()))
            }
            ObjKind::Ctor(_) => {
                let mut copy = a.copy_ctor();
                for (i, c) in a.children().enumerate() {
                    copy.set(i, self.visit(c));
                }
                self.intern(copy)
            }
            _ => self.intern(a.to_owned()),
        };
        self.cache.insert(a.addr(), result.clone());
        result
    }
}

pub(super) fn quick(a: Ref<'_>) -> R<Obj> {
    let mut sharing = Quick { cache: FxHashMap::default(), set: FxHashMap::default() };
    Ok(sharing.visit(a))
}

struct State {
    factory: Obj,
    map: Obj,
    set: Obj,
}

impl State {
    fn new(factory: Ref<'_>, state: Obj) -> Self {
        let map = state.borrow().field(0).to_owned();
        let set = state.borrow().field(1).to_owned();
        Self { factory: factory.to_owned(), map, set }
    }

    /// The factory's operation `operation` on `table` and `key`: the value it finds, if any.
    fn find<H: Host>(&mut self, rt: &mut Rt<H>, operation: usize, table: Obj, key: Ref<'_>) -> R<Option<Obj>> {
        let f = self.factory.borrow().field(operation).to_owned();
        let result: Obj = rt.apply_obj(f, [table, key.to_owned()])?;
        Ok((!result.borrow().is_scalar()).then(|| result.borrow().field(0).to_owned()))
    }

    fn map_find<H: Host>(&mut self, rt: &mut Rt<H>, key: Ref<'_>) -> R<Option<Obj>> {
        let map = self.map.clone();
        self.find(rt, 1, map, key)
    }

    fn set_find<H: Host>(&mut self, rt: &mut Rt<H>, key: Ref<'_>) -> R<Option<Obj>> {
        let set = self.set.clone();
        self.find(rt, 3, set, key)
    }

    fn map_insert<H: Host>(&mut self, rt: &mut Rt<H>, key: Ref<'_>, value: Ref<'_>) -> R<()> {
        let f = self.factory.borrow().field(2).to_owned();
        let old = std::mem::replace(&mut self.map, Obj::scalar(0));
        self.map = rt.apply_obj(f, [old, key.to_owned(), value.to_owned()])?;
        Ok(())
    }

    fn set_insert<H: Host>(&mut self, rt: &mut Rt<H>, key: Ref<'_>) -> R<()> {
        let f = self.factory.borrow().field(4).to_owned();
        let old = std::mem::replace(&mut self.set, Obj::scalar(0));
        self.set = rt.apply_obj(f, [old, key.to_owned()])?;
        Ok(())
    }

    fn resolved<H: Host>(&mut self, rt: &mut Rt<H>, a: Ref<'_>) -> R<Obj> {
        if ignored(a) {
            return Ok(a.to_owned());
        }
        Ok(self.map_find(rt, a)?.expect("a shared child"))
    }

    /// A copy of `a` whose children are their shared forms.
    fn clone_shared<H: Host>(&mut self, rt: &mut Rt<H>, a: Ref<'_>) -> R<Obj> {
        Ok(match a.object_kind() {
            ObjKind::Array => {
                let children = a.children().map(|c| self.resolved(rt, c)).collect::<R<Vec<Obj>>>()?;
                Obj::array(children.into_iter())
            }
            ObjKind::ScalarArray | ObjKind::String | ObjKind::BigNum => a.fresh_copy(),
            _ => {
                let mut copy = a.copy_ctor();
                for (i, c) in a.children().enumerate() {
                    copy.set(i, self.resolved(rt, c)?);
                }
                copy
            }
        })
    }

    fn save<H: Host>(&mut self, rt: &mut Rt<H>, original: Ref<'_>, candidate: Obj) -> R<()> {
        match self.set_find(rt, candidate.borrow())? {
            Some(found) => self.map_insert(rt, original, found.borrow()),
            None => {
                self.set_insert(rt, candidate.borrow())?;
                self.map_insert(rt, original, candidate.borrow())?;
                self.map_insert(rt, candidate.borrow(), candidate.borrow())
            }
        }
    }

    fn finish(mut self, value: Obj) -> Obj {
        let map = std::mem::replace(&mut self.map, Obj::scalar(0));
        let set = std::mem::replace(&mut self.set, Obj::scalar(0));
        Obj::ctor(0, [value, Obj::ctor(0, [map, set], 0)], 0)
    }
}

pub(super) fn state<H: Host>(rt: &mut Rt<H>, factory: Ref<'_>, s: Obj, a: Obj) -> R<Obj> {
    let mut state = State::new(factory, s);
    let root = a.borrow();
    if ignored(root) {
        return Ok(state.finish(a));
    }
    let mut todo = vec![(root, false)];
    while let Some((current, ready)) = todo.pop() {
        if ignored(current) || state.map_find(rt, current)?.is_some() {
            continue;
        }
        if !ready {
            todo.push((current, true));
            if matches!(current.object_kind(), ObjKind::Array | ObjKind::Ctor(_)) {
                todo.extend(current.children().rev().map(|c| (c, false)));
            }
        } else {
            let candidate = state.clone_shared(rt, current)?;
            state.save(rt, current, candidate)?;
        }
    }
    let shared = state.map_find(rt, root)?.expect("shared root");
    Ok(state.finish(shared))
}
