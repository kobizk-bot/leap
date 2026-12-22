//! Share immutable Lean values between interpreters. Only the paths to
//! host resources, tasks and thunks need new object identities. The same
//! traversal checks the part that crosses the thread boundary and records
//! how the receiving runtime can bind the other part.
#![forbid(unsafe_code)]

use super::SendObjs;
use crate::obj::{GraphNode, Obj, ObjKind, Ref, SpanLookup};
use rustc_hash::FxHashMap;
use std::sync::atomic::Ordering;

/// Complete the postorder visit of an immutable node. A positive count
/// belongs exclusively to this thread. All object edges already have
/// atomic counts or are persistent. Task, thunk, and host bindings take
/// a different path, including every ancestor up to a root.
#[inline(always)]
fn share_after_children(o: Ref<'_>) {
    let h = o.header().expect("heap node");
    let rc = h.rc.load(Ordering::Relaxed);
    if rc <= 0 { return; }
    debug_assert!(matches!(o.graph_node(), GraphNode::Compound(_) | GraphNode::Leaf));
    debug_assert!(o.children_slice().iter().all(|c| c.is_scalar() || c.ref_count() <= 0));
    h.rc.store(-rc, Ordering::Relaxed);
}

/// What a particular host knows about a node, in addition to the heap shape.
/// Strings, numbers and other plain leaves have no bindings.
pub enum Access<'a, H> {
    /// Descend into constructors, arrays, closures and completed tasks.
    Inspect,
    /// An image object or a thread-safe external, checked by the runtime.
    Shared,
    /// A native resource whose stable identifier is meaningful in this version.
    Handle(H),
    /// Runtime-specific data can also refer to ordinary values in the graph.
    Project(H, Vec<Ref<'a>>),
}

pub struct Heap<H> {
    shared: SendObjs,
    handles: Vec<H>,
    bindings: Vec<Binding>,
    // Bound nodes consume both streams in postorder. No placeholder
    // constructor can keep an owner-side edge alive.
    fields: Vec<Value>,
    scalars: Vec<u8>,
    roots: Vec<Value>,
}

/// Slot numbers index pointer-sized or larger values, leaving the high
/// bit for immediate Lean scalars. The low bit distinguishes the two tables.
#[derive(Clone, Copy)]
struct Value(usize);

impl Value {
    const SCALAR: usize = 1 << (usize::BITS - 1);
    const VISITING: Self = Self(Self::SCALAR - 1);
    const VERIFIED: Self = Self(Self::SCALAR - 2);

    fn shared(i: usize) -> Self { Self(i * 2) }
    fn bound(i: usize) -> Self { Self(i * 2 + 1) }
    fn is_bound(self) -> bool { self.0 & 1 != 0 }
    fn read(self, shared: &[Obj], bound: &[Obj]) -> Obj {
        if self.0 & Self::SCALAR != 0 { return Obj::scalar(self.0 ^ Self::SCALAR); }
        (if self.is_bound() { bound } else { shared })[self.0 / 2].clone()
    }
}

enum Binding {
    Handle(usize, usize),
    Task(Value),
    ThunkValue(Value),
    ThunkClosure { fun: Value, imported: bool, task_shared: bool },
    Ctor { tag: u8, fields: u8, bytes: u16 },
    Array(usize),
    Closure(u32, usize, usize),
}

enum Finish<'a> {
    Compound { fields: &'a [Ref<'a>], edges: usize, visited: usize },
    Task(Ref<'a>),
    Thunk(Ref<'a>, bool),
    Project(usize, Vec<Ref<'a>>),
}

/// Walk compound fields in their existing storage. The stack stays
/// proportional to nesting depth even for large arrays.
struct Frame<'a> {
    parent: Ref<'a>,
    finish: Finish<'a>,
    position: usize,
    tracked: bool,
}

impl<'a> Frame<'a> {
    #[inline(always)]
    fn child(&mut self) -> Option<Ref<'a>> {
        let fields = match &self.finish {
            Finish::Compound { fields, .. } => *fields,
            Finish::Task(v) | Finish::Thunk(v, _) => std::slice::from_ref(v),
            Finish::Project(_, cs) => cs.as_slice(),
        };
        while let Some(&v) = fields.get(self.position) {
            self.position += 1;
            if !v.is_scalar() { return Some(v); }
        }
        None
    }
}

/// A traversal holds references to unforced closures independently of
/// their cells. The host can inspect other values while a cell is pending.
#[derive(Default)]
struct Captures(std::cell::OnceCell<(Obj, Box<Captures>)>);

impl Drop for Captures {
    fn drop(&mut self) {
        let mut rest = self.0.take();
        while let Some((_, mut next)) = rest {
            rest = next.0.take();
        }
    }
}

#[derive(Default)]
struct Values {
    /// Only nodes whose identities matter get slots. Plain subtrees with
    /// a single owner require neither a lookup nor an insertion.
    indexed: FxHashMap<usize, Value>,
    shared: Vec<Obj>,
}

impl Values {
    fn index(&mut self, o: Ref<'_>) -> Value {
        if o.is_scalar() { return Value(Value::SCALAR | o.unbox()); }
        let slot = self.indexed.entry(o.addr()).or_insert(Value::VERIFIED);
        assert!(slot.0 != Value::VISITING.0);
        if slot.0 == Value::VERIFIED.0 {
            *slot = Value::shared(self.shared.len());
            self.shared.push(o.to_owned());
        }
        *slot
    }
}

impl<H> Heap<H> {
    /// Retain the immutable portion after binding the graph. Returning
    /// these roots to their producer lets it recycle the backing cells.
    pub fn into_shared(self) -> SendObjs { self.shared }

    /// Postorder traversal of all roots in one pass. Each parent records
    /// the number of bound edges before its children, so an unchanged
    /// subtree never needs a second scan or a copy of the object.
    pub fn publish(
        roots: &[Ref<'_>],
        mut access: impl for<'a> FnMut(Ref<'a>) -> Result<Access<'a, H>, String>,
    ) -> Result<Self, String> {
        Ok(Self::build::<false, std::convert::Infallible>(roots, |o| Ok((access(o)?, None)))?.0)
    }

    /// Keep a host index in sync with this graph. Ask for marks only on
    /// reachable nodes. A mark refers to the target slot, even if a path
    /// had to be rebuilt in the receiving runtime.
    pub fn publish_indexed<T, K>(
        roots: &[Ref<'_>],
        host: &mut T,
        mut access: impl for<'a> FnMut(&mut T, Ref<'a>) -> Result<Access<'a, H>, String>,
        mark: impl Fn(&T, Ref<'_>) -> Option<K>,
    ) -> Result<(Self, Vec<(K, usize)>), String> {
        let (heap, _, selected) = Self::build::<false, K>(roots, |o| {
            let how = access(host, o)?;
            Ok((how, mark(host, o)))
        })?;
        Ok((heap, selected))
    }

    /// An evolving persistent value can reuse intermediate nodes from older
    /// versions. Each returned anchor corresponds to an extra root after
    /// `root`, in order. Holding it prevents exclusive mutation or address
    /// reuse while later versions refer to the slot.
    pub fn publish_version(
        root: Ref<'_>,
        mut access: impl for<'a> FnMut(Ref<'a>) -> Result<Access<'a, H>, String>,
    ) -> Result<(Self, Vec<Obj>), String> {
        let (heap, parts, _) = Self::build::<true, std::convert::Infallible>(&[root], |o| Ok((access(o)?, None)))?;
        Ok((heap, parts))
    }

    fn build<const VERSION: bool, K>(
        roots: &[Ref<'_>],
        mut access: impl for<'a> FnMut(Ref<'a>) -> Result<(Access<'a, H>, Option<K>), String>,
    ) -> Result<(Self, Vec<Obj>, Vec<(K, usize)>), String> {
        let mut marked = Vec::new();
        let mut parts = Vec::new();
        let mut values = Values::default();
        let mut fields = Vec::new();
        let mut scalars = Vec::new();
        let mut handles = Vec::new();
        let mut bindings = Vec::new();
        let captures = Captures::default();
        let mut tail = &captures;
        let mut edges = 0usize;
        let mut visited = 0usize;
        let mut indexed_through = 0usize;
        let mut remaining = roots.iter().copied();
        let mut pending = Vec::<Frame<'_>>::new();
        // Projected edges and roots may borrow the same node twice even
        // when there is only one owning edge. Hold each private binding
        // through this walk so any such revisit takes the indexed path.
        let mut held = Vec::new();
        loop {
            let next = match pending.last_mut() {
                Some(frame) => frame.child(),
                None => match remaining.next() { Some(root) => Some(root), None => break },
            };
            let o;
            let binding = if let Some(value) = next {
                o = value;
                if o.is_scalar() { continue; }
                let graph = o.graph_node();
                if matches!(graph, GraphNode::Leaf) {
                    share_after_children(o);
                    visited += 1;
                    continue;
                }
                let addr = o.addr();
                let shared = !o.is_sole_reference();
                if shared && let Some(slot) = values.indexed.get(&addr) {
                    if slot.0 == Value::VISITING.0 { return Err("cyclic Lean value".into()); }
                    if slot.is_bound() { edges += 1; }
                    continue;
                }
                visited += 1;
                let (how, mark) = access(o)?;
                if let Some(key) = mark { marked.push((key, o.to_owned())); }
                match how {
                    Access::Handle(h) => {
                        let i = handles.len();
                        handles.push(h);
                        Binding::Handle(i, 0)
                    }
                    Access::Shared => {
                        // A host hint alone cannot make a cell safe to send.
                        if o.is_sendable_external() {
                            o.mark_mt();
                        } else if !SpanLookup::new().is_immutable(addr) {
                            return Err("unverified shared Lean object".into());
                        }
                        continue;
                    }
                    _ => {
                        let action = match how {
                            Access::Project(h, children) => {
                                let i = handles.len();
                                handles.push(h);
                                Finish::Project(i, children)
                            }
                            _ => match graph {
                                GraphNode::Compound(fields) => {
                                    if fields.is_empty() { share_after_children(o); continue; }
                                    Finish::Compound { fields, edges, visited }
                                }
                                GraphNode::Task => {
                                    let value = crate::tasks::try_result(o).map_err(|t| t.0)?
                                        .ok_or("unfinished Lean task")?;
                                    Finish::Task(value)
                                }
                                GraphNode::Thunk => {
                                    if let Some(value) = o.thunk_value_ref() {
                                        Finish::Thunk(value, true)
                                    } else if o.is_shared_cell() {
                                        if let Some(fun) = o.thunk_take_shared_closure() {
                                            if fun.borrow().closure().is_none() {
                                                o.thunk_restore_closure(fun);
                                                return Err("a thunk is being forced".into());
                                            }
                                            if !fun.borrow().is_shared_cell() {
                                                o.thunk_restore_closure(fun);
                                                return Err("a shared thunk has a local closure".into());
                                            }
                                            o.thunk_restore_closure(fun.clone());
                                            let (fun, next) = tail.0.get_or_init(|| (fun, Box::default()));
                                            tail = next;
                                            Finish::Thunk(fun.borrow(), false)
                                        } else if let Some(value) = o.thunk_value_ref() {
                                            Finish::Thunk(value, true)
                                        } else {
                                            return Err("a shared thunk is still evaluating".into());
                                        }
                                    } else {
                                        let Some((None, Some(fun))) = o.cell_contents() else {
                                            return Err("a thunk is being forced".into());
                                        };
                                        if fun.borrow().closure().is_none() { return Err("a thunk is being forced".into()); }
                                        let (fun, next) = tail.0.get_or_init(|| (fun, Box::default()));
                                        tail = next;
                                        Finish::Thunk(fun.borrow(), false)
                                    }
                                }
                                GraphNode::Ref | GraphNode::Promise => return Err(format!("runtime-local {:?}", o.object_kind())),
                                GraphNode::External => return Err("unbound external object".into()),
                                GraphNode::Leaf => unreachable!(),
                            }
                        };
                        let tracked = shared || matches!(action, Finish::Project(..));
                        if tracked {
                            if !shared { held.push(o.to_owned()); }
                            values.indexed.insert(addr, Value::VISITING);
                        }
                        pending.push(Frame { parent: o, finish: action, position: 0, tracked });
                        continue;
                    }
                }
            } else {
                let Frame { parent, finish: action, tracked, .. } = pending.pop().expect("started value");
                o = parent;
                let addr = o.addr();
                match action {
                    Finish::Project(i, children) => {
                        let count = children.len();
                        fields.extend(children.into_iter().map(|c| values.index(c)));
                        Binding::Handle(i, count)
                    }
                    Finish::Thunk(payload, evaluated) => {
                        if evaluated { Binding::ThunkValue(values.index(payload)) }
                        else {
                            Binding::ThunkClosure {
                                fun: values.index(payload),
                                imported: o.is_imported_thunk(),
                                task_shared: o.is_task_shared_cell() || o.is_shared_cell(),
                            }
                        }
                    }
                    Finish::Task(value) => Binding::Task(values.index(value)),
                    Finish::Compound { edges: before, visited: start, .. } if edges == before => {
                        if tracked { values.indexed.insert(addr, Value::VERIFIED); }
                        share_after_children(o);
                        // Small immutable siblings are already shared verbatim.
                        // A large subtree is worth indexing to skip its validation.
                        if VERSION && visited - indexed_through.max(start) >= 64 && !o.same(roots[0]) {
                            indexed_through = visited;
                            parts.push(o.to_owned());
                        }
                        continue;
                    }
                    Finish::Compound { fields: children, .. } => {
                        fields.extend(children.iter().map(|&c| values.index(c)));
                        match o.object_kind() {
                            ObjKind::Ctor(tag) => {
                                // The constructor header stores these lengths in u8 and u16.
                                let bytes = o.ctor_scalars();
                                scalars.extend_from_slice(bytes);
                                Binding::Ctor { tag, fields: children.len() as u8, bytes: bytes.len() as u16 }
                            }
                            ObjKind::Array => Binding::Array(children.len()),
                            ObjKind::Closure => {
                                let closure = o.closure().expect("closure");
                                Binding::Closure(closure.fun_id(), closure.arity(), children.len())
                            }
                            _ => unreachable!("only a compound value can have a bound child"),
                        }
                    }
                }
            };
            if VERSION && !o.same(roots[0]) && (matches!(binding, Binding::Ctor { .. } | Binding::Array(..))
                || matches!(&binding, Binding::Handle(_, n) if *n != 0)) {
                parts.push(o.to_owned());
            }
            edges += 1;
            if o.is_sole_reference() { held.push(o.to_owned()); }
            values.indexed.insert(o.addr(), Value::bound(bindings.len()));
            bindings.push(binding);
        }
        let mut roots: Vec<_> = roots.iter().copied().chain(parts.iter().map(Obj::borrow)).map(|o| values.index(o)).collect();
        let mut selected = Vec::with_capacity(marked.len());
        for (key, node) in marked {
            selected.push((key, roots.len()));
            roots.push(values.index(node.borrow()));
        }
        // Every shared root is an immutable image object, a checked external,
        // or a value whose entire subtree was verified. Every path to a
        // runtime-owned leaf is a binding.
        debug_assert!(values.shared.iter().all(|v| v.borrow().ref_count() <= 0));
        Ok((Self { shared: SendObjs(values.shared), handles, bindings, fields, scalars, roots }, parts, selected))
    }

    pub fn handles(&self) -> &[H] { &self.handles }

    /// A version installed once per linked runtime cannot depend on current
    /// tasks, unforced thunks or any command-specific host binding.
    pub fn reusable(&self, independent: impl Fn(&H) -> bool) -> bool {
        self.handles.iter().all(independent) && self.bindings.iter().all(|b| match b {
            Binding::Handle(..) | Binding::Array(_) | Binding::Ctor { .. } => true,
            Binding::Closure(..) | Binding::ThunkValue(_) => true,
            Binding::Task(_) | Binding::ThunkClosure { .. } => false,
        })
    }

    /// Open with the same function directory. The receiver reconstructs a
    /// closure only if one of its captures has a runtime-specific identity.
    pub fn open(
        &self, owner: usize, mut bind: impl FnMut(&H, Vec<Obj>) -> Result<Obj, String>,
    ) -> Result<Vec<Obj>, String> {
        let shared = self.shared.as_slice();
        let mut local = Vec::<Obj>::with_capacity(self.bindings.len());
        let mut fields = self.fields.iter().copied();
        let mut scalars = self.scalars.as_slice();
        for b in &self.bindings {
            let at = |v: Value| v.read(shared, &local);
            let value = match *b {
                Binding::Handle(i, n) => bind(&self.handles[i], fields.by_ref().take(n).map(at).collect())?,
                Binding::Task(v) => Obj::completed_task(at(v), owner),
                Binding::ThunkValue(v) => crate::prims::sys::pure_thunk(at(v)),
                Binding::ThunkClosure { fun, imported, task_shared } => {
                    let thunk = if imported { Obj::new_imported_thunk(at(fun), 0) } else { Obj::new_thunk_in(at(fun), 0) };
                    if task_shared { thunk.borrow().mark_task_shared(); }
                    thunk
                }
                Binding::Ctor { tag, fields: n, bytes } => {
                    let (data, rest) = scalars.split_at(bytes as usize);
                    scalars = rest;
                    Obj::ctor_with_scalars(tag, fields.by_ref().take(n as usize).map(at), data)
                }
                Binding::Array(n) => Obj::array(fields.by_ref().take(n).map(at)),
                Binding::Closure(f, arity, n) => Obj::closure_of(f, arity, fields.by_ref().take(n).map(at).collect()),
            };
            local.push(value);
        }
        debug_assert!(scalars.is_empty() && fields.len() == 0);
        Ok(self.roots.iter().map(|&v| v.read(shared, &local)).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_rebinding_per_identity_and_shared_immutable_siblings() {
        let symbol = Obj::external_word(120, 0);
        let shared = Obj::ctor(1, [Obj::string("payload").erase()], 0);
        let mut parent = Obj::ctor(3, [symbol.clone(), shared.clone()], 8);
        parent.set_scalar_field(2, 0, 0x1234_5678u64);
        let task = Obj::completed_task(parent.clone(), 42);
        let array = Obj::array([task.clone(), parent.clone(), task.clone()].into_iter());
        let shared_addr = shared.borrow().addr();
        let heap = Heap::publish(&[array.borrow(), parent.borrow()], |o| Ok(
            if o.same(symbol.borrow()) { Access::Handle(7) } else { Access::Inspect }
        )).unwrap();
        drop((array, parent, task, symbol));
        std::thread::spawn(move || {
            let mut visits = 0;
            let out = heap.open(91, |&n, _| { visits += 1; Ok(Obj::scalar(n)) }).unwrap();
            assert_eq!(visits, 1);
            let a = out[0].borrow();
            let p = out[1].borrow();
            let t = a.array_get(0);
            assert!(t.same(a.array_get(2)));
            assert_eq!(t.task_owner(), 91);
            assert!(t.task_result().unwrap().same(p) && p.same(a.array_get(1)));
            assert!(p.field(0).same(Ref::scalar(7)));
            assert_eq!(p.field(1).addr(), shared_addr);
            assert_eq!(p.tag(), 3);
            assert_eq!(p.scalar_field::<u64>(2, 0), 0x1234_5678);
        }).join().unwrap();
    }

    #[test]
    fn sharing_a_subtree_promotes_every_edge_below_a_rebound_parent() {
        let leaf = Obj::string("shared").erase();
        let closure = Obj::closure_of(42, 2, vec![leaf.clone()]);
        let array = Obj::array([closure, Obj::scalar(12)].into_iter());
        let child = Obj::ctor(1, [array], 0);
        let owner = Obj::ctor(0, [child, Obj::external_word(120, 0)], 0);
        let heap = Heap::publish(&[owner.borrow()], |o| Ok(
            if o.external_word().is_some() { Access::Handle(3) } else { Access::Inspect }
        )).unwrap();
        assert_eq!(owner.borrow().ref_count(), 1);
        let mut next = owner.borrow().field(0);
        for _ in 0..3 {
            assert!(next.ref_count() < 0);
            next = next.children_slice()[0];
        }
        assert!(next.same(leaf.borrow()) && next.ref_count() < 0);
        let t = std::thread::spawn(move || {
            let opened = heap.open(73, |&i, _| Ok(Obj::scalar(i))).unwrap();
            let root = opened[0].borrow();
            assert_eq!(root.field(1).unbox(), 3);
            assert!(root.field(0).field(0).array_get(0).ref_count() < 0);
        });
        drop((owner, leaf));
        t.join().unwrap();
    }

    #[test]
    fn bound_constructors_pack_fields_and_scalars_in_dependency_order() {
        let resource = Obj::external_word(120, 0);
        let last = usize::MAX >> 1;
        let mut inner = Obj::ctor(3, [resource, Obj::scalar(last)], 9);
        inner.set_scalar_field(2, 0, u64::MAX);
        inner.set_scalar_field(2, 8, 41u8);
        let middle = Obj::ctor(2, [inner, Obj::scalar(last - 1)], 0);
        let mut outer = Obj::ctor(1, [middle, Obj::scalar(0)], 2);
        outer.set_scalar_field(2, 0, 0x1234u16);
        let heap = Heap::publish(&[outer.borrow()], |o| Ok(
            if o.external_word().is_some() { Access::Handle(7) } else { Access::Inspect }
        )).unwrap();
        drop(outer);
        assert!(heap.shared.as_slice().is_empty());
        for v in [7, 9] {
            let values = heap.open(0, |_, _| Ok(Obj::scalar(v))).unwrap();
            let outer = values[0].borrow();
            let middle = outer.field(0);
            let inner = middle.field(0);
            assert_eq!((outer.tag(), middle.tag(), inner.tag()), (1, 2, 3));
            assert_eq!(outer.scalar_field::<u16>(2, 0), 0x1234);
            assert_eq!(inner.scalar_field::<u64>(2, 0), u64::MAX);
            assert_eq!(inner.scalar_field::<u8>(2, 8), 41);
            assert_eq!(inner.field(0).unbox(), v);
            assert_eq!(inner.field(1).unbox(), last);
            assert_eq!(middle.field(1).unbox(), last - 1);
            assert_eq!(outer.field(1).unbox(), 0);
        }
    }

    #[test]
    fn a_local_closure_is_bound_after_its_arguments() {
        let closure = Obj::closure_of(42, 2, vec![Obj::external_word(120, 0)]);
        let heap = Heap::publish(&[closure.borrow()], |o| {
            Ok(if o.external_word().is_some() { Access::Handle(7) } else { Access::Inspect })
        }).unwrap();
        let values = heap.open(0, |&n, _| Ok(Obj::scalar(n))).unwrap();
        let c = values[0].borrow().closure().unwrap();
        assert_eq!((c.fun_id(), c.arity()), (42, 2));
        assert!(values[0].borrow().children().next().unwrap().same(Ref::scalar(7)));
    }

    #[test]
    fn wide_arrays_resume_after_each_nested_binding_in_source_order() {
        let handle = Obj::external_word(120, 0);
        let values = Obj::array((0..65537).map(|i| match i % 3 {
            0 => Obj::scalar(i),
            1 => Obj::ctor(1, [handle.clone(), Obj::scalar(i)], 0),
            _ => Obj::ctor(2, [Obj::scalar(i)], 0),
        }));
        let heap = Heap::publish(&[values.borrow()], |o| Ok(
            if o.same(handle.borrow()) { Access::Handle(42) } else { Access::Inspect }
        )).unwrap();
        drop((values, handle));
        let out = heap.open(0, |&k, _| Ok(Obj::scalar(k))).unwrap();
        for i in 0..65537 {
            let item = out[0].borrow().array_get(i);
            match i % 3 {
                0 => assert_eq!(item.unbox(), i),
                1 => assert_eq!((item.field(0).unbox(), item.field(1).unbox()), (42, i)),
                _ => assert_eq!(item.field(0).unbox(), i),
            }
        }
    }

    #[test]
    fn native_resources_can_depend_on_shared_and_local_values() {
        let child = Obj::string("shared").erase();
        let symbol = Obj::external_word(120, 0);
        let resource = Obj::ctor(0, [child.clone(), symbol.clone()], 0);
        let heap = Heap::publish(&[resource.borrow(), child.borrow()], |o| {
            Ok(if o.same(resource.borrow()) { Access::Project(9, vec![o.field(0), o.field(1)]) }
                else if o.same(symbol.borrow()) { Access::Handle(7) } else { Access::Inspect })
        }).unwrap();
        let values = heap.open(0, |&n, args| {
            if n == 7 { Ok(Obj::scalar(7)) } else { Ok(Obj::array(args.into_iter())) }
        }).unwrap();
        assert!(values[0].borrow().array_get(0).same(values[1].borrow()));
        assert!(values[0].borrow().array_get(1).same(Ref::scalar(7)));
    }

    #[test]
    fn a_thunk_keeps_its_state_and_identity_within_each_reader() {
        let fun = Obj::closure_of(42, 2, vec![Obj::scalar(7)]);
        let lazy = Obj::new_thunk_in(fun, 18);
        let done = crate::prims::sys::pure_thunk(lazy.clone());
        let heap = Heap::<()>::publish(&[lazy.borrow(), done.borrow()], |_| Ok(Access::Inspect)).unwrap();
        assert!(!heap.reusable(|_| true));
        let values = heap.open(91, |_, _| unreachable!()).unwrap();
        let local = values[0].borrow();
        assert!(!local.same(lazy.borrow()));
        assert!(local.thunk_value_ref().is_none());
        assert!(values[1].borrow().thunk_value_ref().unwrap().same(local));
        let (_, Some(f)) = local.cell_contents().unwrap() else { panic!("missing thunk closure") };
        assert_eq!(f.borrow().closure().unwrap().fun_id(), 42);
        assert!(lazy.borrow().thunk_value_ref().is_none());
    }

    #[test]
    fn shared_and_imported_unforced_thunks_publish_unless_evaluating() {
        let persistent = Obj::new_imported_thunk(Obj::closure_of(42, 2, vec![Obj::scalar(7)]), 18);
        persistent.mark_persistent();
        let mt = Obj::new_thunk_in(Obj::closure_of(43, 2, vec![Obj::scalar(8)]), 19);
        mt.mark_mt();
        let heap = Heap::<()>::publish(&[persistent.borrow(), mt.borrow()], |_| Ok(Access::Inspect)).unwrap();
        assert!(!heap.reusable(|_| true));
        let values = heap.open(91, |_, _| unreachable!()).unwrap();
        let p_local = values[0].borrow();
        let m_local = values[1].borrow();
        assert!(!p_local.same(persistent.borrow()));
        assert!(!m_local.same(mt.borrow()));
        assert!(p_local.is_imported_thunk());
        assert!(p_local.is_task_shared_cell());
        assert!(!m_local.is_imported_thunk());
        assert!(m_local.is_task_shared_cell());
        let (_, Some(pf)) = p_local.cell_contents().unwrap() else { panic!("missing persistent thunk closure") };
        let (_, Some(mf)) = m_local.cell_contents().unwrap() else { panic!("missing mt thunk closure") };
        assert_eq!(pf.borrow().closure().unwrap().fun_id(), 42);
        assert_eq!(mf.borrow().closure().unwrap().fun_id(), 43);

        // An active evaluation holds the shared closure slot and must still be refused.
        let taken = mt.borrow().thunk_take_shared_closure().unwrap();
        let err = Heap::<()>::publish(&[mt.borrow()], |_| Ok(Access::Inspect)).err().unwrap();
        assert_eq!(err, "a shared thunk is still evaluating");
        mt.borrow().thunk_restore_closure(taken);
    }

    #[test]
    fn repeated_borrows_share_rebound_nodes_and_cyclic_projections_are_rejected() {
        let o = Obj::ctor(0, [Obj::external_word(120, 0)], 0);
        let roots = [o.borrow(), o.borrow()];
        let heap = Heap::publish(&roots, |o| Ok(
            if o.external_word().is_some() { Access::Handle(7) } else { Access::Inspect }
        )).unwrap();
        let values = heap.open(0, |&n, _| Ok(Obj::scalar(n))).unwrap();
        assert!(values[0].borrow().same(values[1].borrow()));
        assert!(Heap::publish(&roots, |o| Ok(Access::Project(1, vec![o]))).is_err());
    }

    #[test]
    fn marks_follow_rebound_nodes_and_omit_other_commands() {
        let c = Obj::ctor(0, [Obj::external_word(120, 0)], 0);
        let other = Obj::ctor(0, [Obj::scalar(1)], 0);
        let root = Obj::ctor(0, [c.clone()], 0);
        let (heap, marks) = Heap::publish_indexed(
            &[root.borrow()], &mut [(3, c.clone()), (4, other)],
            |_, o| Ok(if o.external_word().is_some() { Access::Handle(7) } else { Access::Inspect }),
            |index, o| index.iter().find_map(|(k, v)| v.borrow().same(o).then_some(*k)),
        ).unwrap();
        let values = heap.open(0, |&n, _| Ok(Obj::scalar(n))).unwrap();
        assert_eq!(marks, [(3, 1)]);
        assert!(values[0].borrow().field(0).same(values[1].borrow()));
        assert!(!values[1].borrow().same(c.borrow()));
    }

    #[test]
    fn a_private_reference_must_have_a_binding() {
        let cell = Obj::<crate::view::StRef<crate::obj::Any>>::unattached(Obj::scalar(1));
        let root = Obj::ctor(0, [cell.erase()], 0);
        assert!(Heap::<()>::publish(&[root.borrow()], |_| Ok(Access::Inspect)).is_err());
    }

    #[test]
    fn shared_claim_cannot_bypass_runtime_verification() {
        let task = Obj::completed_task(Obj::scalar(4), 42);
        assert!(Heap::<()>::publish(&[task.borrow()], |_| Ok(Access::Shared)).is_err());
    }
}
