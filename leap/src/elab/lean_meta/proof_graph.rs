//! Immutable Lean extension values transported between proof runtimes.
use super::{MetaHost, handles, lend::Lend as _};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::core::Core;
use crate::expr::Expr;
use crate::level::Level;
use lean_rt::containers::SendObjs;
use lean_rt::interp::Rt;
use lean_rt::obj::{Obj, ObjKind, Ref};
use rustc_hash::{FxHashMap, FxHashSet};

/// A source graph held alive while its native term handles are remapped into a worker store.
pub(super) struct BranchLeanGraph {
    roots: SendObjs,
    image_roots: FxHashSet<usize>,
    shared_roots: FxHashSet<usize>,
    handles: Vec<(usize, bool)>,
    terms: BranchTerms,
    imported_functions: usize,
}

impl BranchLeanGraph {
    #[cfg(test)]
    pub(super) fn reuses(&self, o: Ref<'_>) -> bool { self.shared_roots.contains(&o.addr()) }

    pub(super) fn capture<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Ref<'_>], refused_functions: &FxHashSet<u32>) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| Self::capture_indexed(rt, objects, roots, refused_functions))
    }

    fn capture_indexed<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, objects: &mut handles::Objects,
        roots: &[Ref<'a>], refused_functions: &FxHashSet<u32>) -> Result<Self, String> {
        let mut seen = FxHashSet::default();
        let mut impure = FxHashSet::default();
        let mut image_roots = FxHashSet::default();
        let mut shared_roots = FxHashSet::default();
        let mut pending: Vec<(Ref<'a>, bool)> = roots.iter().map(|&o| (o, false)).collect();
        let mut handles = Vec::new();
        let mut refusals = FxHashSet::default();
        let mut terms = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        while let Some((o, ready)) = pending.pop() {
            if o.is_scalar() { continue; }
            let kind = o.object_kind();
            if ready {
                if matches!(kind, ObjKind::Closure | ObjKind::External | ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise) {
                    impure.insert(o.addr());
                    continue;
                }
                if o.children().any(|child| impure.contains(&child.addr())) {
                    impure.insert(o.addr());
                } else {
                    objects.handoff_remember_pure(o);
                }
                continue;
            }
            // Image objects are shared by both runtimes, and so are lazy value roots, which hold no runtime's state. A
            // persistent heap object can still hold a source-runtime handle.
            let handle_kind = o.external_word().map(|(k, _)| k & 0xff);
            let persistent = o.is_persistent();
            let root = persistent && handle_kind == Some(super::lazy_value::K_LAZY_EXPR);
            if root || (persistent && rt.host.hs.immutable_image_contains(&rt.host.im, o.addr())) {
                image_roots.insert(o.addr());
                continue;
            }
            if objects.handoff_is_pure(o) {
                shared_roots.insert(o.addr());
                continue;
            }
            if !seen.insert(o.addr()) { continue; }
            pending.push((o, true));
            match kind {
                ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                    if let Some(closure) = o.closure() {
                        let fid = closure.fun_id();
                        if refused_functions.contains(&fid) {
                            refusals.insert("closure without a transferable declaration".to_string());
                        }
                        if rt.has_local_constant_value(fid) {
                            refusals.insert("module-local cached constant".to_string());
                        }
                    }
                    pending.extend(o.children().rev().map(|field| (field, false)));
                }
                ObjKind::External => {
                    let kind = handle_kind.expect("an external object's kind");
                    if kind == handles::K_EXPR || kind == handles::K_LEVEL {
                        let (_, id) = handles::handle_id(o).map_err(|e| e.0)?;
                        let level = kind == handles::K_LEVEL;
                        handles.push((o.addr(), level));
                        if level { terms.levels.push(Level(id)); }
                        else { terms.exprs.push(Expr(id)); }
                    } else {
                        refusals.insert(format!("host external {kind}"));
                    }
                }
                ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise => {
                    refusals.insert("mutable cell or task".to_string());
                }
                _ => {}
            }
        }
        if !refusals.is_empty() {
            let mut reasons: Vec<_> = refusals.into_iter().collect();
            reasons.sort();
            return Err(reasons.join(", "));
        }
        let terms = BranchTerms::capture(rt.elab().m.st_ref(), &terms);
        let owned: Vec<Obj> = roots.iter().map(|&o| o.to_owned()).collect();
        let roots = SendObjs::try_new(owned, &rt.host.im).map_err(str::to_string)?;
        Ok(Self { roots, image_roots, shared_roots, handles, terms, imported_functions: rt.imported_function_count() })
    }

    /// The caller owns the returned values. Every source handle is replaced before they enter a worker state map.
    pub(super) fn replay<C: Core>(self, rt: &mut Rt<MetaHost<C>>, function_ids: &FxHashMap<u32, u32>) -> Vec<Obj> {
        assert_eq!(rt.imported_function_count(), self.imported_functions, "proof runtimes share the same imported functions");
        let terms = self.terms.replay(rt.elab().m.st());
        let mut exprs = terms.exprs.into_iter();
        let mut levels = terms.levels.into_iter();
        let mut replacements = FxHashMap::default();
        for (address, level) in self.handles {
            let handle = if level {
                handles::level(&mut rt.host, levels.next().expect("transported level")).erase()
            } else {
                handles::expr(&mut rt.host, exprs.next().expect("transported expression"))
            };
            replacements.insert(address, handle);
        }
        assert!(exprs.next().is_none() && levels.next().is_none());
        let mut memo = FxHashMap::default();
        self.roots.as_slice().iter().map(|root| remap(root.borrow(), &self.image_roots, &self.shared_roots, &replacements,
            function_ids, self.imported_functions, &mut memo)).collect()
    }
}

fn remap(root: Ref<'_>, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>, replacements: &FxHashMap<usize, Obj>,
    function_ids: &FxHashMap<u32, u32>, imported: usize, memo: &mut FxHashMap<usize, Obj>) -> Obj {
    let certified = |o: Ref<'_>| image_roots.contains(&o.addr()) || shared_roots.contains(&o.addr());
    if root.is_scalar() || certified(root) { return root.to_owned(); }
    let mut pending = vec![(root, false)];
    while let Some((o, ready)) = pending.pop() {
        if o.is_scalar() || certified(o) || memo.contains_key(&o.addr()) { continue; }
        if let Some(new) = replacements.get(&o.addr()) {
            memo.insert(o.addr(), new.clone());
            continue;
        }
        if !ready {
            pending.push((o, true));
            pending.extend(o.children().rev().map(|child| (child, false)));
            continue;
        }
        let retargeted = o.closure().is_some_and(|c| function_ids.get(&c.fun_id()).is_some_and(|&fid| fid != c.fun_id()));
        let changed = retargeted || o.children().any(|child| !child.is_scalar()
            && memo.get(&child.addr()).is_some_and(|new| !new.borrow().same(child)));
        let out = if changed { copy_with_children(o, image_roots, shared_roots, function_ids, imported, memo) } else { o.to_owned() };
        memo.insert(o.addr(), out);
    }
    memo.get(&root.addr()).expect("mapped Lean root").clone()
}

/// A copy of the constructor, array or closure `o` holding its children's mapped values, and for a closure the
/// worker's function.
fn copy_with_children(o: Ref<'_>, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>, function_ids: &FxHashMap<u32, u32>,
    imported: usize, memo: &FxHashMap<usize, Obj>) -> Obj {
    let mapped = |old: Ref<'_>| -> Obj {
        if old.is_scalar() || image_roots.contains(&old.addr()) || shared_roots.contains(&old.addr()) { old.to_owned() }
        else { memo.get(&old.addr()).expect("mapped child").clone() }
    };
    match o.object_kind() {
        ObjKind::Ctor(_) => {
            let mut copy = o.copy_ctor();
            for (i, old) in o.children().enumerate() {
                let new = mapped(old);
                if !new.borrow().same(old) { copy.set(i, new); }
            }
            copy
        }
        ObjKind::Array => Obj::array(o.children().map(mapped)),
        ObjKind::Closure => {
            let closure = o.closure().expect("a closure");
            let source = closure.fun_id();
            let target = function_ids.get(&source).copied()
                .unwrap_or_else(|| { assert!((source as usize) < imported, "a local closure has a worker function"); source });
            Obj::closure_of(target, closure.arity(), o.children().map(mapped).collect())
        }
        _ => unreachable!("only immutable compounds have changed children"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remapping_copies_only_ancestors_and_keeps_shared_children_shared() {
        let old = Obj::ctor(0, [Obj::scalar(7)], 0);
        let root = Obj::ctor(0, [old.clone(), old.clone()], 0);
        let replacement = Obj::string("worker");
        let mut replacements = FxHashMap::default();
        replacements.insert(old.borrow().addr(), replacement.clone().erase());
        let mut memo = FxHashMap::default();
        let copied = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &FxHashMap::default(), 0, &mut memo);
        assert!(!copied.borrow().same(root.borrow()));
        assert!(copied.borrow().field(0).same(replacement.borrow()));
        assert!(copied.borrow().field(1).same(replacement.borrow()));
        assert!(root.borrow().field(0).same(old.borrow()));
        let unchanged = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &FxHashMap::default(), 0, &mut FxHashMap::default());
        assert!(unchanged.borrow().same(root.borrow()));
    }

    #[test]
    fn remapping_replaces_a_runtime_local_closure_id() {
        let source = Obj::closure(99, 1);
        let mut functions = FxHashMap::default();
        functions.insert(99, 121);
        let copied = remap(source.borrow(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &functions, 10, &mut FxHashMap::default());
        assert_eq!(source.borrow().closure().unwrap().fun_id(), 99);
        assert_eq!(copied.borrow().closure().unwrap().fun_id(), 121);
        assert!(!source.borrow().same(copied.borrow()));
    }

    #[test]
    fn remapping_preserves_persistent_children_of_a_copied_node() {
        let imported = Obj::ctor(0, [Obj::scalar(1)], 0);
        imported.mark_persistent();
        let old = Obj::string("source");
        let root = Obj::ctor(0, [imported.clone(), old.clone().erase()], 0);
        let replacement = Obj::string("worker");
        let replacements = FxHashMap::from_iter([(old.borrow().addr(), replacement.clone().erase())]);
        let copied = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &FxHashMap::default(), 0, &mut FxHashMap::default());
        assert!(copied.borrow().field(0).same(imported.borrow()));
        assert!(copied.borrow().field(1).same(replacement.borrow()));
    }

    #[test]
    fn reused_root_has_an_owned_reference() {
        let root = Obj::ctor(0, [Obj::scalar(1)], 0);
        assert!(root.is_exclusive());
        let shared = FxHashSet::from_iter([root.borrow().addr()]);
        let copy = remap(root.borrow(), &FxHashSet::default(), &shared, &FxHashMap::default(), &FxHashMap::default(), 0,
            &mut FxHashMap::default());
        assert!(copy.borrow().same(root.borrow()));
        assert!(!root.is_exclusive());
        drop(copy);
        assert!(root.is_exclusive());
    }
}
