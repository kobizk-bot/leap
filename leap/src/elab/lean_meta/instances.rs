//! The instances Lean code's environment adds to the module's, skipping the maps' shared branches.
#![forbid(unsafe_code)]
use super::MetaHost;
use crate::core::Core;
use lean_rt::{calls, interp::{R, Rt}, obj::*, view::{Array, Nat, Prod}};
use lean_rt::views::{self as lean, DiscrKey, DiscrKeyView, DiscrTrie, LiteralView, PhmNode, TreeImpl, TreeImplView};

type H<C> = MetaHost<C>;
pub(super) const EXTENSION: &str = "Lean.Meta.instanceExtension";

/// The instances `top` adds to `below`, the instance maps of two scopes: each one's name and priority.
fn added_names(top: Ref<'_, PhmNode<Any, Any>>, below: Ref<'_, PhmNode<Any, Any>>) -> Obj<Array<Prod<Any, Any>>> {
    let mut changes = Vec::new();
    let mut removed = false;
    super::phm::phm_diff::<Any, Any>(Some(below), top, &|a, b| lean_rt::name::eq(a.downcast().expect("instance name"), b.downcast().expect("instance name")), &mut changes, &mut removed);
    let pairs: Vec<_> = changes.into_iter().filter(|(_, _, old)| old.is_none())
        .map(|(name, entry, _)| Obj::pair(name.to_owned(), entry.field(2).to_owned())).collect();
    Obj::array_of(pairs.into_iter())
}

/// The `ScopedEnvExtension.StateStack Instances` of `instanceExtension` in `env`.
fn instance_state_stack<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Obj> {
    let extension = calls::instance_extension(rt)?;
    let persistent = extension.borrow().ext().erase().downcast::<lean::PersistentEnvExtension<Any, Any, Any>>().map_err(lean_rt::interp::Trap)?;
    let mode = persistent.to_env_extension().async_mode();
    calls::pext_get_state(rt, Obj::scalar(0), persistent, env.to_owned(), mode, Obj::<lean::Name>::anonymous_impl(), false)
}

/// The instance map of the innermost scope of the instance extension's state in `env`, when `env` has a scope.
fn top_instances<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Option<Obj<PhmNode<Any, Any>>>> {
    let state = instance_state_stack(rt, env)?;
    let stack = state.borrow().field(0);
    if stack.is_scalar() { return Ok(None); }
    let map = stack.field(0).field(0).field(1).downcast::<PhmNode<Any, Any>>().map_err(lean_rt::interp::Trap)?;
    Ok(Some(map.to_owned()))
}

/// `Leap.addedInstances env₀ env`: the instances `env`'s innermost scope adds to `env₀`'s.
fn added_instances_of<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Obj<Array<Prod<Any, Any>>>> {
    let (Some(top), Some(top0)) = (top_instances(rt, env)?, top_instances(rt, env0)?) else {
        return Ok(Obj::array_of(std::iter::empty()));
    };
    Ok(added_names(top.borrow(), top0.borrow()))
}

/// The changed instance leaves and scope sets of Lean's caller environment `env` over `env0` (both borrowed).
pub(super) fn view_change<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Option<crate::info::InstanceViewChange>> {
    let state0 = instance_state_stack(rt, env0)?;
    let state1 = instance_state_stack(rt, env)?;
    let stack0 = state0.borrow().field(0);
    let stack1 = state1.borrow().field(0);
    if stack0.is_scalar() || stack1.is_scalar() {
        return Ok(None);
    }
    changed_instance_view(rt, stack0.field(0), stack1.field(0))
}

/// Changes to the enclosing scopes a forwarded command returned, outermost first.
pub(super) fn scope_changes<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Vec<(usize, crate::info::InstanceViewChange)>> {
    let state0 = instance_state_stack(rt, env0)?;
    let state1 = instance_state_stack(rt, env)?;
    fn collect_stack(mut list: Ref<'_>) -> Vec<Ref<'_>> {
        let mut out = Vec::new();
        while !list.is_scalar() {
            out.push(list.field(0));
            list = list.field(1);
        }
        out.reverse();
        out
    }
    let before = collect_stack(state0.borrow().field(0));
    let after = collect_stack(state1.borrow().field(0));
    let mut changes = Vec::new();
    for (i, &frame) in after.iter().enumerate() {
        let old = before.get(i).copied().or_else(|| (i > 0).then(|| after[i - 1]));
        let Some(old) = old else { continue };
        if let Some(change) = changed_instance_view(rt, old, frame)? {
            changes.push((i, change));
        }
    }
    Ok(changes)
}

fn small<T: TryFrom<u64>>(n: Ref<'_, Nat>, what: &str) -> R<T> {
    n.to_machine().ok_or_else(|| lean_rt::interp::Trap(what.into()))
}

fn format_nat(n: Ref<'_, Nat>) -> String {
    match n.small() {
        Some(v) => v.to_string(),
        None => n.big().to_string(),
    }
}

fn format_name_escaped(n: Ref<'_, lean::Name>) -> String {
    let comps = lean_rt::name::name_components(n);
    if comps.is_empty() {
        return "[anonymous]".into();
    }
    let mut out = String::new();
    for (i, comp) in comps.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match comp {
            lean_rt::name::Comp::Num(k) => {
                use std::fmt::Write;
                let _ = write!(out, "{k}");
            }
            lean_rt::name::Comp::Str(s) => {
                let needs_escape = s.is_empty()
                    || s.bytes().all(|b| b.is_ascii_digit())
                    || s.contains('.')
                    || s.contains('«')
                    || s.contains('»')
                    || s.chars().any(|c| c.is_whitespace());
                if needs_escape {
                    out.push('«');
                    out.push_str(s);
                    out.push('»');
                } else {
                    out.push_str(s);
                }
            }
        }
    }
    out
}

fn quote_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                use std::fmt::Write;
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn key_to_string(key: Ref<'_, DiscrKey>) -> String {
    match key.view() {
        DiscrKeyView::Const(c) => format!("const:{}:{}", format_name_escaped(c.field0()), format_nat(c.field1())),
        DiscrKeyView::Fvar(_) => "fvar".into(),
        DiscrKeyView::Lit(l) => match l.field0().view() {
            LiteralView::NatVal(v) => format!("lit:{}", format_nat(v.val())),
            LiteralView::StrVal(v) => format!("lit:{}", quote_string(v.val().as_str())),
        },
        DiscrKeyView::Star => "*".into(),
        DiscrKeyView::Other => "other".into(),
        DiscrKeyView::Arrow => "arrow".into(),
        DiscrKeyView::Proj(p) => format!("proj:{}:{}:{}", format_name_escaped(p.field0()), format_nat(p.field1()), format_nat(p.field2())),
    }
}

fn decode_entry_values<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    entries: impl IntoIterator<Item = Ref<'a, lean::MetaInstanceEntry>>,
) -> R<Vec<(crate::name::Name, crate::record::InstancePriority, Vec<u32>)>> {
    let mut out = Vec::new();
    for entry in entries {
        let Some(name) = entry.global_name().get() else { continue };
        let name = super::syntax::native_name_ref(&mut rt.host, name);
        let priority = match entry.priority().to_machine::<u32>() {
            Some(n) => n.into(),
            None => match entry.priority().small() {
                Some(n) => num_bigint::BigUint::from(n).into(),
                None => entry.priority().big().magnitude().clone().into(),
            },
        };
        let order = entry.synth_order().iter().map(|i| small(i, "instance argument index out of range")).collect::<R<_>>()?;
        out.push((name, priority, order));
    }
    Ok(out)
}

type InstanceTrie = DiscrTrie<lean::MetaInstanceEntry>;

fn find_child<'a>(
    children: Ref<'a, Array<Prod<DiscrKey, InstanceTrie>>>,
    key: Ref<'_, DiscrKey>,
) -> Option<Ref<'a, InstanceTrie>> {
    let n = children.len();
    if n == 0 {
        return None;
    }
    let found = children.bin_search(0, n - 1, |entry| {
        super::simp::trie::key_cmp_typed(entry.fst(), key)
    })?;
    Some(found.snd())
}

fn instance_leaf_changes_concrete<C: Core>(
    rt: &mut Rt<H<C>>,
    keys: &mut Vec<Obj<DiscrKey>>,
    before: Option<Ref<'_, InstanceTrie>>,
    after: Option<Ref<'_, InstanceTrie>>,
    leaves: &mut Vec<crate::info::InstanceLeafChange>,
) -> R<()> {
    if let (Some(b), Some(a)) = (before, after) && b.same(a) {
        return Ok(());
    }
    fn unpack_instance_step<C: Core>(
        rt: &mut Rt<H<C>>,
        t: Option<Ref<'_, InstanceTrie>>,
    ) -> R<Option<Obj<InstanceTrie>>> {
        let Some(t) = t else { return Ok(None) };
        let mut node = super::simp::trie::lazy::resolved_instance(rt, t)?.to_owned();
        loop {
            let r = super::simp::trie::lazy::resolved_instance(rt, node.borrow())?;
            match r.try_concrete().expect("resolved instance trie") {
                lean_rt::containers::ConcreteDiscrTrie::Chain { .. }
                | lean_rt::containers::ConcreteDiscrTrie::Node { .. } => return Ok(Some(r.to_owned())),
                lean_rt::containers::ConcreteDiscrTrie::Lazy { t: thunk } => {
                    node = lean_rt::prims::sys::thunk_force(rt, thunk)?
                        .downcast::<InstanceTrie>()
                        .map_err(lean_rt::interp::Trap)?;
                }
                lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                    let idx = i.to_machine::<usize>().unwrap_or(usize::MAX);
                    return Ok(Some(if idx < keys.len() {
                        let k = keys.get(idx).unwrap().to_owned();
                        let rest = Obj::<InstanceTrie>::suffix(
                            keys.to_owned(),
                            Obj::<lean_rt::view::Nat>::of_u64((idx + 1) as u64),
                            v.to_owned(),
                        );
                        Obj::<InstanceTrie>::chain(k, rest)
                    } else {
                        Obj::<InstanceTrie>::node(Obj::array_of([v.to_owned()].into_iter()), Obj::empty())
                    }));
                }
            }
        }
    }
    let before = unpack_instance_step(rt, before)?;
    let after = unpack_instance_step(rt, after)?;
    enum Children<'a> {
        Empty,
        Chain(Ref<'a, DiscrKey>, Ref<'a, InstanceTrie>),
        Many(Ref<'a, Array<Prod<DiscrKey, InstanceTrie>>>),
    }
    fn unpack<'a>(t: Option<Ref<'a, InstanceTrie>>) -> (Option<Ref<'a, Array<lean::MetaInstanceEntry>>>, Children<'a>) {
        match t.and_then(|t| t.try_concrete()) {
            None => (None, Children::Empty),
            Some(lean_rt::containers::ConcreteDiscrTrie::Chain { key, child }) => (None, Children::Chain(key, child)),
            Some(lean_rt::containers::ConcreteDiscrTrie::Node { vs, children }) => (Some(vs), Children::Many(children)),
            Some(lean_rt::containers::ConcreteDiscrTrie::Lazy { .. } | lean_rt::containers::ConcreteDiscrTrie::Suffix { .. }) => {
                unreachable!("unpack_instance_step yields chain or node")
            }
        }
    }
    let (old_vs, old_cs) = unpack(before.as_ref().map(Obj::borrow));
    let (new_vs, new_cs) = unpack(after.as_ref().map(Obj::borrow));
    let old_empty = old_vs.is_none_or(|v| v.is_empty());
    let new_empty = new_vs.is_none_or(|v| v.is_empty());
    let same_vs = match (old_vs, new_vs) {
        (Some(a), Some(b)) => a.same(b),
        (None, None) => true,
        _ => false,
    };
    if (!old_empty || !new_empty) && !same_vs {
        let key_strs = keys.iter().map(|k| key_to_string(k.borrow())).collect();
        let values = match new_vs {
            Some(vs) => decode_entry_values(rt, vs.iter())?,
            None => Vec::new(),
        };
        leaves.push(crate::info::InstanceLeafChange { keys: key_strs, values });
    }
    fn lookup_in<'a>(cs: &Children<'a>, key: Ref<'_, DiscrKey>) -> Option<Ref<'a, InstanceTrie>> {
        match *cs {
            Children::Empty => None,
            Children::Chain(k, c) => super::simp::trie::map::same_key(k, key).then_some(c),
            Children::Many(arr) => find_child(arr, key),
        }
    }
    match new_cs {
        Children::Empty => {}
        Children::Chain(k, c) => {
            keys.push(k.to_owned());
            instance_leaf_changes_concrete(rt, keys, lookup_in(&old_cs, k), Some(c), leaves)?;
            keys.pop();
        }
        Children::Many(arr) => {
            for pair in arr.iter() {
                let (k, c) = (pair.fst(), pair.snd());
                keys.push(k.to_owned());
                instance_leaf_changes_concrete(rt, keys, lookup_in(&old_cs, k), Some(c), leaves)?;
                keys.pop();
            }
        }
    }
    match old_cs {
        Children::Empty => {}
        Children::Chain(k, c) => {
            if lookup_in(&new_cs, k).is_none() {
                keys.push(k.to_owned());
                instance_leaf_changes_concrete(rt, keys, Some(c), None, leaves)?;
                keys.pop();
            }
        }
        Children::Many(arr) => {
            for pair in arr.iter() {
                let (k, c) = (pair.fst(), pair.snd());
                if lookup_in(&new_cs, k).is_none() {
                    keys.push(k.to_owned());
                    instance_leaf_changes_concrete(rt, keys, Some(c), None, leaves)?;
                    keys.pop();
                }
            }
        }
    }
    Ok(())
}

/// Collect keys present in `tree` and absent from `other`, skipping pointer-equal subtrees.
fn name_tree_added<C: Core>(
    rt: &mut Rt<H<C>>,
    tree: Ref<'_, TreeImpl<lean::Name, Any>>,
    other: Ref<'_, TreeImpl<lean::Name, Any>>,
    out: &mut Vec<crate::name::Name>,
) {
    if tree.same(other) {
        return;
    }
    if let TreeImplView::Inner(n) = tree.view() {
        name_tree_added(rt, n.l(), other, out);
        if super::terms::queries::name_tree_value(other, n.k()).is_none() {
            out.push(super::syntax::native_name_ref(&mut rt.host, n.k()));
        }
        name_tree_added(rt, n.r(), other, out);
    }
}

/// Diff two `ScopedEnvExtension.State Instances` frames directly in Rust without full-tree Lean scans
/// or forcing lazy instance subtrees.
fn changed_instance_view<C: Core>(
    rt: &mut Rt<H<C>>,
    before: Ref<'_>,
    after: Ref<'_>,
) -> R<Option<crate::info::InstanceViewChange>> {
    if before.same(after) {
        return Ok(None);
    }
    let before_inst = before.field(0);
    let after_inst = after.field(0);
    let mut leaves = Vec::new();
    let old_root = before_inst.field(0).downcast::<PhmNode<DiscrKey, InstanceTrie>>().map_err(lean_rt::interp::Trap)?;
    let new_root = after_inst.field(0).downcast::<PhmNode<DiscrKey, InstanceTrie>>().map_err(lean_rt::interp::Trap)?;
    if !old_root.same(new_root) {
        let mut ch = Vec::new();
        let mut removed = false;
        super::phm::phm_diff(Some(old_root), new_root, &super::simp::trie::map::same_key, &mut ch, &mut removed);
        for (key, new_trie, old_trie) in ch {
            if let Some(lazy_leaves) = super::simp::trie::lazy::instance_leaf_changes_lazy(rt, old_trie, new_trie)? {
                let root_str = key_to_string(key);
                for (subpath, entries) in lazy_leaves {
                    let mut key_strs = Vec::with_capacity(1 + subpath.len());
                    key_strs.push(root_str.clone());
                    key_strs.extend(subpath.iter().map(|&k| key_to_string(k)));
                    let values = decode_entry_values(rt, entries)?;
                    leaves.push(crate::info::InstanceLeafChange { keys: key_strs, values });
                }
            } else {
                let mut path = vec![key.to_owned()];
                instance_leaf_changes_concrete(rt, &mut path, old_trie, Some(new_trie), &mut leaves)?;
            }
        }
        if removed {
            let mut rem_ch = Vec::new();
            let mut dummy = false;
            super::phm::phm_diff(Some(new_root), old_root, &super::simp::trie::map::same_key, &mut rem_ch, &mut dummy);
            for (key, old_trie, in_new) in rem_ch {
                if in_new.is_none() {
                    let mut path = vec![key.to_owned()];
                    instance_leaf_changes_concrete(rt, &mut path, Some(old_trie), None, &mut leaves)?;
                }
            }
        }
    }
    let mut opened = Vec::new();
    let mut closed = Vec::new();
    let old_scopes = before.field(1).downcast::<TreeImpl<lean::Name, Any>>().map_err(lean_rt::interp::Trap)?;
    let new_scopes = after.field(1).downcast::<TreeImpl<lean::Name, Any>>().map_err(lean_rt::interp::Trap)?;
    if !old_scopes.same(new_scopes) {
        name_tree_added(rt, new_scopes, old_scopes, &mut opened);
        name_tree_added(rt, old_scopes, new_scopes, &mut closed);
    }
    let mut erased = Vec::new();
    let mut restored = Vec::new();
    let old_erased = before_inst.field(2).downcast::<PhmNode<lean::Name, Any>>().map_err(lean_rt::interp::Trap)?;
    let new_erased = after_inst.field(2).downcast::<PhmNode<lean::Name, Any>>().map_err(lean_rt::interp::Trap)?;
    if !old_erased.same(new_erased) {
        let mut ch = Vec::new();
        let mut removed = false;
        super::phm::phm_diff(Some(old_erased), new_erased, &lean_rt::name::eq, &mut ch, &mut removed);
        for (name, _, old) in ch {
            if old.is_none() {
                erased.push(super::syntax::native_name_ref(&mut rt.host, name));
            }
        }
        if removed {
            let mut rem_ch = Vec::new();
            let mut dummy = false;
            super::phm::phm_diff(Some(new_erased), old_erased, &lean_rt::name::eq, &mut rem_ch, &mut dummy);
            for (name, _, in_new) in rem_ch {
                if in_new.is_none() {
                    restored.push(super::syntax::native_name_ref(&mut rt.host, name));
                }
            }
        }
    }
    if leaves.is_empty() && opened.is_empty() && closed.is_empty() && erased.is_empty() && restored.is_empty() {
        return Ok(None);
    }
    Ok(Some(crate::info::InstanceViewChange { leaves, opened, closed, erased, restored }))
}

lean_rt::prim! {
    /// `Leap.addedInstances (env₀ env)`.
    fn added_instances[C: Core](rt: H<C>, env0: Obj, env: Obj) -> Obj {
        added_instances_of(rt, env0.borrow(), env.borrow()).map(Obj::erase)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Leap.addedInstances", added_instances::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use lean_rt::typed::{Erased, Value};

    struct NameKeys;
    impl super::super::phm::Keys<Any> for NameKeys {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> { Ok(lean_rt::name::hash(key.downcast().expect("instance name"))) }
        fn equal(&mut self, a: Ref, b: Ref) -> Result<bool, Self::Error> { Ok(lean_rt::name::eq(a.downcast().expect("instance name"), b.downcast().expect("instance name"))) }
    }

    fn insert(root: Obj<lean::PersistentHashMap<Any, Any>>, i: usize, kind: u8) -> Obj<lean::PersistentHashMap<Any, Any>> {
        let name = Obj::<lean::Name>::of_str(&format!("LocalInstances.entry{i}")).erase();
        let array = Obj::array(std::iter::empty());
        let mut entry = Obj::ctor(0, [array.clone(), Obj::scalar(0), Obj::scalar(i + 10), Obj::scalar(0), array], 1);
        entry.set_scalar_field::<u8>(5, 0, kind);
        let hash = lean_rt::name::hash(name.borrow().downcast().expect("instance name"));
        super::super::phm::phm_insert::<Any, Any, _>(&mut NameKeys, root, hash, 1, name, entry).unwrap()
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn added_instance_differences_match_lean_in_fold_order() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let extension = calls::instance_extension(rt).unwrap();
                let set_state = super::super::fun(rt, "Lean.PersistentEnvExtension.setState._redArg");
                let pure = super::super::fun(rt, "Leap.addedInstances");
                let persistent = extension.borrow().erase().field(1);
                let mode = persistent.field(0).field(2);
                let persistent_ref = persistent.downcast::<lean::PersistentEnvExtension<Any, Any, Any>>().unwrap();
                let state = calls::pext_get_state(rt, Obj::scalar(0), persistent_ref, env.clone(), mode,
                    Obj::<lean::Name>::anonymous_impl(), false).unwrap();
                let instance = Obj::scalar(0);
                let empty = calls::phm_empty(rt, Erased, Erased, instance.borrow(), instance.borrow()).unwrap()
                    .erase().downcast::<lean::PersistentHashMap<Any, Any>>().unwrap();
                let mut below = empty.clone();
                for i in 0..300 { below = insert(below, i, (i % 3) as u8); }
                let mut top = below.clone();
                for i in (100..500).step_by(3) { top = insert(top, i, (i % 3) as u8); }
                let independent = insert(empty.clone(), 1, 1);
                let with_stack = |rt: &mut Rt<H<Native>>, maps: &[&Obj<lean::PersistentHashMap<Any, Any>>]| {
                    let mut stack = Obj::scalar(0);
                    for &map in maps.iter().rev() {
                        let instances = Obj::ctor(0, [Obj::scalar(0), map.clone().erase(), empty.clone().erase()], 0);
                        let frame = Obj::ctor(0, [instances, empty.clone().erase()], 1);
                        stack = Obj::ctor(1, [frame, stack], 0);
                    }
                    let mut payload = state.borrow().copy_ctor();
                    payload.set(0, stack);
                    // `log := .missing`, `setState`'s default.
                    rt.call_values(set_state, vec![Value::Obj(persistent.to_owned()), Value::Obj(env.clone()), Value::Obj(payload), Value::Obj(Obj::scalar(0))]).unwrap()
                };
                for (top, top0) in [(&empty, &empty), (&below, &below), (&top, &below), (&below, &top), (&top, &independent)] {
                    for depth in 0..=3 {
                        let maps: Vec<_> = (0..depth).map(|i| if i == 0 { top } else { &below }).collect();
                        let env = with_stack(rt, &maps);
                        for depth0 in 0..=1 {
                            let env0 = with_stack(rt, &vec![top0; depth0]);
                            let expected = rt.call_values(pure, vec![Value::Obj(env0.clone()), Value::Obj(env.clone())]).unwrap();
                            let actual = added_instances_of(rt, env0.borrow(), env.borrow()).unwrap();
                            let (e, a) = (expected.borrow(), actual.borrow().erase());
                            assert_eq!(e.array_size(), a.array_size());
                            for i in 0..e.array_size() {
                                let (x, y) = (e.array_get(i), a.array_get(i));
                                assert!(lean_rt::name::eq(x.field(0).downcast().expect("instance name"), y.field(0).downcast().expect("instance name")));
                                assert!(x.field(1).same(y.field(1)));
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
}
