//! Rust <-> `LeapServer.lean` bridge for LSP interactive requests (hover, go-to-definition,
//! plainGoal / plainTermGoal, completion, and `$/lean/rpc/*`).
#![forbid(unsafe_code)]
use super::lend::Lend as _;
use super::{MetaHost, env, fun, syntax};
use crate::core::Core;
use crate::elab::info_tree::LeanTree;
use crate::name::Name;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::{Obj, Ref};
use lean_rt::typed::{Erased, Value};
use lean_rt::view::{Array, Nat, Prod, Str};
use lean_rt::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

/// A string argument.
fn string(s: &str) -> Value {
    Value::Obj(Obj::<Str>::string_of(s).erase())
}

/// A borrowed object argument, held for the call.
fn held(o: Ref<'_>) -> Value {
    Value::Obj(o.to_owned())
}

/// A `Nat` argument.
fn nat(n: usize) -> Value {
    Value::Obj(Obj::<Nat>::small(n).erase())
}

/// An `Array` argument of the borrowed objects `os`.
fn array(os: &[Ref<'_>]) -> Value {
    Value::Obj(Obj::array_of(os.iter().map(|&o| o.to_owned())).erase())
}

fn call_pure<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: Vec<Value>) -> Result<Obj, String> {
    let f = fun(rt, name);
    rt.call_values(f, args).map_err(|Trap(t)| format!("{name}: {t}"))
}

fn call_io<C: Core>(rt: &mut Rt<H<C>>, name: &str, mut args: Vec<Value>) -> Result<Obj, String> {
    let saved = if rt.host.sync.versions.is_empty() {
        let m_saved = rt.elab().m.save();
        let env_saved = rt.elab().m.environment_checkpoint();
        let aux_len = rt.elab().aux_decls.len();
        let compile_len = rt.elab().compile_queue.len();
        let entries_len = rt.elab().new_entries.len();
        let _ = super::state::record_base(rt).map_err(|Trap(t)| format!("{name}: {t}"))?;
        Some((m_saved, env_saved, aux_len, compile_len, entries_len))
    } else {
        None
    };
    let res = (|| {
        let f = fun(rt, name);
        args.push(Value::Obj(Obj::scalar(0)));
        let out = rt.call_values(f, args).map_err(|Trap(t)| format!("{name}: {t}"))?;
        if out.borrow().tag() != 0 {
            let error = out.borrow().field(0).to_owned();
            let msg = rt.call_values(rt.host.fns.io_error_to_string, vec![Value::Obj(error)])
                .map_err(|Trap(t)| format!("{name} error format: {t}"))?;
            return Err(msg.borrow().str().to_owned());
        }
        Ok(out.borrow().field(0).to_owned())
    })();
    if let Some((m_saved, env_saved, aux_len, compile_len, entries_len)) = saved {
        rt.host.sync.clear();
        let elab = rt.elab();
        let dropped: Vec<crate::name::Name> = elab.aux_decls[aux_len.min(elab.aux_decls.len())..]
            .iter()
            .map(|d| d.name)
            .collect();
        for &name in &dropped {
            elab.branch_decls.remove(&name);
        }
        elab.aux_decls.truncate(aux_len);
        if !dropped.is_empty() {
            elab.m.retract_pending_decide(&dropped);
        }
        elab.compile_queue.truncate(compile_len);
        elab.new_entries.truncate(entries_len);
        elab.m.restore_environment(&env_saved);
        elab.m.restore(m_saved);
    }
    res
}

pub(crate) fn mk_file_map<C: Core>(rt: &mut Rt<H<C>>, src: &str) -> Result<Obj, String> {
    call_pure(rt, "LeapServer.mkFileMap", vec![string(src)])
}

pub(crate) fn parse_init_params<C: Core>(rt: &mut Rt<H<C>>, json: &str) -> Result<Obj, String> {
    call_io(rt, "LeapServer.parseInitParams", vec![string(json)])
}

pub(crate) fn msg_to_interactive_diag<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: Ref<'_>,
    msg: Ref<'_, lean::BaseMessage<lean::MessageData>>,
    has_widgets: bool,
) -> Result<Obj, String> {
    call_io(rt, "LeapServer.msgToInteractiveDiag", vec![held(file_map), held(msg.erase()), Value::Scalar(has_widgets as u64)])
}

pub(crate) fn mk_snap_input<C: Core>(
    rt: &mut Rt<H<C>>,
    stx: Ref<'_>,
    end_pos: usize,
    env_obj: Ref<'_>,
    trees: &[LeanTree],
) -> Result<Obj, String> {
    let trees: Vec<_> = trees.iter().map(|t| t.0.borrow().erase()).collect();
    call_pure(rt, "LeapServer.mkSnapInput", vec![held(stx), nat(end_pos), held(env_obj), array(&trees)])
}

pub(crate) fn mk_sticky_diag<C: Core>(rt: &mut Rt<H<C>>, file_map: Ref<'_>, msg: &str) -> Result<Obj, String> {
    call_pure(rt, "LeapServer.mkStickyDiag", vec![held(file_map), string(msg)])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_document<C: Core>(
    rt: &mut Rt<H<C>>,
    uri: &str,
    mod_name: &str,
    version: i64,
    file_map: Ref<'_>,
    header: Ref<'_>,
    snaps: &[Ref<'_>],
    diags: &[Ref<'_>],
    sticky_diags: &[Ref<'_>],
) -> Result<Obj, String> {
    let module = Value::Obj(Obj::<lean::Name>::of_str(mod_name).erase());
    let version = version.max(0) as usize;
    call_io(rt, "LeapServer.buildDocument", vec![
        string(uri), module, nat(version), held(file_map), held(header), array(snaps), array(diags), array(sticky_diags),
    ])
}

pub(crate) fn rpc_connect<C: Core>(rt: &mut Rt<H<C>>, session_id: u64, init_params: Ref<'_>) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.rpcConnect", vec![Value::Scalar(session_id), held(init_params)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn rpc_keep_alive<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    call_io(rt, "LeapServer.rpcKeepAlive", vec![string(params_json)]).map(drop)
}

pub(crate) fn rpc_release<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    call_io(rt, "LeapServer.rpcRelease", vec![string(params_json)]).map(drop)
}

pub(crate) fn handle_hover<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handleHover", doc, init_params, params_json)
}

pub(crate) fn handle_definition<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: Ref<'_>,
    init_params: Ref<'_>,
    kind: usize,
    params_json: &str,
) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.handleDefinition", vec![held(doc), held(init_params), nat(kind), string(params_json)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_plain_goal<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handlePlainGoal", doc, init_params, params_json)
}

pub(crate) fn handle_plain_term_goal<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handlePlainTermGoal", doc, init_params, params_json)
}

pub(crate) fn handle_rpc_call<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handleRpcCall", doc, init_params, params_json)
}

pub(crate) fn handle_json_request<C: Core>(
    rt: &mut Rt<H<C>>,
    fn_name: &str,
    doc: Ref<'_>,
    init_params: Ref<'_>,
    params_json: &str,
) -> Result<String, String> {
    let out = call_io(rt, fn_name, vec![held(doc), held(init_params), string(params_json)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn collect_snap_refs<C: Core>(rt: &mut Rt<H<C>>, file_map: Ref<'_>, snap: Ref<'_>) -> Result<Obj, String> {
    call_io(rt, "LeapServer.collectSnapRefs", vec![held(file_map), held(snap)])
}

pub(crate) fn encode_module_refs<C: Core>(
    rt: &mut Rt<H<C>>,
    version: i64,
    mod_name: &str,
    header: Ref<'_>,
    parts: &[Ref<'_>],
) -> Result<String, String> {
    let out = call_io(
        rt,
        "LeapServer.encodeModuleRefs",
        vec![nat(version.max(0) as usize), string(mod_name), held(header), array(parts)],
    )?;
    Ok(out.borrow().str().to_owned())
}

/// Lazy index over imported declarations for fast LSP `textDocument/completion`: every constant before the current
/// module's own, the dependency snapshot's and the workspace modules' the file imports (restored after the snapshot).
/// Indexed once per worker on its first completion request, and again when the file's imports change, so qualified
/// (`Nat.add_`) and dot (`n.su`) queries do O(1) prefix lookups instead of scanning all constants and calling `whnf`
/// on every header declaration in interpreted Lean.
pub(super) struct CompletionIndex {
    imports_end: usize,
    by_prefix: FxHashMap<Name, Vec<Name>>,
    all_decls: Vec<Name>,
}

/// The position of the current module's first constant: the constants before it are the imports'.
fn imports_end<C: Core>(rt: &mut Rt<H<C>>) -> usize {
    let m = &rt.elab().m;
    let env = m.env();
    (env.imported_len()..env.len()).find(|&i| m.module_of(env.name_at(i)).is_none()).unwrap_or(env.len())
}

impl CompletionIndex {
    fn build<C: Core>(rt: &mut Rt<H<C>>, imports_end: usize) -> Self {
        let m = &rt.elab().m;
        let env = m.env();
        let names = &m.st_ref().names;
        let mut by_prefix: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
        let mut all_decls = Vec::with_capacity(imports_end / 2);
        for i in 0..imports_end {
            let n = env.name_at(i);
            if names.is_internal(n) || names.last_str(n).is_none() {
                continue;
            }
            let prefix = names.prefix(n);
            by_prefix.entry(prefix).or_default().push(n);
            all_decls.push(n);
        }
        Self { imports_end, by_prefix, all_decls }
    }
}

fn ensure_completion_index<C: Core>(rt: &mut Rt<H<C>>) -> CompletionIndex {
    let end = imports_end(rt);
    if let Some(index) = rt.host.completion_index.take()
        && index.imports_end == end
    {
        return index;
    }
    CompletionIndex::build(rt, end)
}

/// Case-insensitive subsequence match matching `Lean.String.charactersIn`.
fn characters_in(pattern: &str, text: &str) -> bool {
    if pattern.is_empty() {
        return true;
    }
    if pattern.is_ascii() && text.is_ascii() {
        let p = pattern.as_bytes();
        let t = text.as_bytes();
        let mut ti = 0;
        for &pb in p {
            let lo = pb.to_ascii_lowercase();
            let hi = pb.to_ascii_uppercase();
            while ti < t.len() && t[ti] != lo && t[ti] != hi {
                ti += 1;
            }
            if ti == t.len() {
                return false;
            }
            ti += 1;
        }
        return true;
    }
    let mut t_chars = text.chars().map(|c| c.to_lowercase());
    'outer: for pc in pattern.chars() {
        let mut p_low = pc.to_lowercase();
        let first = p_low.next();
        let second = p_low.next();
        for mut tc in t_chars.by_ref() {
            if tc.next() == first && tc.next() == second {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

/// Relevance tier for ordering completion candidates (lower is better).
fn match_rank(pattern: &str, leaf: &str) -> u8 {
    if pattern.is_empty() {
        return 0;
    }
    if leaf == pattern {
        return 0;
    }
    if leaf.starts_with(pattern) {
        return 1;
    }
    if leaf.len() >= pattern.len()
        && leaf.is_char_boundary(pattern.len())
        && leaf[..pattern.len()].eq_ignore_ascii_case(pattern)
    {
        return 2;
    }
    if leaf.contains(pattern) {
        return 3;
    }
    if pattern.is_ascii()
        && leaf.is_ascii()
        && leaf
            .as_bytes()
            .windows(pattern.len())
            .any(|w| w.eq_ignore_ascii_case(pattern.as_bytes()))
    {
        return 4;
    }
    5
}

fn read_name_array<C: Core>(h: &mut MetaHost<C>, arr: Ref<'_, Array<lean::Name>>) -> Vec<Name> {
    arr.iter().map(|n| syntax::native_name_ref(h, n)).collect()
}

lean_rt::prim! {
    /// `LeapServer.matchIdDecls (namespaces : @& Array (Name × Array Name)) (id : @& Name) (danglingDot : Bool) : BaseIO (Array (Name × Name))`
    fn match_id_decls[C: Core](rt: H<C>, namespaces: Ref, id: Ref, dangling_dot: u8, _w: Erased) -> Obj<Array<Prod<lean::Name, lean::Name>>> {
        let namespaces = namespaces.downcast::<Array<Prod<lean::Name, Array<lean::Name>>>>().map_err(Trap)?;
        let id = id.downcast::<lean::Name>().map_err(Trap)?;
        let ns_list: Vec<(Name, Vec<Name>)> = namespaces.iter()
            .map(|pair| (syntax::native_name_ref(&mut rt.host, pair.fst()), read_name_array(&mut rt.host, pair.snd())))
            .collect();
        let id_name = syntax::native_name_ref(&mut rt.host, id);
        let index = ensure_completion_index(rt);

        let mut matches: FxHashMap<Name, Name> = FxHashMap::default();
        let mut pattern = String::new();
        {
            let names = &mut rt.elab().m.st().names;
            if dangling_dot != 0 {
                for (ns, exs) in &ns_list {
                    let target = if ns.is_anon() {
                        id_name
                    } else if id_name.is_anon() {
                        *ns
                    } else {
                        names.append(*ns, id_name)
                    };
                    if let Some(bucket) = index.by_prefix.get(&target) {
                        for &decl in bucket {
                            if exs.contains(&decl) {
                                continue;
                            }
                            let Some(leaf) = names.last_str(decl) else { continue };
                            let leaf_owned = leaf.to_owned();
                            let label = names.str(Name::ANON, &leaf_owned);
                            matches.entry(decl).or_insert(label);
                        }
                    }
                }
            } else if let Some(s1) = names.last_str(id_name).map(str::to_owned) {
                let p1 = names.prefix(id_name);
                if !p1.is_anon() {
                    for (ns, exs) in &ns_list {
                        let target = if ns.is_anon() { p1 } else { names.append(*ns, p1) };
                        if let Some(bucket) = index.by_prefix.get(&target) {
                            for &decl in bucket {
                                if exs.contains(&decl) {
                                    continue;
                                }
                                let Some(leaf) = names.last_str(decl) else { continue };
                                if characters_in(&s1, leaf) {
                                    let leaf_owned = leaf.to_owned();
                                    let label = names.str(Name::ANON, &leaf_owned);
                                    matches.entry(decl).or_insert(label);
                                }
                            }
                        }
                    }
                } else {
                    for &decl in &index.all_decls {
                        let Some(leaf) = names.last_str(decl) else { continue };
                        if !characters_in(&s1, leaf) {
                            continue;
                        }
                        let mut best: Option<(usize, Name)> = None;
                        for (ns, exs) in &ns_list {
                            if exs.contains(&decl) {
                                continue;
                            }
                            if ns.is_anon() {
                                let parts = names.num_parts(decl);
                                if best.is_none_or(|(bp, _)| parts < bp) {
                                    best = Some((parts, decl));
                                }
                            } else if names.is_prefix_of(*ns, decl)
                                && let Some(stripped) = names.strip_prefix(*ns, decl)
                                && !stripped.is_anon()
                            {
                                let parts = names.num_parts(stripped);
                                if best.is_none_or(|(bp, _)| parts < bp) {
                                    best = Some((parts, stripped));
                                }
                            }
                        }
                        if let Some((_, label)) = best {
                            matches.insert(decl, label);
                        }
                    }
                }
                pattern = s1;
            }
        }
        rt.host.completion_index = Some(index);

        let mut pairs: Vec<(Name, Name)> = matches.into_iter().collect();
        {
            let names = &rt.elab().m.st_ref().names;
            pairs.sort_by(|&(d1, l1), &(d2, l2)| {
                let s1 = names.last_str(l1).unwrap_or("");
                let s2 = names.last_str(l2).unwrap_or("");
                let r1 = if dangling_dot != 0 { 0 } else { match_rank(&pattern, s1) };
                let r2 = if dangling_dot != 0 { 0 } else { match_rank(&pattern, s2) };
                r1.cmp(&r2)
                    .then_with(|| names.num_parts(l1).cmp(&names.num_parts(l2)))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| d1.0.cmp(&d2.0))
            });
        }

        let out: Vec<_> = pairs.into_iter()
            .map(|(decl, label)| Obj::pair(syntax::lean_name_owned(&mut rt.host, decl), syntax::lean_name_owned(&mut rt.host, label)))
            .collect();
        Ok(Obj::array_of(out.into_iter()))
    }
}

lean_rt::prim! {
    /// `LeapServer.matchPrefixDecls (prefixes : @& Array Name) (filter : @& String) : BaseIO (Array Name)`
    fn match_prefix_decls[C: Core](rt: H<C>, prefixes: Ref, filter: Ref, _w: Erased) -> Obj<Array<lean::Name>> {
        let prefixes = prefixes.downcast::<Array<lean::Name>>().map_err(Trap)?;
        let filter = filter.downcast::<Str>().map_err(Trap)?;
        let prefix_list = read_name_array(&mut rt.host, prefixes);
        let filter_str = filter.as_str().to_owned();
        let index = ensure_completion_index(rt);

        let mut seen: FxHashSet<Name> = FxHashSet::default();
        let mut found: Vec<Name> = Vec::new();
        {
            let names = &rt.elab().m.st_ref().names;
            for p in prefix_list {
                if let Some(bucket) = index.by_prefix.get(&p) {
                    for &decl in bucket {
                        if !seen.insert(decl) {
                            continue;
                        }
                        if !filter_str.is_empty() {
                            let Some(leaf) = names.last_str(decl) else { continue };
                            if !characters_in(&filter_str, leaf) {
                                continue;
                            }
                        }
                        found.push(decl);
                    }
                }
            }
            found.sort_by(|&d1, &d2| {
                let s1 = names.last_str(d1).unwrap_or("");
                let s2 = names.last_str(d2).unwrap_or("");
                match_rank(&filter_str, s1)
                    .cmp(&match_rank(&filter_str, s2))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| d1.0.cmp(&d2.0))
            });
        }
        rt.host.completion_index = Some(index);

        let out: Vec<_> = found.into_iter().map(|decl| syntax::lean_name_owned(&mut rt.host, decl)).collect();
        Ok(Obj::array_of(out.into_iter()))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("LeapServer.matchIdDecls", match_id_decls::<C>());
    rt.over_typed("LeapServer.matchPrefixDecls", match_prefix_decls::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completion_characters_in_and_rank() {
        assert!(characters_in("", "anything"));
        assert!(characters_in("add_", "add_assoc"));
        assert!(characters_in("add_", "lt_sub_iff_add_lt"));
        assert!(characters_in("Add", "add_comm"));
        assert!(!characters_in("add_z", "add_comm"));
        assert!(match_rank("add_", "add_assoc") < match_rank("add_", "lt_sub_iff_add_lt"));
        assert!(match_rank("add_", "add_assoc") < match_rank("add_", "pow_add_one'"));
        assert_eq!(match_rank("add", "add"), 0);
        assert_eq!(match_rank("add_", "add_comm"), 1);
        assert_eq!(match_rank("ADD_", "add_comm"), 2);
        assert_eq!(match_rank("add_", "pow_add_one'"), 3);
        assert_eq!(match_rank("add_", "lt_sub_iff_add_lt"), 3);
        assert_eq!(match_rank("add_", "a_d_d_x"), 5);
    }
}
