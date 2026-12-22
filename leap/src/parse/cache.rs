//! Dependency parser tables and their compiled graph. Thunks are numbered so their sharing and cycles survive
//! serialization; expressions refer to the dependency snapshot's fixed base or to a serialized persisted-expression
//! payload (when the dependency snapshot loads constants lazily on demand).
use super::eval::{Head, Th, Thunk, V};
use super::parsers::Parsers;
use super::stx::Stx;
use crate::env::{Const, Env, Kind, Store};
use crate::expr::Expr;
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;

#[derive(Clone, Copy, Serialize, Deserialize)]
enum StoredExpr {
    Fixed(u32),
    Persisted(u32),
}

#[derive(Serialize, Deserialize)]
enum Value {
    Nat(u64), Str(std::sync::Arc<str>), Name(Name), P(u32), Fn(u32), PInfo(u32), Stx(Stx),
    Clo(Vec<u32>, StoredExpr), App(Head, Vec<u32>), Erased,
}

#[derive(Serialize, Deserialize)]
enum Suspended {
    Val(Value), Lazy(Vec<u32>, StoredExpr), Busy,
}

#[derive(Serialize, Deserialize)]
struct SavedClosures {
    exprs: Vec<u8>,
    closures: Vec<Value>,
    aliases: FxHashMap<Name, Value>,
    thunks: Vec<Suspended>,
}

/// Restore the parser export's interned names and memory-map its tables.
pub fn load_export(path: &Path, names: &mut Names) -> Option<super::state::Export> {
    super::state::Export::open_flat(path, names)
}

pub fn save_export(path: &Path, names: &Names, first_name: usize, export: super::state::Export) -> super::state::Export {
    export.save_flat(path, names, first_name)
}

/// Materialize a base snapshot's parser export with remapped names, extend it with `extra` modules,
/// and return the combined [`super::state::Export`] ready for [`save_export`].
pub(crate) fn extend_export_from_base(
    base_path: &Path,
    base_env_names: usize,
    expected_base_fp: [u8; 32],
    names: &mut Names,
    extra: impl FnOnce(&mut Names) -> Vec<(String, super::state::Module)>,
) -> Option<super::state::Export> {
    super::state::Export::extend_from_flat_base(base_path, base_env_names, expected_base_fp, names, extra)
}

struct Encoder<'a> {
    st: &'a Store,
    ids: FxHashMap<usize, u32>,
    pending: Vec<Th>,
    expr_ids: FxHashMap<Expr, u32>,
    exprs: Vec<Expr>,
}

impl<'a> Encoder<'a> {
    fn new(st: &'a Store) -> Self {
        Self { st, ids: FxHashMap::default(), pending: Vec::new(), expr_ids: FxHashMap::default(), exprs: Vec::new() }
    }
    fn expr(&mut self, e: Expr) -> StoredExpr {
        if !self.st.ex.is_persisted(e) {
            return StoredExpr::Fixed(e.0);
        }
        let next = self.exprs.len() as u32;
        let idx = *self.expr_ids.entry(e).or_insert_with(|| {
            self.exprs.push(e);
            next
        });
        StoredExpr::Persisted(idx)
    }
    fn env(&mut self, env: &[Th]) -> Vec<u32> {
        env.iter().map(|t| {
            let next = self.pending.len() as u32;
            *self.ids.entry(Rc::as_ptr(t) as usize).or_insert_with(|| {
                self.pending.push(t.clone());
                next
            })
        }).collect()
    }
    fn value(&mut self, v: &V) -> Value {
        match v {
            V::Nat(n) => Value::Nat(*n), V::Str(s) => Value::Str(s.clone()), V::Name(n) => Value::Name(*n),
            V::P(p) => Value::P(*p), V::Fn(p) => Value::Fn(*p), V::PInfo(p) => Value::PInfo(*p),
            V::Stx(s) => Value::Stx(s.clone()), V::Erased => Value::Erased,
            V::Clo(env, e) => Value::Clo(self.env(env), self.expr(*e)), V::App(h, env) => Value::App(*h, self.env(env)),
        }
    }
    fn finish(&mut self) -> Vec<Suspended> {
        let mut out = Vec::new();
        while out.len() < self.pending.len() {
            let t = self.pending[out.len()].clone();
            out.push(match &*t.borrow() {
                Thunk::Val(v) => Suspended::Val(self.value(v)),
                Thunk::Lazy(env, e) => Suspended::Lazy(self.env(env), self.expr(*e)),
                Thunk::Busy => Suspended::Busy,
            });
        }
        out
    }
}

fn resolve_expr(e: StoredExpr, exprs: &[Expr]) -> Expr {
    match e {
        StoredExpr::Fixed(raw) => Expr(raw),
        StoredExpr::Persisted(idx) => exprs[idx as usize],
    }
}

fn value(v: Value, thunks: &[Th], exprs: &[Expr]) -> V {
    let env = |ids: Vec<u32>| Rc::new(ids.into_iter().map(|i| thunks[i as usize].clone()).collect());
    match v {
        Value::Nat(n) => V::Nat(n), Value::Str(s) => V::Str(s), Value::Name(n) => V::Name(n),
        Value::P(p) => V::P(p), Value::Fn(p) => V::Fn(p), Value::PInfo(p) => V::PInfo(p),
        Value::Stx(s) => V::Stx(s), Value::Erased => V::Erased,
        Value::Clo(ids, e) => V::Clo(env(ids), resolve_expr(e, exprs)), Value::App(h, ids) => V::App(h, env(ids)),
    }
}

/// Write a dependency-only parser environment before any source module is elaborated. The destination is
/// tied to the dependency snapshot and parser export by the build driver.
pub fn save(path: &Path, st: &Store, first_name: usize, mut ps: Parsers) -> Parsers {
    let closures_blob = encode_closures(st, &ps);
    let (flat, live_lean_handles) = super::flat_parsers::write_parsers(path, &st.names, first_name, &mut ps, &closures_blob);
    ps.swap_flat(flat, live_lean_handles);
    ps.release_dependency_scratch();
    ps
}

#[cfg(test)]
fn save_with(path: &Path, st: &Store, first_name: usize, mut ps: Parsers, after_rename: impl FnOnce()) -> Parsers {
    let closures_blob = encode_closures(st, &ps);
    let (flat, live_lean_handles) = super::flat_parsers::write_parsers_with(path, &st.names, first_name, &mut ps, &closures_blob, after_rename);
    ps.swap_flat(flat, live_lean_handles);
    ps.release_dependency_scratch();
    ps
}

fn encode_closures(st: &Store, ps: &Parsers) -> Vec<u8> {
    let mut encoder = Encoder::new(st);
    let closures = ps.g.closures.iter().map(|v| encoder.value(v)).collect();
    let aliases = ps.aliases.iter().map(|(&n, v)| (n, encoder.value(v))).collect();
    let thunks = encoder.finish();
    let exprs = if encoder.exprs.is_empty() {
        Vec::new()
    } else {
        let dummy: Vec<Const> = encoder.exprs.iter().map(|&ty| Const {
            name: Name::ANON,
            lparams: Vec::new(),
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
        }).collect();
        let refs: Vec<&Const> = dummy.iter().collect();
        crate::build::const_section::write(st, &refs, &Env::new(Vec::new()))
    };
    bincode::serialize(&SavedClosures { exprs, closures, aliases, thunks })
        .expect("serialize parser closures")
}

pub fn load(path: &Path, st: &mut Store) -> Option<Parsers> {
    let (flat, meta) = super::flat_parsers::FlatParsers::open(path, &mut st.names)?;
    let saved: SavedClosures = bincode::deserialize(flat.closures_bytes()).expect("dependency parser closures");
    let exprs: Vec<Expr> = if saved.exprs.is_empty() {
        Vec::new()
    } else {
        let (consts, _, _) = crate::build::const_section::read_all(st, 0, &saved.exprs, &FxHashMap::default(), true);
        consts.into_iter().map(|c| c.ty).collect()
    };
    let thunks: Vec<Th> = saved.thunks.iter().map(|_| Rc::new(RefCell::new(Thunk::Busy))).collect();
    for (t, saved) in thunks.iter().zip(saved.thunks) {
        *t.borrow_mut() = match saved {
            Suspended::Val(v) => Thunk::Val(value(v, &thunks, &exprs)),
            Suspended::Lazy(ids, e) => Thunk::Lazy(Rc::new(ids.into_iter().map(|i| thunks[i as usize].clone()).collect()), resolve_expr(e, &exprs)),
            Suspended::Busy => Thunk::Busy,
        };
    }
    let mut ps = flat.into_parsers(meta);
    ps.g.closures = saved.closures.into_iter().map(|v| value(v, &thunks, &exprs)).collect();
    ps.aliases = saved.aliases.into_iter().map(|(n, v)| (n, value(v, &thunks, &exprs))).collect();
    Some(ps)
}

/// Runtime parser handles belong to this process; their declarations and graph arguments are persistent.
///
/// A shared `parsers-base-*.bin` can hold Lean parsers from any module in the dependency set, whereas a subset
/// build (`leap build Target`, `lake serve`) only loads the target's transitive imports into Lean's runtime.
/// Bind every Lean parser available now (so forked lanes share its handle), and leave any unloaded parser
/// explicitly marked `UNBOUND_LEAN_HANDLE` so it never aliases a stale handle and binds on demand if invoked.
pub fn bind(ps: &mut Parsers, src: &mut super::parsers::Src) {
    let mut apps: Vec<_> = ps.g.lean_apps.iter().map(|(key, &p)| (key.clone(), p)).collect();
    apps.sort_by_key(|(_, p)| *p);
    for ((parser, args), p) in apps {
        match src.lean_eval(parser, &args, &mut ps.g) {
            Ok((h, _)) => ps.g.set_lean_handle(p, h),
            Err(_) => {
                ps.g.set_lean_handle(p, super::engine::UNBOUND_LEAN_HANDLE);
                ps.g.mark_lean_app_pending(p, (parser, args));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parser_export_restores_names_entries_and_visibility() {
        let path = std::env::temp_dir().join(format!("leap-parser-plan-{}", std::process::id()));
        let mut names = Names::new();
        names.of("Snapshot.existing");
        let first = names.len();
        let source = concat!(
            "{\"builtin\":{\"tokens\":[\"sample\"],\"inits\":[],\"kinds\":[]}}\n",
            "{\"module\":[\"Dep\"],\"imports\":[],\"entries\":[{\"parser\":[\"Dep\",7,\"syntax\"],\"cat\":[\"term\"],\"prio\":42,\"scoped\":[\"Dep\"]}]}\n",
            "{\"module\":[\"Project\"],\"imports\":[{\"module\":[\"Dep\"],\"exported\":true}],\"entries\":[]}\n",
        );
        let original = super::super::state::Export::from_jsonl(source, &mut names);
        let original = save_export(&path, &names, first, original);
        let mut restored_names = Names::new();
        restored_names.of("Snapshot.existing");
        let restored = load_export(&path, &mut restored_names).unwrap();
        assert_eq!(restored_names.len(), names.len());
        for i in 0..names.len() {
            assert_eq!(restored_names.display(Name(i as u32)), names.display(Name(i as u32)));
        }
        assert_eq!(restored.builtin(), original.builtin());
        let imports = vec![super::super::state::Import { module: "Project".into(), exported: true, all: false }];
        assert_eq!(restored.parser_sources(&imports, true), original.parser_sources(&imports, true));
        assert_eq!(restored.parser_sources(&imports, false), original.parser_sources(&imports, false));
        for module in original.module_names() {
            assert_eq!(
                bincode::serialize(&restored.materialize_module(module).unwrap()).unwrap(),
                bincode::serialize(&original.materialize_module(module).unwrap()).unwrap()
            );
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn thunk_archive_preserves_shared_environments_and_lazy_expressions() {
        let st = Store::empty();
        let shared = Rc::new(RefCell::new(Thunk::Val(V::Nat(7))));
        let lazy = Rc::new(RefCell::new(Thunk::Lazy(Rc::new(vec![shared.clone()]), Expr(123))));
        let original = V::Clo(Rc::new(vec![shared.clone(), lazy.clone(), shared]), Expr(456));
        let mut encoder = Encoder::new(&st);
        let root = encoder.value(&original);
        let saved = encoder.finish();
        assert_eq!(saved.len(), 2);
        assert!(encoder.exprs.is_empty());
        let bytes = bincode::serialize(&(root, saved)).unwrap();
        let (root, saved): (Value, Vec<Suspended>) = bincode::deserialize(&bytes).unwrap();
        let thunks: Vec<Th> = saved.iter().map(|_| Rc::new(RefCell::new(Thunk::Busy))).collect();
        for (t, saved) in thunks.iter().zip(saved) {
            *t.borrow_mut() = match saved {
                Suspended::Val(v) => Thunk::Val(value(v, &thunks, &[])),
                Suspended::Lazy(ids, e) => Thunk::Lazy(Rc::new(ids.into_iter().map(|i| thunks[i as usize].clone()).collect()), resolve_expr(e, &[])),
                Suspended::Busy => unreachable!(),
            };
        }
        let V::Clo(env, e) = value(root, &thunks, &[]) else { panic!("closure") };
        assert_eq!(e.0, 456);
        assert!(Rc::ptr_eq(&env[0], &env[2]));
        let Thunk::Lazy(captured, e) = &*env[1].borrow() else { panic!("lazy expression") };
        assert_eq!(e.0, 123);
        assert!(Rc::ptr_eq(&env[0], &captured[0]));
    }

    #[test]
    fn parser_cache_roundtrips_persisted_expressions_on_lazy_store() {
        use crate::expr::{E, Node};
        use crate::level::Levels;
        let path = std::env::temp_dir().join(format!("leap-parser-cache-persisted-{}", std::process::id()));
        let mut st = Store::empty();
        st.names.of("Snapshot.existing");
        let first_name = st.names.len();
        let mut ps = Parsers::empty(&mut st.names);
        let sym = st.names.of("MyPkg.myParser");
        let s_id = st.ex.strs.persist_shared("tok".into());
        let c_expr = st.ex.intern_persisted(&st.lv, Node::of(E::Const(sym, Levels(0)))).unwrap();
        let s_expr = st.ex.intern_persisted(&st.lv, Node::of(E::Str(s_id))).unwrap();
        let app_expr = st.ex.intern_persisted(&st.lv, Node::of(E::App(c_expr, s_expr))).unwrap();
        assert!(st.ex.is_persisted(app_expr));
        let lazy_th = Rc::new(RefCell::new(Thunk::Lazy(Rc::new(Vec::new()), s_expr)));
        ps.g.closures.push(V::Clo(Rc::new(vec![lazy_th]), app_expr));
        ps.aliases.insert(sym, V::Clo(Rc::new(Vec::new()), c_expr));
        let _ps = save(&path, &st, first_name, ps);

        // Reload into a fresh store with an empty base and an empty persisted segment (like a lazy deps_snapshot).
        let mut fresh = Store::empty();
        fresh.names.of("Snapshot.existing");
        let restored = load(&path, &mut fresh).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(fresh.names.len(), st.names.len());
        let V::Clo(env, restored_app) = &restored.g.closures[0] else { panic!("restored closure") };
        assert!(fresh.ex.is_persisted(*restored_app));
        let E::App(rf, ra) = fresh.ex.get(*restored_app) else { panic!("restored app") };
        let E::Const(rn, _) = fresh.ex.get(rf) else { panic!("restored const") };
        assert_eq!(fresh.names.display(rn), "MyPkg.myParser");
        let E::Str(rs) = fresh.ex.get(ra) else { panic!("restored str") };
        assert_eq!(&*fresh.ex.strs[rs as usize], "tok");
        let Thunk::Lazy(_, lazy_e) = &*env[0].borrow() else { panic!("restored lazy thunk") };
        assert_eq!(*lazy_e, ra);
        let V::Clo(_, alias_e) = &restored.aliases[&sym] else { panic!("restored alias") };
        assert_eq!(*alias_e, rf);
    }

    #[test]
    fn flat_parsers_roundtrip_nodes_tokens_modules_overrides_lanes_and_resave() {
        use super::super::engine::{Antiquot, Behavior, Category, First, LeanParser, LitInfo, P, PInfo, PpOp, Scoped, Tables, Written};
        use super::super::flat_parsers::PView;
        use super::super::tokens::TokenStr;

        let dir = std::env::temp_dir().join(format!("leap-flat-parsers-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path1 = dir.join("p1.bin");
        let path2 = dir.join("p2.bin");

        let mut st = Store::empty();
        st.names.of("Snap.base");
        let first_name = st.names.len();
        let mut ps = Parsers::empty(&mut st.names);
        let cat_term = st.names.of("term");
        let decl_a = st.names.of("Pkg.a");
        let decl_b = st.names.of("Pkg.b");
        let decl_unsup = st.names.of("Pkg.unsup");
        let decl_lean = st.names.of("Pkg.leanP");
        let ns_sc = st.names.of("Pkg.Scoped");
        let kind_k = st.names.of("Pkg.kind");

        // Populate tokens (header & builtin), kinds, categories, and diverse Graph nodes.
        for tk in ["-", "->", "→", "where", "foo"] {
            ps.builtin.tokens.insert(tk);
        }
        ps.header_tokens.insert("import");
        ps.header_tokens.insert("prelude");
        ps.builtin.kinds.insert(kind_k);

        let p_sym = ps.g.add(P::SymbolNoAntiquot("foo".into()));
        let p_uni = ps.g.add(P::UnicodeSymbolNoAntiquot(Box::new(("→".into(), "->".into()))));
        let p_lit = ps.g.add(P::Lit(Box::new(LitInfo { kind: kind_k, key: "num".into(), desc: "numeral".into() })));
        let p_seq = ps.g.add(P::AndThen(p_sym, p_uni));
        let p_set_ex = ps.g.add(P::SetExpected(vec!["a".into(), "b".into()].into(), p_seq));
        let p_forb = ps.g.add(P::WithForbiddens(vec!["end".into()].into(), p_set_ex));
        let p_trail = ps.g.add(P::TrailingNode { kind: kind_k, prec: 65, lhs_prec: 64, p: p_lit, inner: p_forb });
        let p_antiq = ps.g.add(P::WithAntiquot(p_sym, p_trail, Antiquot::TakeLongest));
        let p_pp = ps.g.add(P::PpWrap(PpOp::RealGroup, p_antiq));
        let p_unsup = ps.g.add(P::Unsupported(decl_unsup));
        let lean_info = Rc::new(PInfo { first: First::Tokens(vec![TokenStr::new("foo")]), tokens: vec![TokenStr::new("foo")], kinds: vec![kind_k] });
        let p_lean = ps.g.add(P::Lean(7, decl_lean, lean_info.clone()));
        let p_mk = ps.g.add(P::Mk(p_sym, lean_info));

        ps.g.symbol_insert(p_sym, Written { sym: " foo ".into(), ascii: None, preserve: false });
        ps.g.symbol_insert(p_uni, Written { sym: " → ".into(), ascii: Some(" -> ".into()), preserve: true });
        ps.g.decl_node_insert(p_unsup, decl_unsup);
        ps.g.decl_node_insert(p_lean, decl_lean);
        ps.g.lean_app_insert((LeanParser::Declaration(decl_lean), vec![p_sym]), p_lean);
        ps.g.decl_insert(decl_a, p_pp);
        ps.g.decl_insert(decl_b, p_mk);
        ps.g.alias_insert(decl_a, Some(p_pp));
        ps.g.info(p_pp);
        ps.g.info(p_mk);

        let mut ct = Category { decl: cat_term, behavior: Behavior::Both, tables: Tables::default(), antiquot: p_sym, decls: Default::default() };
        ct.add(decl_a, true, p_pp, 100, &First::Tokens(vec![TokenStr::new("foo")]));
        ps.builtin.cats.insert(cat_term, ct.into());

        // Add compiled dependency module + decl + dependencies via Parsers API.
        let mut export = super::super::state::Export::default();
        export.add("Dep.Mod".into(), super::super::state::Module {
            imports: vec![],
            entries: vec![
                (None, super::super::state::Entry::Token("depTok".into())),
                (None, super::super::state::Entry::Kind(decl_b)),
                (Some(ns_sc), super::super::state::Entry::Token("scopedTok".into())),
            ],
        });
        ps.dependencies(&export);
        {
            let mut tables = super::super::parsers::PlainStore { st: &mut st, env: &Env::new(Vec::new()), ns: &super::super::parsers::TopScope };
            let mut src = super::super::parsers::Src::new(&mut tables, None);
            ps.compile_module(&mut src, &export, "Dep.Mod");
        }

        // Save (cold -> swapped to flat) and verify live P::Lean handle survived cold swap.
        let ps_after_save = save(&path1, &st, first_name, ps);
        assert!(matches!(ps_after_save.g.node_view(p_lean), PView::Lean(7, d, _) if d == decl_lean));
        assert!(ps_after_save.builtin.tokens.contains("->"));
        assert!(ps_after_save.builtin.kinds.contains(&kind_k));
        assert!(ps_after_save.header_tokens.contains("import"));

        // Load into a fresh Store and verify every flat lookup.
        let mut fresh = Store::empty();
        fresh.names.of("Snap.base");
        let mut restored = load(&path1, &mut fresh).unwrap();
        assert_eq!(fresh.names.len(), st.names.len());
        assert_eq!(restored.builtin.tokens.longest_match(b"->x", 0), Some(2));
        assert_eq!(restored.header_tokens.longest_match(b"import Foo", 0), Some(6));
        assert!(restored.builtin.kinds.contains(&kind_k));
        assert_eq!(&*restored.builtin.cats[&cat_term].tables.leading_table["foo"], &[(p_pp, 100)]);
        assert_eq!(restored.g.decl_get(&decl_a), Some(p_pp));
        assert_eq!(restored.g.alias_get(&decl_a), Some(Some(p_pp)));
        assert_eq!(restored.g.decl_node_get(p_unsup), Some(decl_unsup));
        assert!(restored.g.has_unsupported_decl_hole(decl_unsup));
        assert_eq!(restored.g.unsupported_decl_holes(decl_unsup), vec![p_unsup]);
        assert_eq!(restored.g.symbol_get(p_uni).unwrap().ascii.as_deref(), Some(" -> "));
        assert!(restored.g.symbol_get(p_uni).unwrap().preserve);
        assert_eq!(restored.g.info_cached(p_mk).kinds, vec![kind_k]);
        let mut cached_toks = Vec::new();
        restored.g.for_each_info_cached_token(p_mk, |t| cached_toks.push(t.to_owned()));
        assert_eq!(cached_toks, vec!["foo"]);

        // Test TokenTable flat overlay + removal.
        let mut tok_layer = restored.builtin.tokens.clone();
        assert!(tok_layer.shares_root(&restored.builtin.tokens));
        tok_layer.insert("-->");
        assert!(!tok_layer.shares_root(&restored.builtin.tokens));
        assert_eq!(tok_layer.longest_match(b"-->x", 0), Some(3));
        tok_layer.remove("->");
        assert_eq!(tok_layer.longest_match(b"->x", 0), Some(1));
        assert_eq!(restored.builtin.tokens.longest_match(b"->x", 0), Some(2));

        // Test applying flat-backed dependency module into a Scope.
        {
            let mut tables = super::super::parsers::PlainStore { st: &mut fresh, env: &Env::new(Vec::new()), ns: &super::super::parsers::TopScope };
            let mut src = super::super::parsers::Src::new(&mut tables, None);
            let mut scope = restored.scope(&mut src, &export, &[super::super::state::Import { module: "Dep.Mod".into(), exported: true, all: false }], true);
            assert!(scope.tokens.contains("depTok"));
            assert!(scope.kinds.contains(&decl_b));
            assert!(!scope.tokens.contains("scopedTok"));
            scope.activate(ns_sc);
            assert!(scope.tokens.contains("scopedTok"));
        }

        // Test P::Lean handle rebind + non-lane override of flat unsupported hole + resave.
        restored.g.set_lean_handle(p_lean, 99);
        assert!(matches!(restored.g.node_view(p_lean), PView::Lean(99, _, _)));
        restored.g.set(p_unsup, P::Alias(p_sym));
        assert!(!restored.g.has_unsupported_decl_hole(decl_unsup));
        assert_eq!(restored.g.info(p_unsup).tokens, vec![TokenStr::new("foo")]);

        let resaved = save(&path2, &fresh, first_name, restored);
        assert!(matches!(resaved.g.node_view(p_lean), PView::Lean(99, _, _)));
        let mut fresh2 = Store::empty();
        fresh2.names.of("Snap.base");
        let mut restored2 = load(&path2, &mut fresh2).unwrap();
        assert!(!restored2.g.has_unsupported_decl_hole(decl_unsup));
        assert!(matches!(restored2.g.node_view(p_lean), PView::Lean(h, _, _) if h == super::super::engine::UNBOUND_LEAN_HANDLE));
        // Test lane-mode isolation on top of flat backing.
        restored2.layer_for_lane();
        let lane_sym = restored2.g.add(P::SymbolNoAntiquot("laneTok".into()));
        restored2.g.set(p_sym, P::Alias(lane_sym));
        assert_eq!(restored2.g.info(p_sym).tokens, vec![TokenStr::new("laneTok")]);
        restored2.g.decl_remove(&decl_a);
        assert_eq!(restored2.g.decl_get(&decl_a), None);

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn write_parsers_maps_own_inode_when_overwritten_after_rename() {
        use super::super::engine::{Arg, Ctx, Engine, First, Interp, LeanParser, P, PInfo, Pid, St};

        struct MockInterp {
            names: Names,
            ran_handles: Vec<u32>,
        }
        impl Interp for MockInterp {
            fn names(&self) -> &Names { &self.names }
            fn names_mut(&mut self) -> &mut Names { &mut self.names }
            fn pred(&mut self, _: &V, _: Arg) -> Result<bool, String> { Ok(true) }
            fn is_parser_decl(&mut self, _: Name) -> bool { false }
            fn resolve_parser(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
            fn resolve_namespace(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
            fn lean_run(
                &mut self,
                h: u32,
                _: &str,
                _: &Ctx,
                _: &mut St,
                _: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St),
            ) -> Result<(), String> {
                self.ran_handles.push(h);
                Ok(())
            }
            fn runs_lean(&self) -> bool { true }
        }

        let path = std::env::temp_dir().join(format!("leap-flat-parsers-race-{}", std::process::id()));
        let _ = std::fs::remove_file(&path);

        let mut st_a = Store::empty();
        st_a.names.of("Snap.base");
        let first_name = st_a.names.len();
        let mut ps_a = Parsers::empty(&mut st_a.names);
        let decl_a = st_a.names.of("Pkg.parserA");
        let lean_decl_a = st_a.names.of("Pkg.leanA");
        let sym_a = ps_a.g.add(P::SymbolNoAntiquot("tokA".into()));
        let lean_a = ps_a.g.add(P::Lean(11, lean_decl_a, Rc::new(PInfo::new(First::Unknown, Vec::new()))));
        ps_a.g.decl_insert(decl_a, sym_a);
        ps_a.g.lean_apps.insert((LeanParser::Declaration(lean_decl_a), Vec::new()), lean_a);
        ps_a.builtin.tokens.insert("tokA");

        let mut st_b = Store::empty();
        st_b.names.of("Snap.base");
        let mut ps_b = Parsers::empty(&mut st_b.names);
        let decl_b = st_b.names.of("Pkg.parserB");
        let lean_decl_b = st_b.names.of("Pkg.leanB");
        let sym_b = ps_b.g.add(P::SymbolNoAntiquot("tokB".into()));
        let lean_b = ps_b.g.add(P::Lean(22, lean_decl_b, Rc::new(PInfo::new(First::Unknown, Vec::new()))));
        ps_b.g.decl_insert(decl_b, sym_b);
        ps_b.g.lean_apps.insert((LeanParser::Declaration(lean_decl_b), Vec::new()), lean_b);
        ps_b.builtin.tokens.insert("tokB");

        let mut ps_b_saved = None;
        let ps_a_saved = save_with(&path, &st_a, first_name, ps_a, || {
            ps_b_saved = Some(save(&path, &st_b, first_name, ps_b));
        });
        let ps_b_saved = ps_b_saved.expect("writer B ran between rename and map");

        let run_one = |ps: &Parsers, p: Pid, input: &str| -> (bool, Vec<u32>) {
            let mut interp = MockInterp { names: Names::new(), ran_handles: Vec::new() };
            let mut eng = Engine::new(&ps.g, &mut interp, &ps.k, input, &[0], ps.antiquot_expr);
            let ctx = Ctx {
                scope: std::sync::Arc::new(ps.builtin.clone()),
                prec: 0,
                forbidden: Rc::new(Vec::new()),
                quot_depth: 0,
                suppress_inside_quot: false,
                saved_pos: None,
                opened: Rc::new(Vec::new()),
                verso: false,
                verso_module: None,
            };
            let mut st = St::new(input.len(), 0);
            eng.run(p, &ctx, &mut st);
            (!st.has_error(), interp.ran_handles)
        };

        // Writer A keeps its own inode and executes A's parser & Lean handle, not B's.
        assert_eq!(ps_a_saved.g.decl_get(&decl_a), Some(sym_a));
        assert!(run_one(&ps_a_saved, sym_a, "tokA").0);
        assert!(!run_one(&ps_a_saved, sym_a, "tokB").0);
        assert_eq!(run_one(&ps_a_saved, lean_a, "").1, vec![11]);

        // Writer B runs B's parser & Lean handle.
        assert_eq!(ps_b_saved.g.decl_get(&decl_b), Some(sym_b));
        assert!(run_one(&ps_b_saved, sym_b, "tokB").0);
        assert!(!run_one(&ps_b_saved, sym_b, "tokA").0);
        assert_eq!(run_one(&ps_b_saved, lean_b, "").1, vec![22]);

        // A fresh reader at `path` sees B, the last complete publication.
        let mut fresh = Store::empty();
        fresh.names.of("Snap.base");
        let reader = load(&path, &mut fresh).expect("load latest parsers");
        let r_decl_b = fresh.names.of("Pkg.parserB");
        let r_sym_b = reader.g.decl_get(&r_decl_b).expect("reader has B decl");
        assert!(run_one(&reader, r_sym_b, "tokB").0);
        assert!(!run_one(&reader, r_sym_b, "tokA").0);
        assert!(reader.builtin.tokens.contains("tokB"));
        assert!(!reader.builtin.tokens.contains("tokA"));

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn bind_skips_unloaded_lean_parsers_and_binds_lazily_without_aliasing() {
        use super::super::engine::{Ctx, Engine, First, Interp, LeanParser, P, PInfo, Pid, St, UNBOUND_LEAN_HANDLE};
        use super::super::eval::NsScope;
        use super::super::flat_parsers::PView;
        use super::super::parsers::{Host, Src};

        struct StubHost<'a> {
            st: &'a mut Store,
            env: Env,
            available: FxHashMap<Name, u32>,
        }
        impl NsScope for StubHost<'_> {
            fn current(&self) -> Name { Name::ANON }
            fn opened(&self) -> Vec<Name> { Vec::new() }
            fn is_namespace(&self, _: Name) -> bool { false }
        }
        impl Host for StubHost<'_> {
            fn names(&self) -> &Names { &self.st.names }
            fn names_mut(&mut self) -> &mut Names { &mut self.st.names }
            fn ex(&self) -> &crate::expr::Exprs { &self.st.ex }
            fn env(&self) -> &Env { &self.env }
            fn env_get(&self, n: Name) -> Option<&crate::env::Const> { self.env.get(self.st, n) }
            fn resolve_global(&mut self, _: Name, _: &[Name]) -> Vec<(Name, Vec<Name>)> { Vec::new() }
            fn runs_lean(&self) -> bool { true }
            fn lean_eval(&mut self, parser: LeanParser, _: &[Pid], _: &mut super::super::engine::Graph) -> Result<(u32, PInfo), String> {
                if let Some(&h) = self.available.get(&parser.name()) {
                    Ok((h, PInfo::new(First::Unknown, Vec::new())))
                } else {
                    Err(format!("no IR for parser {}", self.st.names.display(parser.name())))
                }
            }
            fn lean_run(&mut self, _: u32, _: &str, _: &Ctx, _: &mut St, _: &mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
                Ok(())
            }
        }
        struct RecordingInterp<'a> {
            names: &'a mut Names,
            ran_handles: Vec<u32>,
        }
        impl Interp for RecordingInterp<'_> {
            fn names(&self) -> &Names { self.names }
            fn names_mut(&mut self) -> &mut Names { self.names }
            fn pred(&mut self, _: &V, _: super::super::engine::Arg) -> Result<bool, String> { Ok(false) }
            fn is_parser_decl(&mut self, _: Name) -> bool { false }
            fn resolve_parser(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
            fn resolve_namespace(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
            fn lean_run(&mut self, h: u32, _: &str, _: &Ctx, _: &mut St, _: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
                self.ran_handles.push(h);
                Ok(())
            }
            fn runs_lean(&self) -> bool { true }
        }

        let dir = std::env::temp_dir().join(format!("leap-lazy-lean-bind-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("parsers-base.bin");

        let mut st = Store::empty();
        st.names.of("Snap.base");
        let first_name = st.names.len();
        let mut ps = Parsers::empty(&mut st.names);
        let decl_loaded = st.names.of("Mathlib.loadedParser");
        let decl_unloaded = st.names.of("Mathlib.Tactic.subscript");
        let decl_missing = st.names.of("Mathlib.missingParser");
        let p_loaded = ps.g.add(P::Lean(1, decl_loaded, Rc::new(PInfo::new(First::Unknown, Vec::new()))));
        let p_unloaded = ps.g.add(P::Lean(2, decl_unloaded, Rc::new(PInfo::new(First::Unknown, Vec::new()))));
        let p_missing = ps.g.add(P::Lean(3, decl_missing, Rc::new(PInfo::new(First::Unknown, Vec::new()))));
        ps.g.lean_apps.insert((LeanParser::Declaration(decl_loaded), Vec::new()), p_loaded);
        ps.g.lean_apps.insert((LeanParser::Declaration(decl_unloaded), Vec::new()), p_unloaded);
        ps.g.lean_apps.insert((LeanParser::Declaration(decl_missing), Vec::new()), p_missing);
        let _ = save(&path, &st, first_name, ps);

        // Reload in a subset build that only loaded `decl_loaded` (not `decl_unloaded` or `decl_missing`).
        let mut fresh = Store::empty();
        fresh.names.of("Snap.base");
        let mut restored = load(&path, &mut fresh).expect("load parsers-base");
        let f_loaded = fresh.names.of("Mathlib.loadedParser");
        let f_unloaded = fresh.names.of("Mathlib.Tactic.subscript");
        let f_missing = fresh.names.of("Mathlib.missingParser");

        // Fresh load never exposes stale handles from the saving process.
        assert!(matches!(restored.g.node_view(p_loaded), PView::Lean(h, _, _) if h == UNBOUND_LEAN_HANDLE));
        assert!(matches!(restored.g.node_view(p_unloaded), PView::Lean(h, _, _) if h == UNBOUND_LEAN_HANDLE));

        let mut avail = FxHashMap::default();
        avail.insert(f_loaded, 41);
        {
            let mut host = StubHost { st: &mut fresh, env: Env::new(Vec::new()), available: avail };
            let mut src = Src::new(&mut host, None);
            bind(&mut restored, &mut src);
        }
        assert!(matches!(restored.g.node_view(p_loaded), PView::Lean(41, _, _)));
        assert!(matches!(restored.g.node_view(p_unloaded), PView::Lean(h, _, _) if h == UNBOUND_LEAN_HANDLE));
        assert!(matches!(restored.g.node_view(p_missing), PView::Lean(h, _, _) if h == UNBOUND_LEAN_HANDLE));

        let run_pid = |ps: &Parsers, names: &mut Names, p: Pid| {
            let mut interp = RecordingInterp { names, ran_handles: Vec::new() };
            let mut eng = Engine::new(&ps.g, &mut interp, &ps.k, "", &[0], ps.antiquot_expr);
            let ctx = Ctx {
                scope: std::sync::Arc::new(ps.builtin.clone()),
                prec: 0,
                forbidden: Rc::new(Vec::new()),
                quot_depth: 0,
                suppress_inside_quot: false,
                saved_pos: None,
                opened: Rc::new(Vec::new()),
                verso: false,
                verso_module: None,
            };
            let mut s = St::new(0, 0);
            eng.run(p, &ctx, &mut s);
            (s.has_error(), eng.needed_lean_binds, eng.lean_error, interp.ran_handles)
        };

        // Already-bound parser runs directly with its new handle.
        let (has_err, needed, lean_err, handles) = run_pid(&restored, &mut fresh.names, p_loaded);
        assert!(!has_err && needed.is_empty() && lean_err.is_none() && handles == vec![41]);

        // Unbound parser requests lazy binding in lane mode without mutating stale handles.
        restored.layer_for_lane();
        let (has_err, needed, lean_err, handles) = run_pid(&restored, &mut fresh.names, p_unloaded);
        assert!(has_err && needed == vec![p_unloaded] && lean_err.is_none() && handles.is_empty());

        // Once IR becomes available, `bind_lean_pid` binds it in lane mode and retry runs the new handle.
        let mut avail2 = FxHashMap::default();
        avail2.insert(f_unloaded, 77);
        {
            let mut host = StubHost { st: &mut fresh, env: Env::new(Vec::new()), available: avail2 };
            let mut src = Src::new(&mut host, None);
            restored.bind_lean_pid(&mut src, p_unloaded).expect("lazy bind succeeds");
        }
        let (has_err, needed, lean_err, handles) = run_pid(&restored, &mut fresh.names, p_unloaded);
        assert!(!has_err && needed.is_empty() && lean_err.is_none() && handles == vec![77]);

        // Truly missing IR fails cleanly on lazy bind and terminates retry with a clean parse error.
        let (has_err, needed, lean_err, _) = run_pid(&restored, &mut fresh.names, p_missing);
        assert!(has_err && needed == vec![p_missing] && lean_err.is_none());
        {
            let mut host = StubHost { st: &mut fresh, env: Env::new(Vec::new()), available: FxHashMap::default() };
            let mut src = Src::new(&mut host, None);
            let err = restored.bind_lean_pid(&mut src, p_missing).unwrap_err();
            assert_eq!(err.0, f_missing);
            assert!(err.1.contains("no IR for parser"));
        }
        let (has_err, needed, lean_err, handles) = run_pid(&restored, &mut fresh.names, p_missing);
        assert!(has_err && needed.is_empty() && handles.is_empty());
        assert!(lean_err.is_some_and(|(d, m)| d == f_missing && m.contains("no IR for parser")));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
