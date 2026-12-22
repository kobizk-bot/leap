//! The parser state of an environment (`Lean/Parser/Extension.lean`): the builtin categories, parsers and
//! tokens, rebuilt by replaying the registrations of Lean's builtin initializers in initialization order; the
//! parser aliases those register; and the scope a file starts from, adding the parser-extension entries of the
//! modules it sees. `ParserDescr`s are compiled as `compileParserDescr` does, through the combinators'
//! definitions.
use super::engine::{Behavior, Category, Ctx, Graph, Kinds, LeanParser, P, PInfo, Pid, Scope, Scoped, St, Tables};
use std::sync::Arc;
use super::eval::{Eval, Head, Memo, NsScope, V};
use super::flat_parsers::{FlatParsers, PView};
use super::state::{Entry, Export, Import, name_in};
use super::tokens::TokenTable;
use crate::env::Env;
use crate::expr::{E, Expr, Exprs};
use crate::name::{Name, Names};
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

type R<T> = Result<T, String>;

/// Lean constants the parser state is built with.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct Consts {
    add_leading: Name,
    add_trailing: Name,
    register_alias: Name,
    register_category: Name,
    mk_category_antiquot: Name,
    parser: Name,
    trailing_parser: Name,
    descr: Name,
    trailing_descr: Name,
    leading_node: Name,
    trailing_node: Name,
    with_cache: Name,
    node_with_antiquot: Name,
    sep_by: Name,
    sep_by1: Name,
    symbol: Name,
    non_reserved_symbol: Name,
    unicode_symbol: Name,
    category_parser: Name,
    behaviors: [(Name, Behavior); 3],
    descr_ctors: FxHashMap<Name, String>,
    alias_ctors: FxHashMap<Name, usize>,
}

impl Consts {
    fn new(n: &mut Names) -> Consts {
        let mut descr_ctors = FxHashMap::default();
        for c in ["const", "unary", "binary", "node", "nodeWithAntiquot", "sepBy", "sepBy1", "trailingNode", "symbol", "nonReservedSymbol", "unicodeSymbol", "parser", "cat"] {
            descr_ctors.insert(n.of(&format!("Lean.ParserDescr.{c}")), c.to_string());
        }
        let mut alias_ctors = FxHashMap::default();
        for (i, c) in ["const", "unary", "binary"].iter().enumerate() {
            alias_ctors.insert(n.of(&format!("Lean.Parser.AliasValue.{c}")), i);
        }
        Consts {
            add_leading: n.of("Lean.Parser.addBuiltinLeadingParser"),
            add_trailing: n.of("Lean.Parser.addBuiltinTrailingParser"),
            register_alias: n.of("Lean.Parser.registerAlias"),
            register_category: n.of("Lean.Parser.registerBuiltinParserAttribute"),
            mk_category_antiquot: n.of("Lean.Parser.mkCategoryAntiquotParser"),
            parser: n.of("Lean.Parser.Parser"),
            trailing_parser: n.of("Lean.Parser.TrailingParser"),
            descr: n.of("Lean.ParserDescr"),
            trailing_descr: n.of("Lean.TrailingParserDescr"),
            leading_node: n.of("Lean.Parser.leadingNode"),
            trailing_node: n.of("Lean.Parser.trailingNode"),
            with_cache: n.of("Lean.Parser.withCache"),
            node_with_antiquot: n.of("Lean.Parser.nodeWithAntiquot"),
            sep_by: n.of("Lean.Parser.sepBy"),
            sep_by1: n.of("Lean.Parser.sepBy1"),
            symbol: n.of("Lean.Parser.symbol"),
            non_reserved_symbol: n.of("Lean.Parser.nonReservedSymbol"),
            unicode_symbol: n.of("Lean.Parser.unicodeSymbol"),
            category_parser: n.of("Lean.Parser.categoryParser"),
            behaviors: [
                (n.of("Lean.Parser.LeadingIdentBehavior.default"), Behavior::Default),
                (n.of("Lean.Parser.LeadingIdentBehavior.symbol"), Behavior::Symbol),
                (n.of("Lean.Parser.LeadingIdentBehavior.both"), Behavior::Both),
            ],
            descr_ctors,
            alias_ctors,
        }
    }
}

/// Lean's `ParserAliasInfo` of an alias, and how many parsers it takes (0, 1 or 2).
#[derive(Clone, Copy, Debug)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct AliasInfo {
    pub decl: Name,
    /// The number of syntax nodes the parser produces; `None` for the sum of its arguments'.
    pub stack_sz: Option<u32>,
    /// Whether its arguments are wrapped in `group` unless they produce exactly one node.
    pub auto_group: bool,
    pub arity: usize,
    /// The node kind it produces (`registerAlias`'s `kind?`).
    pub kind: Option<Name>,
    /// Whether the alias is in the initial environment's pure alias table.
    pub resolves_name: bool,
}

impl AliasInfo {
    /// `getParserAliasInfo`'s default, for a name that is no alias.
    pub const DEFAULT: AliasInfo = AliasInfo { decl: Name::ANON, stack_sz: Some(1), auto_group: true, arity: 0, kind: None, resolves_name: false };
}

/// The parsers of an environment.
pub struct Parsers {
    flat: Option<FlatParsers>,
    pub g: Graph,
    pub k: Kinds,
    pub verso_k: std::cell::OnceCell<super::verso::VersoKinds>,
    c: Consts,
    memo: Memo,
    /// The builtin state.
    pub builtin: Scope,
    pub(super) aliases: FxHashMap<Name, V>,
    /// Each alias's `ParserAliasInfo` and arity (`registerAlias`).
    pub alias_info: Arc<FxHashMap<Name, AliasInfo>>,
    /// Parser declarations compiled so far, with whether they are leading.
    decls: FxHashMap<Name, (bool, Pid)>,
    removed_decls: FxHashSet<Name>,
    /// The entries of the modules read so far.
    modules: FxHashMap<String, Rc<Vec<(Option<Name>, Scoped)>>>,
    /// Import-order prefixes, shared by files whose parser environments overlap.
    scopes: FxHashMap<(usize, String), usize>,
    layers: Vec<Option<Box<Scope>>>,
    /// Complete dependency scopes. Their compiled module entries are stored once in the parser archive.
    bases: FxHashMap<Vec<String>, Scope>,
    dependencies: FxHashSet<String>,
    base_layers: FxHashMap<Vec<String>, usize>,
    /// `antiquotExpr`, the module header's parser and token table, and the top-level command parser.
    pub antiquot_expr: Pid,
    pub header: Pid,
    pub header_tokens: TokenTable,
    pub command: Pid,
    /// Declarations that could not be read as parsers, with the reason.
    pub failures: Vec<(Name, String)>,
    /// The categories in scope where this process read parser declarations ([`Parsers::report`]).
    read_cats: FxHashSet<Name>,
    /// In a forked lane, keep per-lane parser decl/module additions off the zygote's tables.
    lane_mode: bool,
    lane_decls: FxHashMap<Name, Option<(bool, Pid)>>,
    lane_modules: FxHashMap<String, Rc<Vec<(Option<Name>, Scoped)>>>,
    lane_aliases: FxHashMap<Name, V>,
    /// Placeholders upgraded via [`Parsers::read_in_lean`] to concrete token-indexed `First` sets and/or
    /// reserved lexer tokens, applied to subsequent scopes built from cached bases/modules/flat archives.
    upgraded_first: Vec<(Pid, super::engine::First, Vec<super::tokens::TokenStr>)>,
}

/// What parsers are read from and run in: an environment's names, expressions and constants, the namespace scope
/// parser names resolve in (`NsScope`), and in an elaborator the meta layer that runs the parsers written in Lean.
/// The parser reaches all of it through its one borrow of the host, so that the Lean code a parser runs works for
/// the elaborator the parser reads.
pub trait Host: NsScope {
    fn names(&self) -> &Names;
    fn names_mut(&mut self) -> &mut Names;
    fn ex(&self) -> &Exprs;
    fn env(&self) -> &Env;
    fn env_get(&self, n: Name) -> Option<&crate::env::Const>;
    /// Lean's `resolveGlobalName` in the host's scope with exporting unset (`resolveParserName (unsetExporting :=
    /// true)`), the namespaces `opened` (an enclosing `open … in`) opened last.
    fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)>;
    /// Whether parsers written in Lean run here; without it they are unsupported.
    fn runs_lean(&self) -> bool;
    /// The parser written in Lean `decl` applied to the parsers `args`: a handle to run it by and its registration
    /// information.
    fn lean_eval(&mut self, parser: LeanParser, args: &[Pid], graph: &mut Graph) -> R<(u32, PInfo)>;
    /// Run the parser written in Lean `h` on `input` in context `c` from state `s`; `native` runs a parser of ours
    /// the Lean code calls (one of the arguments `lean_eval` was given), possibly on another input, in the host the
    /// Lean code lends it.
    fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St)) -> R<()>;
}

/// An environment's tables on their own, in a namespace scope: parsers written in Lean do not run.
pub struct Plain<'a> {
    pub names: &'a mut Names,
    pub ex: &'a Exprs,
    pub env: &'a Env,
    pub ns: &'a dyn NsScope,
}

impl NsScope for Plain<'_> {
    fn current(&self) -> Name {
        self.ns.current()
    }
    fn opened(&self) -> Vec<Name> {
        self.ns.opened()
    }
    fn is_namespace(&self, n: Name) -> bool {
        self.ns.is_namespace(n)
    }
}

impl Host for Plain<'_> {
    fn names(&self) -> &Names {
        self.names
    }
    fn names_mut(&mut self) -> &mut Names {
        self.names
    }
    fn ex(&self) -> &Exprs {
        self.ex
    }
    fn env(&self) -> &Env {
        self.env
    }
    fn env_get(&self, n: Name) -> Option<&crate::env::Const> {
        self.env.get_eager(n)
    }
    /// The namespace scope's `open`s only: no aliases, `protected` names or private names.
    fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)> {
        let opens = std::sync::Arc::new(self.ns.opened().into_iter().chain(opened.iter().copied()).map(|ns| crate::elab::OpenDecl::Simple(ns, Vec::new())).collect());
        let current = self.ns.current();
        let mut g = crate::elab::resolve::EnvNames { names: self.names, env: self.env, info: None, private_modules: Vec::new(), opens };
        crate::elab::resolve::resolve_global_name(&mut g, current, id)
    }
    fn runs_lean(&self) -> bool {
        false
    }
    fn lean_eval(&mut self, parser: LeanParser, _: &[Pid], _: &mut Graph) -> R<(u32, PInfo)> {
        Err(format!("parser {} is written in Lean, which does not run here", self.names.display(parser.name())))
    }
    fn lean_run(&mut self, _: u32, _: &str, _: &Ctx, _: &mut St, _: &mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St)) -> R<()> {
        Err("parsers written in Lean do not run here".into())
    }
}

/// Like [`Plain`], backed by a full [`crate::env::Store`] so lazy artifact-mapped constants can decode on demand.
pub struct PlainStore<'a> {
    pub st: &'a mut crate::env::Store,
    pub env: &'a Env,
    pub ns: &'a dyn NsScope,
}

impl NsScope for PlainStore<'_> {
    fn current(&self) -> Name { self.ns.current() }
    fn opened(&self) -> Vec<Name> { self.ns.opened() }
    fn is_namespace(&self, n: Name) -> bool { self.ns.is_namespace(n) }
}

impl Host for PlainStore<'_> {
    fn names(&self) -> &Names { &self.st.names }
    fn names_mut(&mut self) -> &mut Names { &mut self.st.names }
    fn ex(&self) -> &Exprs { &self.st.ex }
    fn env(&self) -> &Env { self.env }
    fn env_get(&self, n: Name) -> Option<&crate::env::Const> { self.env.get(self.st, n) }
    fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)> {
        let opens = std::sync::Arc::new(self.ns.opened().into_iter().chain(opened.iter().copied()).map(|ns| crate::elab::OpenDecl::Simple(ns, Vec::new())).collect());
        let current = self.ns.current();
        let mut g = crate::elab::resolve::EnvNames { names: &mut self.st.names, env: self.env, info: None, private_modules: Vec::new(), opens };
        crate::elab::resolve::resolve_global_name(&mut g, current, id)
    }
    fn runs_lean(&self) -> bool { false }
    fn lean_eval(&mut self, parser: LeanParser, _: &[Pid], _: &mut Graph) -> R<(u32, PInfo)> {
        Err(format!("parser {} is written in Lean, which does not run here", self.st.names.display(parser.name())))
    }
    fn lean_run(&mut self, _: u32, _: &str, _: &Ctx, _: &mut St, _: &mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St)) -> R<()> {
        Err("parsers written in Lean do not run here".into())
    }
}

/// The scope outside every namespace, with none open.
pub struct TopScope;

impl NsScope for TopScope {
    fn current(&self) -> Name {
        Name::ANON
    }
    fn opened(&self) -> Vec<Name> {
        Vec::new()
    }
    fn is_namespace(&self, _: Name) -> bool {
        false
    }
}

/// The environment the parsers are read from: a host, and the bootstrap set's definitions (`boot`) used to replay
/// builtin parser initializers and compile `ParserDescr` values when the host's environment starts without `Lean`
/// (building `Init`/`Std` from source).
pub struct Src<'a> {
    host: &'a mut dyn Host,
    boot: Option<(&'a Exprs, &'a Env)>,
    /// Whether the expressions and constants read are `boot`'s ([`Src::builtin`]).
    builtin: bool,
}

impl<'a> Src<'a> {
    pub fn new(host: &'a mut dyn Host, boot: Option<(&'a Exprs, &'a Env)>) -> Src<'a> {
        Src { host, boot, builtin: false }
    }
    /// The same host, reading the boot definitions when there are any.
    pub fn builtin(&mut self) -> Src<'_> {
        Src { host: &mut *self.host, boot: self.boot, builtin: self.boot.is_some() }
    }
    pub fn boot(&self) -> Option<(&'a Exprs, &'a Env)> {
        self.boot
    }
    pub fn names(&self) -> &Names {
        self.host.names()
    }
    pub fn names_mut(&mut self) -> &mut Names {
        self.host.names_mut()
    }
    pub fn ex(&self) -> &Exprs {
        match self.boot {
            Some((ex, _)) if self.builtin => ex,
            _ => self.host.ex(),
        }
    }
    pub fn env(&self) -> &Env {
        match self.boot {
            Some((_, env)) if self.builtin => env,
            _ => self.host.env(),
        }
    }
    pub fn env_get(&self, n: Name) -> Option<&crate::env::Const> {
        match self.boot {
            Some((_, env)) if self.builtin => env.get_eager(n),
            _ => self.host.env_get(n),
        }
    }
    /// The namespace scope names resolve in.
    pub fn ns(&self) -> &dyn NsScope {
        &*self.host
    }
    /// Lean's `resolveGlobalName` for a parser name ([`Host::resolve_global`]).
    pub fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)> {
        self.host.resolve_global(id, opened)
    }
    pub fn runs_lean(&self) -> bool {
        self.host.runs_lean()
    }
    pub fn lean_eval(&mut self, parser: LeanParser, args: &[Pid], graph: &mut Graph) -> R<(u32, PInfo)> {
        self.host.lean_eval(parser, args, graph)
    }
    /// [`Host::lean_run`], with `native` given the lent host as a source with the same boot definitions.
    pub fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut Src<'_>, Pid, &str, &Ctx, &mut St)) -> R<()> {
        let boot = self.boot;
        self.host.lean_run(h, input, c, s, &mut |host, id, input, c, s| native(&mut Src { host, boot, builtin: false }, id, input, c, s))
    }
}

/// A fully evaluated `Lean.ParserDescr`, free of expression handles from its defining store.
enum Descr {
    Const(Name),
    Unary(Name, Box<Descr>),
    Binary(Name, Box<Descr>, Box<Descr>),
    Node(Name, u64, Box<Descr>),
    NodeWithAntiquot(Arc<str>, Name, Box<Descr>),
    SepBy { one: bool, p: Box<Descr>, sep: Arc<str>, psep: Box<Descr>, allow_trailing: bool },
    TrailingNode(Name, u64, u64, Box<Descr>),
    Symbol(Arc<str>),
    NonReservedSymbol(Arc<str>, bool),
    UnicodeSymbol(Arc<str>, Arc<str>, bool),
    Parser(Name),
    Cat(Name, u64),
}

impl Parsers {
    /// The structure census's parser entries of the modules read: the zygote's (a lane's inherited) and the lane's
    /// own; and the bytes of an entry.
    pub fn census_module_entries(&self) -> ([usize; 2], usize) {
        let count = |m: &FxHashMap<String, Rc<Vec<(Option<Name>, Scoped)>>>| m.values().map(|v| v.len()).sum();
        ([count(&self.modules), count(&self.lane_modules)], std::mem::size_of::<(Option<Name>, Scoped)>())
    }

    pub(super) fn command_memo(&self) -> Memo { self.memo.fresh() }

    fn eval<T>(&mut self, src: &mut Src, f: impl FnOnce(&mut Eval) -> T) -> T {
        let mut e = Eval::new(src, &mut self.g, &self.k, &mut self.memo);
        let r = f(&mut e);
        self.failures.append(&mut e.failures);
        r
    }

    fn eval_fresh<T>(&mut self, src: &mut Src, f: impl FnOnce(&mut Eval) -> T) -> T {
        let mut memo = Memo::default();
        let mut e = Eval::new(src, &mut self.g, &self.k, &mut memo);
        let r = f(&mut e);
        self.failures.append(&mut e.failures);
        r
    }

    pub(crate) fn empty(names: &mut Names) -> Parsers {
        Parsers {
            flat: None,
            g: Graph::default(),
            k: Kinds::new(names),
            verso_k: std::cell::OnceCell::new(),
            c: Consts::new(names),
            memo: Memo::default(),
            builtin: Scope { tokens: TokenTable::default(), cats: Default::default(), scoped: Default::default(), deferred_scoped: Default::default(), active: Default::default(), kinds: Default::default() },
            aliases: FxHashMap::default(),
            alias_info: Arc::default(),
            decls: FxHashMap::default(),
            removed_decls: FxHashSet::default(),
            modules: FxHashMap::default(),
            scopes: FxHashMap::default(),
            layers: Vec::new(),
            bases: FxHashMap::default(),
            dependencies: FxHashSet::default(),
            base_layers: FxHashMap::default(),
            antiquot_expr: 0,
            header: 0,
            header_tokens: TokenTable::default(),
            command: 0,
            failures: Vec::new(),
            read_cats: FxHashSet::default(),
            lane_mode: false,
            lane_decls: FxHashMap::default(),
            lane_modules: FxHashMap::default(),
            lane_aliases: FxHashMap::default(),
            upgraded_first: Vec::new(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_flat(
        flat: FlatParsers,
        g: Graph,
        k: Kinds,
        c: Consts,
        builtin: Scope,
        alias_info: Arc<FxHashMap<Name, AliasInfo>>,
        antiquot_expr: Pid,
        header: Pid,
        header_tokens: TokenTable,
        command: Pid,
        failures: Vec<(Name, String)>,
    ) -> Parsers {
        Parsers {
            flat: Some(flat),
            g,
            k,
            verso_k: std::cell::OnceCell::new(),
            c,
            memo: Memo::default(),
            builtin,
            aliases: FxHashMap::default(),
            alias_info,
            decls: FxHashMap::default(),
            removed_decls: FxHashSet::default(),
            modules: FxHashMap::default(),
            scopes: FxHashMap::default(),
            layers: Vec::new(),
            bases: FxHashMap::default(),
            dependencies: FxHashSet::default(),
            base_layers: FxHashMap::default(),
            antiquot_expr,
            header,
            header_tokens,
            command,
            failures,
            read_cats: FxHashSet::default(),
            lane_mode: false,
            lane_decls: FxHashMap::default(),
            lane_modules: FxHashMap::default(),
            lane_aliases: FxHashMap::default(),
            upgraded_first: Vec::new(),
        }
    }

    pub(super) fn swap_flat(&mut self, flat: FlatParsers, live_lean_handles: FxHashMap<Pid, u32>) {
        self.header_tokens = flat.header_tokens();
        self.builtin.tokens = flat.builtin_tokens();
        self.builtin.kinds = flat.builtin_kinds();
        self.g.swap_flat(flat.clone(), live_lean_handles);
        self.flat = Some(flat);
        self.decls = FxHashMap::default();
        self.removed_decls = FxHashSet::default();
        self.modules = FxHashMap::default();
        self.dependencies = FxHashSet::default();
    }

    pub(super) fn c_clone(&self) -> Consts {
        self.c.clone()
    }

    pub(super) fn collect_all_decls(&self) -> Vec<(Name, (bool, Pid))> {
        let mut out: FxHashMap<Name, (bool, Pid)> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for s in flat.ps_decls_table() {
                if s.name != u32::MAX && !self.removed_decls.contains(&Name(s.name)) {
                    out.insert(Name(s.name), (s.leading != 0, s.pid));
                }
            }
        }
        for (&n, &v) in &self.decls {
            out.insert(n, v);
        }
        out.into_iter().collect()
    }

    pub(super) fn collect_all_modules(&self) -> Vec<(String, Rc<Vec<(Option<Name>, Scoped)>>)> {
        let mut out: FxHashMap<String, Rc<Vec<(Option<Name>, Scoped)>>> = FxHashMap::default();
        if let Some(flat) = &self.flat {
            for s in flat.ps_modules_table() {
                if s.name_off != u32::MAX {
                    let name = flat.str_at(s.name_off, s.name_len);
                    let a = s.ent_start as usize;
                    let entries = flat.materialize_module(&flat.ps_scoped_all()[a..a + s.ent_len as usize]);
                    out.insert(name.to_owned(), entries);
                }
            }
        }
        for (name, entries) in &self.modules {
            out.insert(name.clone(), entries.clone());
        }
        out.into_iter().collect()
    }

    pub(super) fn collect_all_dependencies(&self) -> Vec<String> {
        let mut out: FxHashSet<String> = FxHashSet::default();
        if let Some(flat) = &self.flat {
            for s in flat.ps_deps_table() {
                if s.off != u32::MAX {
                    out.insert(flat.str_at(s.off, s.len).to_owned());
                }
            }
        }
        for d in &self.dependencies {
            out.insert(d.clone());
        }
        out.into_iter().collect()
    }

    /// Freeze inherited zygote parser tables so a forked lane writes only to its own overlay.
    pub fn layer_for_lane(&mut self) {
        self.lane_mode = true;
        self.g.layer_for_lane();
        self.memo.layer_for_lane();
    }

    fn decl_get(&self, decl: &Name) -> Option<(bool, Pid)> {
        if self.lane_mode
            && let Some(&entry) = self.lane_decls.get(decl)
        {
            return entry;
        }
        if let Some(&v) = self.decls.get(decl) {
            return Some(v);
        }
        if !self.removed_decls.is_empty() && self.removed_decls.contains(decl) {
            return None;
        }
        self.flat.as_ref().and_then(|f| f.ps_decl_get(*decl))
    }

    fn decl_insert(&mut self, decl: Name, r: (bool, Pid)) {
        if self.lane_mode {
            self.lane_decls.insert(decl, Some(r));
        } else {
            self.removed_decls.remove(&decl);
            self.decls.insert(decl, r);
        }
    }

    fn module_get(&self, m: &str) -> Option<&Rc<Vec<(Option<Name>, Scoped)>>> {
        if self.lane_mode
            && let Some(es) = self.lane_modules.get(m)
        {
            return Some(es);
        }
        self.modules.get(m)
    }

    pub fn has_compiled_module(&self, m: &str) -> bool {
        (self.lane_mode && self.lane_modules.contains_key(m))
            || self.modules.contains_key(m)
            || self.flat.as_ref().is_some_and(|f| f.ps_module_slice(m).is_some())
    }

    fn module_insert(&mut self, m: String, entries: Rc<Vec<(Option<Name>, Scoped)>>) {
        if self.lane_mode {
            self.lane_modules.insert(m, entries);
        } else {
            self.modules.insert(m, entries);
        }
    }

    /// The parser declarations read so far and the categories in scope where they were read, for a lanes build's
    /// zygote to read them too ([`Parsers::read_reported`]) so that the processes it forks next inherit them.
    pub fn report(&self, names: &Names) -> String {
        let parts = |n: Name| serde_json::Value::Array(names.parts(n).into_iter().map(|p| match p {
            crate::name::Part::Str(x) => names.sym_str(x).into(),
            crate::name::Part::Num(k) => k.into(),
        }).collect());
        let decls: Vec<_> = if self.lane_mode {
            self.lane_decls.iter().filter_map(|(&n, v)| v.map(|_| parts(n))).collect()
        } else {
            self.collect_all_decls().into_iter().map(|(n, _)| parts(n)).collect()
        };
        serde_json::json!({"cats": self.read_cats.iter().map(|&n| parts(n)).collect::<Vec<_>>(),
            "decls": decls}).to_string()
    }

    /// Read the parser declarations of a forked process's [`Parsers::report`] that are not read yet: those `src`'s
    /// environment holds, in the scope of the categories the process had. A declaration this process cannot read
    /// stays unread, as a forked process reads it in its own scope; the failures of reading it are not this
    /// process's to keep. The declarations read.
    pub fn read_reported(&mut self, src: &mut Src, report: &str) -> usize {
        let report: serde_json::Value = serde_json::from_str(report).expect("a parser report");
        let name = |names: &mut Names, parts: &serde_json::Value| parts.as_array().expect("a name's parts").iter()
            .fold(Name::ANON, |n, p| match p.as_u64() { Some(k) => names.num(n, k), None => names.str(n, p.as_str().expect("a name part")) });
        let cats: FxHashSet<Name> = report["cats"].as_array().expect("a report's categories").iter().map(|c| name(src.names_mut(), c)).collect();
        let decls: Vec<Name> = report["decls"].as_array().expect("a report's declarations").iter().map(|d| name(src.names_mut(), d)).collect();
        let failures = self.failures.len();
        let before = if self.lane_mode { self.lane_decls.len() } else { self.decls.len() };
        for decl in decls {
            if self.decl_get(&decl).is_some() { continue; }
            let _ = self.parser_of_decl(src, &cats, decl);
        }
        self.failures.truncate(failures);
        let after = if self.lane_mode { self.lane_decls.len() } else { self.decls.len() };
        after - before
    }

    /// Replay the builtin initializers `export` lists, in their order.
    pub fn new(src: &mut Src, export: &Export) -> Parsers {
        let mut bsrc = src.builtin();
        let src = &mut bsrc;
        let mut ps = Parsers::empty(src.names_mut());
        let builtin = export.builtin();
        for d in builtin["inits"].as_array().expect("inits") {
            let d = name_in(src.names_mut(), d);
            let v = src.env_get(d).and_then(|c| c.ready_value()).unwrap_or_else(|| panic!("initializer {} not in the environment", src.names().display(d)));
            let mut regs = Vec::new();
            ps.registrations(src, v, &mut regs);
            for (head, args) in regs {
                if let Err(e) = ps.builtin_registration(src, head, &args) {
                    panic!("initializer {}: {e}", src.names().display(d));
                }
            }
        }
        let kinds = builtin["kinds"].as_array().expect("builtin kinds").iter().map(|k| name_in(src.names_mut(), k)).collect();
        ps.builtin.kinds = kinds;
        let antiquot_expr = src.names_mut().of("Lean.Parser.antiquotExpr");
        let header = src.names_mut().of("Lean.Parser.Module.header");
        let (ae, h) = ps.eval(src, |e| (e.parser_of(antiquot_expr), e.parser_of(header)));
        ps.antiquot_expr = ae.expect("antiquotExpr");
        ps.header = h.expect("Module.header");
        ps.header_tokens = ps.builtin.tokens.clone();
        for tk in ps.g.info(ps.header).tokens.clone() {
            ps.header_tokens.insert(&tk);
        }
        let command = src.names_mut().of("command");
        let cat = ps.g.add(P::Category(command, 0));
        ps.command = ps.g.add(P::WithPosition(cat));
        ps
    }

    /// The registration calls in an initializer's body, in execution order.
    fn registrations(&self, src: &Src, e: Expr, out: &mut Vec<(Name, Vec<Expr>)>) {
        let mut args = Vec::new();
        let mut f = e;
        while let E::App(g, a) = src.ex().get(f) {
            args.push(a);
            f = g;
        }
        args.reverse();
        if let E::Const(n, _) = src.ex().get(f) {
            let arity = [(self.c.add_leading, 4), (self.c.add_trailing, 4), (self.c.register_alias, 5), (self.c.register_category, 4)].iter().find(|(m, _)| *m == n).map(|x| x.1);
            if let Some(a) = arity
                && args.len() >= a
            {
                out.push((n, args[..a].to_vec()));
                return;
            }
        }
        match src.ex().get(f) {
            E::Lam(_, _, _, b) => self.registrations(src, b, out),
            E::Let(_, _, v, b, _) => {
                self.registrations(src, v, out);
                self.registrations(src, b, out);
            }
            E::MData(_, b) => self.registrations(src, b, out),
            _ => {}
        }
        for a in args {
            self.registrations(src, a, out);
        }
    }

    fn builtin_registration(&mut self, src: &mut Src, head: Name, args: &[Expr]) -> R<()> {
        let empty = Rc::new(Vec::new());
        if head == self.c.register_category {
            let decl = self.eval(src, |e| e.eval(&empty, args[1]).and_then(|v| e.name(&Eval::thunk(v))))?;
            let behavior = self.eval(src, |e| e.eval(&empty, args[2]))?;
            let V::App(Head::Ctor(b), _) = behavior else { return Err("leading identifier behavior".into()) };
            let behavior = self.c.behaviors.iter().find(|x| x.0 == b).ok_or("leading identifier behavior")?.1;
            let last = src.names().last_str(decl).ok_or("category name")?.to_string();
            let cat = src.names_mut().str(Name::ANON, &last);
            self.add_category(src, cat, decl, behavior)?;
            return Ok(());
        }
        if head == self.c.register_alias {
            let (n, v, info) = self.eval(src, |e| -> R<(Name, V, AliasInfo)> {
                let n = e.eval(&empty, args[0])?;
                let n = e.name(&Eval::thunk(n))?;
                let decl = e.eval(&empty, args[1])?;
                let decl = e.name(&Eval::thunk(decl))?;
                // `ParserAliasInfo.mk declName stackSz? autoGroupArgs`, its declaration set by `registerAlias`.
                let V::App(Head::Ctor(_), f) = e.eval(&empty, args[4])? else { return Err("parser alias info".into()) };
                let stack_sz = match e.force_pub(&f[1])? {
                    V::App(Head::Ctor(_), o) if o.len() == 2 => Some(e.nat(&o[1])? as u32),
                    V::App(Head::Ctor(_), o) if o.len() == 1 => None,
                    _ => return Err("parser alias stack size".into()),
                };
                let auto_group = e.bool(&f[2])?;
                let kind = match e.eval(&empty, args[3])? {
                    V::App(Head::Ctor(_), o) if o.len() == 2 => Some(e.name(&o[1])?),
                    _ => None,
                };
                Ok((n, e.eval(&empty, args[2])?, AliasInfo { decl, stack_sz, auto_group, arity: 0, kind, resolves_name: true }))
            })?;
            let mut info = info;
            if let V::App(Head::Ctor(ac), _) = &v {
                info.arity = *self.c.alias_ctors.get(ac).ok_or("parser alias value")?;
            }
            Arc::make_mut(&mut self.alias_info).insert(n, info);
            // A parser alias (`AliasValue.const`) is also a parser `parserOfStack` may name.
            let parser = if let V::App(Head::Ctor(ac), args) = &v
                && self.c.alias_ctors.get(ac) == Some(&0)
            {
                let p = self.eval(src, |e| e.force_pub(&args[1]).and_then(|p| e.to_parser(p)))?;
                self.g.info(p);
                Some(p)
            } else {
                None
            };
            self.g.alias_insert(n, parser);
            if self.lane_mode {
                self.lane_aliases.insert(n, v);
            } else {
                self.aliases.insert(n, v);
            }
            return Ok(());
        }
        let (cat, decl, p, prio) = self.eval(src, |e| -> R<_> {
            let cat = e.eval(&empty, args[0]).and_then(|v| e.name(&Eval::thunk(v)))?;
            let decl = e.eval(&empty, args[1]).and_then(|v| e.name(&Eval::thunk(v)))?;
            let p = e.eval(&empty, args[2]).and_then(|v| e.to_parser(v))?;
            let prio = e.eval(&empty, args[3]).and_then(|v| e.nat(&Eval::thunk(v)))? as u32;
            Ok((cat, decl, p, prio))
        })?;
        let leading = head == self.c.add_leading;
        for tk in self.g.info(p).tokens.clone() {
            self.builtin.tokens.insert(&tk);
        }
        add_parser(&mut self.g, &mut self.builtin, cat, decl, leading, p, prio)
    }

    fn add_category(&mut self, src: &mut Src, cat: Name, decl: Name, behavior: Behavior) -> R<()> {
        let f = self.c.mk_category_antiquot;
        let antiquot = self.eval(src, |e| e.apply_parser(f, vec![V::Name(cat)]))?;
        self.builtin.cats.entry(cat).or_insert_with(|| Category { decl, behavior, tables: Tables::default(), antiquot, decls: Default::default() }.into());
        Ok(())
    }

    /// Import the metadata used by syntax declarations that apply the runtime's aliases.
    pub fn import_aliases(&mut self, aliases: Vec<(Name, AliasInfo)>) {
        if aliases.iter().any(|(name, _)| !self.alias_info.contains_key(name)) {
            let infos = Arc::make_mut(&mut self.alias_info);
            for (name, info) in aliases {
                infos.entry(name).or_insert(info);
            }
        }
    }

    fn apply_alias(&mut self, src: &mut Src, name: Name, arity: usize,
        compile_args: impl FnOnce(&mut Self, &mut Src) -> R<Vec<Pid>>) -> R<Pid>
    {
        let parser_name = || src.names().display(name);
        match (self.alias_info.get(&name).map(|info| info.arity), arity) {
            (Some(actual), _) if actual == arity => {}
            (None, _) => return Err(format!("parser `{}` was not found", parser_name())),
            (Some(actual), 0) => return Err(format!("parser `{}` is not a constant, it takes {} argument{}",
                parser_name(), if actual == 1 { "one" } else { "two" }, if actual == 1 { "" } else { "s" })),
            (Some(_), _) => return Err(format!("parser `{}` does not take {}",
                parser_name(), if arity == 1 { "one argument" } else { "two arguments" })),
        }
        let args = compile_args(self, src)?;
        let Some(alias) = (if self.lane_mode {
            self.lane_aliases.get(&name).or_else(|| self.aliases.get(&name))
        } else {
            self.aliases.get(&name)
        }).cloned() else {
            return self.eval(src, |e| e.lean_application(LeanParser::Alias(name), args));
        };
        let V::App(Head::Ctor(_), fields) = alias else { return Err("alias value".into()) };
        let mut builtin = src.builtin();
        self.eval(&mut builtin, |e| {
            let mut parser = e.force_pub(&fields[1])?;
            for arg in args {
                parser = e.apply(parser, Eval::thunk(V::P(arg)))?;
            }
            e.to_parser(parser)
        })
    }

    /// The parser of a declaration (`mkParserOfConstant`), with whether it is leading.
    pub fn parser_of_decl(&mut self, src: &mut Src, cats: &FxHashSet<Name>, decl: Name) -> R<(bool, Pid)> {
        if let Some(r) = self.decl_get(&decl) {
            return Ok(r);
        }
        self.read_cats.extend(cats.iter().copied());
        let (in_boot, cty, val) = match src.env_get(decl) {
            Some(c) => (false, c.ty, c.ready_value()),
            None => match src.boot().and_then(|(_, benv)| benv.get_eager(decl)) {
                Some(c) => (true, c.ty, c.ready_value()),
                None => return Err(format!("unknown parser {}", src.names().display(decl))),
            },
        };
        let cex = if in_boot { src.boot().unwrap().0 } else { src.ex() };
        let E::Const(ty, _) = cex.get(cty) else { return Err("parser type".into()) };
        let r = if ty == self.c.parser || ty == self.c.trailing_parser {
            let p = if in_boot {
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| e.parser_of(decl))?
            } else if src.boot().is_some() {
                self.eval_fresh(src, |e| e.parser_of(decl))?
            } else {
                self.eval(src, |e| e.parser_of(decl))?
            };
            (ty == self.c.parser, p)
        } else if ty == self.c.descr || ty == self.c.trailing_descr {
            let val = val.expect("parser description");
            let p = if src.boot().is_some() {
                let descr = if in_boot {
                    let mut bsrc = src.builtin();
                    let mut e = Eval::new(&mut bsrc, &mut self.g, &self.k, &mut self.memo);
                    let r = e.eval(&Rc::new(Vec::new()), val).and_then(|v| Self::force_descr(&self.c.descr_ctors, &mut e, v));
                    self.failures.append(&mut e.failures);
                    r?
                } else {
                    let mut memo = Memo::default();
                    let mut e = Eval::new(src, &mut self.g, &self.k, &mut memo);
                    let r = e.eval(&Rc::new(Vec::new()), val).and_then(|v| Self::force_descr(&self.c.descr_ctors, &mut e, v));
                    self.failures.append(&mut e.failures);
                    r?
                };
                self.compile_descr(src, cats, descr)?
            } else {
                let v = self.eval(src, |e| e.eval(&Rc::new(Vec::new()), val))?;
                self.compile(src, cats, v)?
            };
            (ty == self.c.descr, p)
        } else {
            return Err(format!("unexpected parser type of {}", src.names().display(decl)));
        };
        self.decl_insert(decl, r);
        self.g.info(r.1);
        self.g.decl_insert(decl, r.1);
        Ok(r)
    }

    fn force_descr(ctors: &FxHashMap<Name, String>, e: &mut Eval, d: V) -> R<Descr> {
        let V::App(Head::Ctor(c), args) = d else { return Err("parser description".into()) };
        let ctor = ctors.get(&c).ok_or("parser description constructor")?.as_str();
        let force_child = |e: &mut Eval, a: &super::eval::Th| -> R<Box<Descr>> {
            let v = e.force_pub(a)?;
            Ok(Box::new(Self::force_descr(ctors, e, v)?))
        };
        Ok(match ctor {
            "const" => Descr::Const(e.name(&args[0])?),
            "unary" => Descr::Unary(e.name(&args[0])?, force_child(e, &args[1])?),
            "binary" => Descr::Binary(e.name(&args[0])?, force_child(e, &args[1])?, force_child(e, &args[2])?),
            "node" => Descr::Node(e.name(&args[0])?, e.nat(&args[1])?, force_child(e, &args[2])?),
            "nodeWithAntiquot" => Descr::NodeWithAntiquot(e.str(&args[0])?, e.name(&args[1])?, force_child(e, &args[2])?),
            "sepBy" | "sepBy1" => Descr::SepBy {
                one: ctor == "sepBy1",
                p: force_child(e, &args[0])?,
                sep: e.str(&args[1])?,
                psep: force_child(e, &args[2])?,
                allow_trailing: e.bool(&args[3])?,
            },
            "trailingNode" => Descr::TrailingNode(e.name(&args[0])?, e.nat(&args[1])?, e.nat(&args[2])?, force_child(e, &args[3])?),
            "symbol" => Descr::Symbol(e.str(&args[0])?),
            "nonReservedSymbol" => Descr::NonReservedSymbol(e.str(&args[0])?, e.bool(&args[1])?),
            "unicodeSymbol" => Descr::UnicodeSymbol(e.str(&args[0])?, e.str(&args[1])?, e.bool(&args[2])?),
            "parser" => Descr::Parser(e.name(&args[0])?),
            "cat" => Descr::Cat(e.name(&args[0])?, e.nat(&args[1])?),
            _ => unreachable!(),
        })
    }

    fn compile_descr(&mut self, src: &mut Src, cats: &FxHashSet<Name>, d: Descr) -> R<Pid> {
        match d {
            Descr::Const(n) => self.apply_alias(src, n, 0, |_, _| Ok(Vec::new())),
            Descr::Unary(n, p) => self.apply_alias(src, n, 1, |ps, src| Ok(vec![ps.compile_descr(src, cats, *p)?])),
            Descr::Binary(n, p1, p2) => self.apply_alias(src, n, 2, |ps, src| {
                Ok(vec![ps.compile_descr(src, cats, *p1)?, ps.compile_descr(src, cats, *p2)?])
            }),
            Descr::Node(kind, prec, p) => {
                let p = self.compile_descr(src, cats, *p)?;
                let f = self.c.leading_node;
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| e.apply_parser(f, vec![V::Name(kind), V::Nat(prec), V::P(p)]))
            }
            Descr::NodeWithAntiquot(name, kind, p) => {
                let p = self.compile_descr(src, cats, *p)?;
                let (f, wc) = (self.c.node_with_antiquot, self.c.with_cache);
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| {
                    let t = e.of_bool_v(true);
                    let q = e.apply_parser(f, vec![V::Str(name), V::Name(kind), V::P(p), t])?;
                    e.apply_parser(wc, vec![V::Name(kind), V::P(q)])
                })
            }
            Descr::SepBy { one, p, sep, psep, allow_trailing } => {
                let p = self.compile_descr(src, cats, *p)?;
                let psep = self.compile_descr(src, cats, *psep)?;
                let f = if one { self.c.sep_by1 } else { self.c.sep_by };
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| {
                    let allow = e.of_bool_v(allow_trailing);
                    e.apply_parser(f, vec![V::P(p), V::Str(sep), V::P(psep), allow])
                })
            }
            Descr::TrailingNode(kind, prec, lhs_prec, p) => {
                let p = self.compile_descr(src, cats, *p)?;
                let f = self.c.trailing_node;
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| e.apply_parser(f, vec![V::Name(kind), V::Nat(prec), V::Nat(lhs_prec), V::P(p)]))
            }
            Descr::Symbol(s) => {
                let f = self.c.symbol;
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| e.apply_parser(f, vec![V::Str(s)]))
            }
            Descr::NonReservedSymbol(s, include_ident) => {
                let f = self.c.non_reserved_symbol;
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| {
                    let b = e.of_bool_v(include_ident);
                    e.apply_parser(f, vec![V::Str(s), b])
                })
            }
            Descr::UnicodeSymbol(s, ascii, preserve) => {
                let f = self.c.unicode_symbol;
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| {
                    let b = e.of_bool_v(preserve);
                    e.apply_parser(f, vec![V::Str(s), V::Str(ascii), b])
                })
            }
            Descr::Parser(n) => Ok(self.parser_of_decl(src, cats, n)?.1),
            Descr::Cat(n, rbp) => {
                if !cats.contains(&n) {
                    return Err(format!("unknown parser category `{}`", src.names().display(n)));
                }
                let f = self.c.category_parser;
                let mut bsrc = src.builtin();
                self.eval(&mut bsrc, |e| e.apply_parser(f, vec![V::Name(n), V::Nat(rbp)]))
            }
        }
    }

    /// `compileParserDescr`.
    fn compile(&mut self, src: &mut Src, cats: &FxHashSet<Name>, d: V) -> R<Pid> {
        let V::App(Head::Ctor(c), args) = d else { return Err("parser description".into()) };
        let ctor = self.c.descr_ctors.get(&c).ok_or("parser description constructor")?.clone();
        let args: Vec<V> = self.eval(src, |e| args.iter().map(|a| e.force_pub(a)).collect::<R<Vec<V>>>())?;
        let name = |src: &mut Src, ps: &mut Parsers, v: &V| ps.eval(src, |e| e.name(&Eval::thunk(v.clone())));
        match ctor.as_str() {
            "const" | "unary" | "binary" => {
                let n = name(src, self, &args[0])?;
                self.apply_alias(src, n, args.len() - 1, |ps, src| {
                    args.into_iter().skip(1).map(|arg| ps.compile(src, cats, arg)).collect()
                })
            }
            "node" => {
                let p = self.compile(src, cats, args[2].clone())?;
                let f = self.c.leading_node;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone(), V::P(p)]))
            }
            "nodeWithAntiquot" => {
                let p = self.compile(src, cats, args[2].clone())?;
                let (f, wc) = (self.c.node_with_antiquot, self.c.with_cache);
                self.eval(src, |e| {
                    let t = e.of_bool_v(true);
                    let q = e.apply_parser(f, vec![args[0].clone(), args[1].clone(), V::P(p), t])?;
                    e.apply_parser(wc, vec![args[1].clone(), V::P(q)])
                })
            }
            "sepBy" | "sepBy1" => {
                let p = self.compile(src, cats, args[0].clone())?;
                let psep = self.compile(src, cats, args[2].clone())?;
                let f = if ctor == "sepBy" { self.c.sep_by } else { self.c.sep_by1 };
                self.eval(src, |e| e.apply_parser(f, vec![V::P(p), args[1].clone(), V::P(psep), args[3].clone()]))
            }
            "trailingNode" => {
                let p = self.compile(src, cats, args[3].clone())?;
                let f = self.c.trailing_node;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone(), args[2].clone(), V::P(p)]))
            }
            "symbol" => {
                let f = self.c.symbol;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone()]))
            }
            "nonReservedSymbol" => {
                let f = self.c.non_reserved_symbol;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone()]))
            }
            "unicodeSymbol" => {
                let f = self.c.unicode_symbol;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone(), args[2].clone()]))
            }
            "parser" => {
                let n = name(src, self, &args[0])?;
                Ok(self.parser_of_decl(src, cats, n)?.1)
            }
            "cat" => {
                let n = name(src, self, &args[0])?;
                if !cats.contains(&n) {
                    return Err(format!("unknown parser category `{}`", src.names().display(n)));
                }
                let f = self.c.category_parser;
                self.eval(src, |e| e.apply_parser(f, vec![args[0].clone(), args[1].clone()]))
            }
            _ => unreachable!(),
        }
    }

    fn apply_upgraded_first(&self, scope: &mut Scope) {
        for (pid, first, tokens) in &self.upgraded_first {
            if scope.needs_reindex(*pid, first, tokens) {
                scope.reindex_parser(*pid, first, tokens);
            }
        }
    }

    /// The scope a file importing `imports` starts from: the builtin state and the global entries of the
    /// modules it sees, in import order, with their scoped entries ready to activate.
    pub fn scope(&mut self, src: &mut Src, export: &Export, imports: &[Import], is_module: bool) -> Scope {
        let order = export.parser_sources(imports, is_module);
        let split = order.iter().position(|m| !self.bases_dependency(m)).unwrap_or(order.len());
        let prefix: Vec<String> = order[..split].iter().map(|m| m.to_string()).collect();
        if self.lane_mode {
            // A source module with no parser entries disappears from the order when
            // restored. Its dependencies can then extend the planned prefix.
            let (mut scope, from) = if let Some(s) = self.bases.get(&prefix) {
                (s.clone(), split)
            } else {
                self.bases.iter()
                    .filter(|(p, _)| prefix.starts_with(p))
                    .max_by_key(|(p, _)| p.len())
                    .map_or_else(|| (self.builtin.clone(), 0), |(p, s)| (s.clone(), p.len()))
            };
            for m in &order[from..] {
                self.apply_module(src, export, &mut scope, m, Failures::Keep);
            }
            self.apply_upgraded_first(&mut scope);
            return scope;
        }
        let layer = self.base(src, export, &prefix);
        let layer = self.extend_scope(src, export, layer, &order[split..]);
        let mut scope = self.checkpoint(layer).clone();
        self.apply_upgraded_first(&mut scope);
        scope
    }
    /// Build one module's starting scope directly without retaining intermediate prefix layers,
    /// cached scopes, or per-module entry vectors. Consumes `self.builtin`'s non-kind tables so
    /// single-module builds update `tokens` and `cats` exclusively without CoW cloning `self.builtin`,
    /// keeping `self.builtin.kinds` intact for `record_used_syntax_kinds`.
    pub fn scope_once(&mut self, src: &mut Src, export: &Export, imports: &[Import], is_module: bool) -> Scope {
        let order = export.parser_sources(imports, is_module);
        let mut scope = Scope {
            tokens: std::mem::take(&mut self.builtin.tokens),
            cats: std::mem::take(&mut self.builtin.cats),
            scoped: std::mem::take(&mut self.builtin.scoped),
            deferred_scoped: std::mem::take(&mut self.builtin.deferred_scoped),
            active: std::mem::take(&mut self.builtin.active),
            kinds: self.builtin.kinds.clone(),
        };
        let mut deferred: FxHashMap<Name, Vec<super::engine::DeferredScoped>> = FxHashMap::default();
        for m in &order {
            self.apply_module_once_deferred(src, export, &mut scope, &mut deferred, m);
        }
        for (ns, mut list) in deferred {
            if let Some(builtin_entries) = scope.scoped.remove(&ns) {
                let mut combined = Vec::with_capacity(builtin_entries.len() + list.len());
                combined.extend(builtin_entries.into_iter().map(super::engine::DeferredScoped::Decoded));
                combined.append(&mut list);
                list = combined;
            }
            scope.deferred_scoped.insert(ns, Arc::new(list));
        }
        self.apply_upgraded_first(&mut scope);
        scope
    }

    /// Apply any `upgraded_first` entries learned since the parser entry was compiled and append to `out`.
    pub(super) fn push_deferred_scoped(&self, mut x: Scoped, out: &mut im::Vector<Scoped>) {
        let mut extra_tokens: smallvec::SmallVec<[super::tokens::TokenStr; 4]> = smallvec::SmallVec::new();
        if !self.upgraded_first.is_empty()
            && let Scoped::Parser { p, ref mut first, .. } = x
        {
            for (pid, up_first, up_tokens) in &self.upgraded_first {
                if *pid == p {
                    if !matches!(first, super::engine::First::Tokens(_) | super::engine::First::Opt(_))
                        && matches!(up_first, super::engine::First::Tokens(_) | super::engine::First::Opt(_))
                    {
                        *first = up_first.clone();
                    }
                    for &tk in up_tokens {
                        if !extra_tokens.contains(&tk) {
                            extra_tokens.push(tk);
                        }
                    }
                }
            }
        }
        out.push_back(x);
        for tk in extra_tokens {
            if !out.iter().any(|entry| matches!(entry, Scoped::Token(t) if *t == tk)) {
                out.push_back(Scoped::Token(tk));
            }
        }
    }

    /// Decode a deferred flat-backed scoped entry on namespace activation, applying any
    /// `upgraded_first` entries learned since the flat base was saved.
    pub(super) fn decode_deferred_flat(&self, e: super::flat_parsers::FlatScoped, out: &mut im::Vector<Scoped>) {
        let x = self.flat.as_ref().expect("flat parser base").decode_scoped(e);
        self.push_deferred_scoped(x, out);
    }
    /// Discard parser-prefix caches and eval memos unused once a single-module build's starting
    /// scope has been constructed. Keeps `builtin.kinds`, which command elaboration consults via
    /// `record_used_syntax_kinds`.
    pub fn release_single_module_scratch(&mut self) {
        let kinds = std::mem::take(&mut self.builtin.kinds);
        self.builtin = Scope { tokens: TokenTable::default(), cats: Default::default(), scoped: Default::default(), deferred_scoped: Default::default(), active: Default::default(), kinds };
        self.scopes = FxHashMap::default();
        self.layers = Vec::new();
        self.bases = FxHashMap::default();
        self.base_layers = FxHashMap::default();
        self.dependencies = FxHashSet::default();
        self.modules = FxHashMap::default();
        self.lane_modules = FxHashMap::default();
        self.memo = self.memo.fresh();
        self.g.retain_decl_infos();
        self.g.shrink_to_fit();
    }
    fn bases_dependency(&self, module: &str) -> bool {
        self.dependencies.contains(module) || self.flat.as_ref().is_some_and(|f| f.ps_dep_contains(module))
    }
    /// Freeze the dependency module set before the driver adds source modules.
    pub fn dependencies(&mut self, export: &Export) {
        self.dependencies = export.module_names().into_iter().map(str::to_owned).collect();
    }
    pub fn warm(&mut self, src: &mut Src, export: &Export, prefixes: &[Vec<String>]) {
        // Number each distinct edge in first-use order, so compiling a module's parser entries reads
        // the same category environment as the first import that reached it.
        let mut edges = FxHashMap::default();
        let mut paths = Vec::new();
        let mut children = vec![0usize];
        let mut finished = FxHashMap::default();
        for prefix in prefixes {
            let mut parent = 0;
            for module in prefix {
                let edge = (parent, module.as_str());
                parent = *edges.entry(edge).or_insert_with(|| {
                    paths.push(edge);
                    children[parent] += 1;
                    children.push(0);
                    paths.len()
                });
            }
            finished.insert(parent, prefix);
        }
        // Only branch points need a copy. A module can update its predecessor's scope in place once
        // the other children have taken theirs. Keep the completed scopes for the files that use them.
        let mut live = FxHashMap::default();
        live.insert(0, self.builtin.clone());
        // By layer: whether its scope went through a module not all of whose entries read.
        let mut tainted = vec![false];
        if let Some(prefix) = finished.get(&0) {
            self.bases.insert(prefix.to_vec(), self.builtin.clone());
        }
        for (index, (parent, module)) in paths.into_iter().enumerate() {
            children[parent] -= 1;
            let mut scope = if children[parent] == 0 {
                live.remove(&parent).expect("live parser prefix")
            } else {
                live[&parent].clone()
            };
            // A module whose entries do not all read before any module is built (a parser alias or Lean-written parser
            // its imports' initializers provide) is read again, with its importers' bases, after a module's header ran
            // them: a failure here is not kept.
            let complete = self.apply_module(src, export, &mut scope, module, Failures::Retry);
            let layer = index + 1;
            tainted.push(tainted[parent] || !complete);
            if !tainted[layer] && let Some(prefix) = finished.get(&layer) {
                self.bases.insert(prefix.to_vec(), scope.clone());
            }
            if children[layer] != 0 { live.insert(layer, scope); }
        }
        self.g.shrink_to_fit();
    }
    /// Completed dependency scopes live in `bases`; intermediate import layers and evaluated constants are
    /// rebuildable scratch, just as when the compiled parser environment is loaded from its cache.
    pub(super) fn release_dependency_scratch(&mut self) {
        self.scopes = FxHashMap::default();
        self.layers = Vec::new();
        self.base_layers = FxHashMap::default();
        self.memo = self.memo.fresh();
        self.g.shrink_to_fit();
    }
    fn base(&mut self, src: &mut Src, export: &Export, prefix: &[String]) -> usize {
        if let Some(&layer) = self.base_layers.get(prefix) { return layer; }
        if self.layers.is_empty() { self.layers.push(Some(Box::new(self.builtin.clone()))); }
        let layer = if let Some(scope) = self.bases.get(prefix) {
            let layer = self.layers.len();
            self.layers.push(Some(Box::new(scope.clone())));
            layer
        } else {
            let layer = self.extend_scope(src, export, 0, prefix);
            self.bases.insert(prefix.to_vec(), self.checkpoint(layer).clone());
            layer
        };
        self.base_layers.insert(prefix.to_vec(), layer);
        layer
    }
    fn checkpoint(&self, layer: usize) -> &Scope {
        self.layers[layer].as_deref().expect("materialized parser scope")
    }

    /// Store scopes at requested endpoints and shared forks. A new fork inside an existing path
    /// replays its compiled entries from the nearest checkpoint, in their original import order.
    fn extend_scope<S: AsRef<str>>(&mut self, src: &mut Src, export: &Export, mut layer: usize, order: &[S]) -> usize {
        let mut checkpoint = layer;
        let mut from = 0;
        let mut matched = 0;
        for module in order {
            let Some(&next) = self.scopes.get(&(layer, module.as_ref().to_owned())) else { break };
            layer = next;
            matched += 1;
            if self.layers[layer].is_some() {
                checkpoint = layer;
                from = matched;
            }
        }
        if layer != checkpoint {
            let mut scope = self.checkpoint(checkpoint).clone();
            for module in &order[from..matched] {
                self.apply_module(src, export, &mut scope, module.as_ref(), Failures::Keep);
            }
            self.layers[layer] = Some(Box::new(scope));
        }
        if matched == order.len() { return layer; }

        let mut scope = self.checkpoint(layer).clone();
        for module in &order[matched..] {
            let module = module.as_ref();
            self.apply_module(src, export, &mut scope, module, Failures::Keep);
            let next = self.layers.len();
            self.scopes.insert((layer, module.to_owned()), next);
            self.layers.push(None);
            layer = next;
        }
        self.layers[layer] = Some(Box::new(scope));
        layer
    }

    /// Apply module `module`'s entries to `scope`: whether all of them read.
    fn apply_module(&mut self, src: &mut Src, export: &Export, scope: &mut Scope, module: &str, failures: Failures) -> bool {
        if export.module_entries_empty(module) {
            return true;
        }
        if let Some(entries) = self.module_get(module) {
            for (ns, entry) in entries.iter() {
                match ns {
                    None => scope.apply(entry),
                    Some(ns) => scope.scoped.entry(*ns).or_default().push_back(entry.clone()),
                }
            }
            return true;
        }
        if let Some(flat) = &self.flat
            && let Some(entries) = flat.ps_module_slice(module)
        {
            flat.apply_flat_module(entries, scope);
            return true;
        }
        let (entries, complete) = self.module_entries(src, export, scope, module, failures);
        for (ns, entry) in entries.iter() {
            match ns {
                None => scope.apply(entry),
                Some(ns) => scope.scoped.entry(*ns).or_default().push_back(entry.clone()),
            }
        }
        complete
    }

    fn apply_module_once_deferred(
        &mut self,
        src: &mut Src,
        export: &Export,
        scope: &mut Scope,
        deferred: &mut FxHashMap<Name, Vec<super::engine::DeferredScoped>>,
        module: &str,
    ) {
        if export.module_entries_empty(module) {
            return;
        }
        if let Some(entries) = self.module_get(module).cloned() {
            for (ns, entry) in entries.iter() {
                match ns {
                    None => scope.apply(entry),
                    Some(ns) => deferred.entry(*ns).or_default().push(super::engine::DeferredScoped::Decoded(entry.clone())),
                }
            }
            return;
        }
        if let Some(flat) = &self.flat
            && let Some(entries) = flat.ps_module_slice(module)
        {
            flat.apply_flat_module_once(entries, scope, deferred);
            return;
        }
        let mut cats: FxHashSet<Name> = scope.cats.keys().copied().collect();
        let mut mod_rc: Option<Arc<str>> = None;
        for (ns, e) in export.module_entries(module) {
            if let Some(ns) = ns {
                let mname = mod_rc.get_or_insert_with(|| Arc::from(module)).clone();
                deferred.entry(ns).or_default().push(super::engine::DeferredScoped::Raw(mname, e.to_owned()));
                continue;
            }
            match self.read_view(src, &cats, e) {
                Ok(x) => {
                    if let Scoped::Category(c, _) = &x {
                        cats.insert(*c);
                    }
                    scope.apply(&x);
                }
                Err(err) => {
                    self.failures.push((Name::ANON, format!("{module}: {err}")));
                }
            }
        }
    }

    #[allow(dead_code)]
    fn apply_module_once(&mut self, src: &mut Src, export: &Export, scope: &mut Scope, module: &str) {
        if export.module_entries_empty(module) {
            return;
        }
        if let Some(entries) = self.module_get(module).cloned() {
            for (ns, entry) in entries.iter() {
                match ns {
                    None => scope.apply(entry),
                    Some(ns) => scope.scoped.entry(*ns).or_default().push_back(entry.clone()),
                }
            }
            return;
        }
        if let Some(flat) = &self.flat
            && let Some(entries) = flat.ps_module_slice(module)
        {
            flat.apply_flat_module(entries, scope);
            return;
        }
        let mut cats: FxHashSet<Name> = scope.cats.keys().copied().collect();
        for (ns, e) in export.module_entries(module) {
            match self.read_view(src, &cats, e) {
                Ok(x) => {
                    if let Scoped::Category(c, _) = &x {
                        cats.insert(*c);
                    }
                    match ns {
                        None => scope.apply(&x),
                        Some(ns) => scope.scoped.entry(ns).or_default().push_back(x),
                    }
                }
                Err(err) => {
                    self.failures.push((Name::ANON, format!("{module}: {err}")));
                }
            }
        }
    }

    /// Read module `m`'s entries in this process, a lanes build's zygote, so that the processes it forks next share them
    /// instead of each reading them: in the scope of the categories every importer of `m` has when it reads them (the
    /// builtin ones and those of the modules `m` imports publicly, transitively, [`Export::public_closure`]), and kept
    /// only when all of them read. An importer's own read then gives the same: with more categories in scope a read
    /// fails less and makes the same parsers. One that does not all read here is left to the importers, which read it
    /// with their own categories ([`Failures::Keep`]).
    pub fn compile_module(&mut self, src: &mut Src, export: &Export, m: &str) {
        assert!(!self.lane_mode, "a lane's parser entries are its own");
        if !export.has_module(m) || export.module_entries_empty(m) || self.has_compiled_module(m) { return; }
        let mut cats: FxHashSet<Name> = self.builtin.cats.keys().copied().collect();
        export.public_global_categories(m, &mut cats);
        let failures = self.failures.len();
        let pid_start = self.g.next_pid();
        let entries = export.module_entries(m);
        let mut out = Vec::with_capacity(entries.len());
        let mut added_decls = Vec::new();
        let complete = entries.into_iter().all(|(ns, e)| {
            let decl_to_track = match e {
                super::flat_export::EntryView::Parser { decl, .. } if self.decl_get(&decl).is_none() => Some(decl),
                _ => None,
            };
            let f_before = self.failures.len();
            match self.read_view(src, &cats, e) {
                Ok(x) => {
                    if let Some(d) = decl_to_track {
                        added_decls.push(d);
                    }
                    if self.failures.len() != f_before {
                        return false;
                    }
                    if let Scoped::Category(c, _) = &x { cats.insert(*c); }
                    out.push((ns, x));
                    true
                }
                Err(_) => false,
            }
        });
        if !complete {
            // Do not cache an incomplete module or leave `P::Unsupported` decl/memo/decl_nodes entries behind so
            // importers with all required IR loaded compile the module cleanly with its real `First` tokens.
            let failed_decls: Vec<Name> = self.failures[failures..]
                .iter()
                .map(|&(d, _)| d)
                .filter(|&d| d != Name::ANON)
                .collect();
            let rolled_back = self.g.remove_decl_nodes_from(pid_start);
            for d in failed_decls.into_iter().chain(rolled_back) {
                if self.decl_get(&d).is_some_and(|(_, p)| p >= pid_start) {
                    self.forget_decl(d);
                }
            }
            for d in added_decls {
                self.forget_decl(d);
            }
            // Drop any ordinary definitions memoized during the failed evaluation (e.g. an abbreviation-typed
            // wrapper holding `V::P(hole)` with no `decl_nodes` entry).
            self.memo = self.memo.fresh();
            self.failures.truncate(failures);
            return;
        }
        self.failures.truncate(failures);
        self.modules.insert(m.to_string(), Rc::new(out));
    }

    /// Read the parser entries of every module of `export` ([`Parsers::compile_module`]), a lanes build's zygote's
    /// dependencies at its start, its graph then shrunk to what it holds, as [`Parsers::warm`] leaves it.
    pub fn compile_modules(&mut self, src: &mut Src, export: &Export) {
        let mut modules: Vec<&str> = export.module_names();
        modules.sort_unstable();
        for m in modules { self.compile_module(src, export, m); }
        self.g.shrink_to_fit();
    }

    /// A module's entries, with the namespace each scoped one is scoped to, read once, and whether all of them read:
    /// with [`Failures::Retry`], a module not all of whose entries read is read again the next time.
    fn module_entries(&mut self, src: &mut Src, export: &Export, scope: &Scope, m: &str, failures: Failures) -> (Rc<Vec<(Option<Name>, Scoped)>>, bool) {
        if let Some(es) = self.module_get(m) {
            return (es.clone(), true);
        }
        let mut complete = true;
        let mut out = Vec::new();
        let failures_start = self.failures.len();
        let pid_start = self.g.next_pid();
        let mut added_decls = Vec::new();
        // The categories syntax may refer to: those in scope, and those the module declares before.
        let mut cats: FxHashSet<Name> = scope.cats.keys().copied().collect();
        for (ns, e) in export.module_entries(m) {
            let decl_to_track = if failures == Failures::Retry {
                match e {
                    super::flat_export::EntryView::Parser { decl, .. } if self.decl_get(&decl).is_none() => Some(decl),
                    _ => None,
                }
            } else {
                None
            };
            let f_before = self.failures.len();
            match self.read_view(src, &cats, e) {
                Ok(x) => {
                    if let Some(d) = decl_to_track {
                        added_decls.push(d);
                    }
                    if failures == Failures::Retry && self.failures.len() != f_before {
                        complete = false;
                    }
                    if let Scoped::Category(c, _) = &x {
                        cats.insert(*c);
                    }
                    out.push((ns, x))
                }
                Err(err) => {
                    complete = false;
                    if failures == Failures::Keep { self.failures.push((Name::ANON, format!("{m}: {err}"))); }
                }
            }
        }
        if !complete && failures == Failures::Retry {
            let failed_decls: Vec<Name> = self.failures[failures_start..]
                .iter()
                .map(|&(d, _)| d)
                .filter(|&d| d != Name::ANON)
                .collect();
            let rolled_back = self.g.remove_decl_nodes_from(pid_start);
            for d in failed_decls.into_iter().chain(rolled_back) {
                if self.decl_get(&d).is_some_and(|(_, p)| p >= pid_start) {
                    self.forget_decl(d);
                }
            }
            for d in added_decls {
                self.forget_decl(d);
            }
            self.memo = self.memo.fresh();
            self.failures.truncate(failures_start);
        }
        let out = Rc::new(out);
        if complete || failures == Failures::Keep { self.module_insert(m.to_string(), out.clone()); }
        (out, complete)
    }

    /// An entry with its parser read (`ParserExtension.OLeanEntry.toEntry`), the categories in scope being
    /// `cats`.
    pub fn read(&mut self, src: &mut Src, cats: &FxHashSet<Name>, e: &Entry) -> R<Scoped> {
        self.read_view(src, cats, e.as_view())
    }

    pub fn read_view(&mut self, src: &mut Src, cats: &FxHashSet<Name>, e: super::flat_export::EntryView<'_>) -> R<Scoped> {
        use super::flat_export::EntryView;
        Ok(match e {
            EntryView::Token(t) => Scoped::Token(t.into()),
            EntryView::Kind(k) => Scoped::Kind(k),
            EntryView::Category { cat, decl, behavior } => {
                let f = self.c.mk_category_antiquot;
                let mut bsrc = src.builtin();
                let antiquot = self.eval(&mut bsrc, |e| e.apply_parser(f, vec![V::Name(cat)]))?;
                Scoped::Category(cat, Category { decl, behavior, tables: Tables::default(), antiquot, decls: Default::default() }.into())
            }
            EntryView::Parser { cat, decl, prio } => {
                let (leading, p) = self.parser_of_decl(src, cats, decl).map_err(|e| format!("{}: {e}", src.names().display(decl)))?;
                let first = self.g.info(p).first.clone();
                Scoped::Parser { cat, decl, leading, p, prio, first }
            }
        })
    }

    /// Forget the parser read of declaration `d`, which left the environment: a declaration of the name is read anew.
    pub fn forget_decl(&mut self, d: Name) {
        let removed = if self.lane_mode {
            let prev = self.decl_get(&d);
            if prev.is_some() {
                if self.decls.contains_key(&d)
                    || (!self.removed_decls.contains(&d) && self.flat.as_ref().is_some_and(|f| f.ps_decl_get(d).is_some()))
                {
                    self.lane_decls.insert(d, None);
                } else {
                    self.lane_decls.remove(&d);
                }
            }
            prev
        } else {
            let prev = self.decl_get(&d);
            self.decls.remove(&d);
            if self.flat.as_ref().is_some_and(|f| f.ps_decl_get(d).is_some()) {
                self.removed_decls.insert(d);
            }
            prev
        };
        if let Some((_, p)) = removed && self.g.decl_get(&d) == Some(p) {
            self.g.decl_remove(&d);
        }
    }

    /// The parser declaration `d`, which could not be read where Lean does not run (a builtin table), read as a parser
    /// written in Lean: its unsupported node becomes the Lean parser's alias. A failure is recorded, so that a parse
    /// reaching it reports it unsupported.
    pub fn bind_lean_pid(&mut self, src: &mut Src, pid: Pid) -> Result<(), (Name, String)> {
        if let PView::Lean(h, _, _) = self.g.node_view(pid)
            && h != super::engine::UNBOUND_LEAN_HANDLE
        {
            return Ok(());
        }
        if self.g.is_lean_bind_failed(pid) {
            return Ok(());
        }
        let Some((parser, args)) = self.g.pending_lean_bind(pid).cloned() else {
            let decl = match self.g.node_view(pid) {
                PView::Lean(_, d, _) => d,
                _ => Name::ANON,
            };
            let err = format!("missing binding entry for cached Lean parser {}", src.names().display(decl));
            self.g.mark_lean_bind_failed(pid, err.clone());
            return Err((decl, err));
        };
        match src.lean_eval(parser, &args, &mut self.g) {
            Ok((h, _)) => {
                self.g.set_lean_handle(pid, h);
                Ok(())
            }
            Err(e) => {
                self.g.mark_lean_bind_failed(pid, e.clone());
                Err((parser.name(), e))
            }
        }
    }

    pub fn read_in_lean(&mut self, src: &mut Src, d: Name) -> R<Vec<(Pid, super::engine::First, Vec<super::tokens::TokenStr>)>> {
        let holes = self.g.unsupported_decl_holes(d);
        let r = self.eval(src, |e| e.lean_parser(d, Vec::new()));
        match r {
            Ok(p) => {
                let upgraded = self.g.upgrade_holes(&holes, p);
                for (pid, first, tokens) in &upgraded {
                    self.upgraded_first.push((*pid, first.clone(), tokens.clone()));
                }
                Ok(upgraded)
            }
            Err(e) => {
                self.g.mark_lean_unreadable(d);
                Err(e)
            }
        }
    }

    /// Whether the parser declaration `d` was read but could not be, where Lean did not run.
    pub fn unreadable_without_lean(&self, d: Name) -> bool {
        self.g.has_unsupported_decl_hole(d)
    }

    /// Record a parser declaration that cannot be read, so that a parse naming it fails rather than asks
    /// for it again.
    pub fn mark_unsupported(&mut self, d: Name) {
        let u = self.g.add(P::Unsupported(d));
        self.g.info(u);
        self.g.decl_insert(d, u);
    }

    /// The context a command is parsed in.
    pub fn ctx(scope: Arc<Scope>) -> Ctx {
        Ctx { prec: 0, quot_depth: 0, suppress_inside_quot: false, saved_pos: None, forbidden: Rc::new(Vec::new()), scope, opened: Rc::new(Vec::new()), verso: false, verso_module: None }
    }
}

/// `addParser`.
pub fn add_parser(g: &mut Graph, scope: &mut Scope, cat: Name, decl: Name, leading: bool, p: Pid, prio: u32) -> R<()> {
    let first = g.info(p).first.clone();
    scope.cats.get_mut(&cat).ok_or("unknown parser category")?.add(decl, leading, p, prio, &first);
    Ok(())
}

/// Remove a declaration's parser from a category (the scaffold's view of a scoped parser going out of scope).
pub fn remove_parser(scope: &mut Scope, cat: Name, decl: Name) {
    let Some(ct) = scope.cats.get_mut(&cat) else { return };
    ct.remove_parser(decl);
}

/// What reading a module's parser entries does with an entry that does not read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Failures {
    /// Record it, and keep the module's other entries for good.
    Keep,
    /// Read the module again the next time: before a module's header ran its imports' initializers, which may provide
    /// what the entry reads.
    Retry,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::Base;
    use crate::parse::state::Module;

    #[test]
    fn saved_parser_scopes_keep_token_candidates_in_registration_order() {
        let mut st = crate::env::Store::empty();
        let first_name = st.names.len();
        let mut ps = Parsers::empty(&mut st.names);
        let cat = st.names.of("term");
        let first = st.names.of("left");
        let second = st.names.of("right");
        ps.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));
        let register = |scope: &mut Scope, decl, p, prio| scope.apply(&Scoped::Parser {
            cat, decl, p, prio, leading: true, first: super::super::engine::First::Tokens(vec!["x".into(), "x".into()]),
        });
        register(&mut ps.builtin, first, 3, 100);
        let saved = ps.builtin.clone();
        register(&mut ps.builtin, second, 7, 25);
        assert_eq!(&*saved.cats[&cat].tables.leading_table["x"], &[(3, 100)]);
        let path = std::env::temp_dir().join(format!("leap-scope-order-test-{}", std::process::id()));
        let mut ps = super::super::cache::save(&path, &st, first_name, ps);
        let mut fresh = crate::env::Store::empty();
        let restored = super::super::cache::load(&path, &mut fresh).unwrap().builtin;
        let _ = std::fs::remove_file(&path);
        remove_parser(&mut ps.builtin, cat, first);
        assert_eq!(&*ps.builtin.cats[&cat].tables.leading_table["x"], &[(7, 25)]);
        assert_eq!(&*restored.cats[&cat].tables.leading_table["x"], &[(7, 25), (3, 100)]);
        assert_eq!(&*saved.cats[&cat].tables.leading_table["x"], &[(3, 100)]);
    }

    #[test]
    fn parser_scopes_share_forks_and_preserve_entry_order() {
        let mut names = Names::new();
        let ns = names.of("X");
        let mut parsers = Parsers::empty(&mut names);
        let exprs = Exprs::new(Base::default(), vec![], vec![], vec![]);
        let env = Env::new(vec![]);
        let mut tables = Plain { names: &mut names, ex: &exprs, env: &env, ns: &TopScope };
        let mut src = Src::new(&mut tables, None);
        let mut export = Export::default();
        for module in ["A", "B", "C", "D", "E"] {
            export.add(module.to_owned(), Module {
                entries: vec![(Some(ns), Entry::Token(module.into()))],
                ..Module::default()
            });
        }

        let root = parsers.base(&mut src, &export, &[]);
        for order in [&["A", "B", "C", "D"][..], &["A", "B", "E"], &["A"], &["A", "B"], &["A", "B", "C", "D"]] {
            let layer = parsers.extend_scope(&mut src, &export, root, order);
            let tokens: Vec<_> = parsers.checkpoint(layer).scoped[&ns].iter().map(|entry| match entry {
                Scoped::Token(token) => token.as_str(),
                _ => unreachable!(),
            }).collect();
            assert_eq!(tokens, order);
        }
        let a = parsers.scopes[&(root, "A".to_owned())];
        let b = parsers.scopes[&(a, "B".to_owned())];
        let c = parsers.scopes[&(b, "C".to_owned())];
        assert!(parsers.layers[c].is_none());
    }

    #[test]
    fn empty_project_import_extends_the_warmed_dependency_prefix() {
        let mut names = Names::new();
        let ns = names.of("X");
        let mut parsers = Parsers::empty(&mut names);
        let exprs = Exprs::new(Base::default(), vec![], vec![], vec![]);
        let env = Env::new(vec![]);
        let mut tables = Plain { names: &mut names, ex: &exprs, env: &env, ns: &TopScope };
        let mut src = Src::new(&mut tables, None);
        let mut export = Export::default();
        for module in ["A", "B", "C"] {
            export.add(module.to_owned(), Module {
                entries: vec![(Some(ns), Entry::Token(module.into()))],
                ..Module::default()
            });
        }
        parsers.dependencies(&export);
        parsers.warm(&mut src, &export, &[vec!["A".into()], vec!["A".into(), "C".into()]]);
        export.add("Bridge".into(), Module::default());
        export.mark_empty_built("Bridge");
        parsers.layer_for_lane();
        let imports = ["A", "Bridge", "B"].map(|m| Import { module: m.into(), exported: true, all: false });
        let scope = parsers.scope(&mut src, &export, &imports, true);
        let tokens: Vec<_> = scope.scoped[&ns].iter().map(|entry| match entry {
            Scoped::Token(token) => token.as_str(),
            _ => unreachable!(),
        }).collect();
        assert_eq!(tokens, ["A", "B"]);
    }

    #[test]
    fn release_single_module_scratch_preserves_builtin_kinds() {
        let mut names = Names::new();
        let kind = names.of("Lean.Parser.Command.theorem");
        let mut parsers = Parsers::empty(&mut names);
        parsers.builtin.kinds.insert(kind);
        parsers.release_single_module_scratch();
        assert!(parsers.builtin.kinds.contains(&kind));
    }

    #[test]
    fn scope_reindex_parser_moves_upgraded_parser_from_unindexed_to_token_table() {
        use super::super::engine::First;
        let mut names = Names::new();
        let cat = names.of("term");
        let ns = names.of("ScopedNs");
        let decl_lead = names.of("Mathlib.Tactic.superscriptTerm");
        let decl_trail = names.of("Custom.trailing");
        let decl_scoped = names.of("ScopedNs.custom");
        let mut ps = Parsers::empty(&mut names);
        ps.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));
        let p_lead: Pid = 10;
        let p_trail: Pid = 11;
        let p_scoped: Pid = 12;

        // Register all three initially as unindexed (`First::Unknown`), matching a `P::Unsupported` placeholder.
        ps.builtin.apply(&Scoped::Parser {
            cat, decl: decl_lead, leading: true, p: p_lead, prio: 1024, first: First::Unknown,
        });
        ps.builtin.apply(&Scoped::Parser {
            cat, decl: decl_trail, leading: false, p: p_trail, prio: 50, first: First::Unknown,
        });
        ps.builtin.scoped.entry(ns).or_default().push_back(Scoped::Parser {
            cat, decl: decl_scoped, leading: true, p: p_scoped, prio: 100, first: First::Unknown,
        });
        assert_eq!(ps.builtin.cats[&cat].tables.leading_parsers, vec![(p_lead, 1024)]);
        assert_eq!(ps.builtin.cats[&cat].tables.trailing_parsers, vec![(p_trail, 50)]);
        assert!(!ps.builtin.cats[&cat].tables.leading_table.contains_key("⁻"));

        // Upgrading with `First::Unknown` and no tokens is a no-op (`needs_reindex == false`).
        assert!(!ps.builtin.needs_reindex(p_lead, &First::Unknown, &[]));

        // Upgrading `p_lead` with `First::Tokens(["⁻", "$"])` moves it out of `leading_parsers` and into
        // `leading_table["⁻"]` and `leading_table["$"]` so unrelated tokens like `"⁻¹'"` never dispatch to it.
        let lead_first = First::Tokens(vec!["⁻".into(), "$".into()]);
        let lead_tokens = vec!["⁻".into(), "$".into()];
        assert!(ps.builtin.needs_reindex(p_lead, &lead_first, &lead_tokens));
        ps.builtin.reindex_parser(p_lead, &lead_first, &lead_tokens);
        assert!(ps.builtin.cats[&cat].tables.leading_parsers.is_empty());
        assert_eq!(&*ps.builtin.cats[&cat].tables.leading_table["⁻"], &[(p_lead, 1024)]);
        assert_eq!(&*ps.builtin.cats[&cat].tables.leading_table["$"], &[(p_lead, 1024)]);
        assert!(!ps.builtin.cats[&cat].tables.leading_table.contains_key("⁻¹'"));
        assert!(ps.builtin.tokens.contains("⁻") && ps.builtin.tokens.contains("$"));
        assert!(!ps.builtin.needs_reindex(p_lead, &lead_first, &lead_tokens));

        // Same for trailing parsers; non-reserved `First` keys (e.g. `ident`) are NOT added to `scope.tokens`.
        let trail_first = First::Tokens(vec!["ident".into()]);
        assert!(ps.builtin.needs_reindex(p_trail, &trail_first, &[]));
        ps.builtin.reindex_parser(p_trail, &trail_first, &[]);
        assert!(ps.builtin.cats[&cat].tables.trailing_parsers.is_empty());
        assert_eq!(&*ps.builtin.cats[&cat].tables.trailing_table["ident"], &[(p_trail, 50)]);
        assert!(!ps.builtin.tokens.contains("ident"));

        // Inactive scoped entries also get updated without leaking reserved tokens into `scope.tokens` before
        // activation, while preserving `PInfo.tokens` (both for indexed `First` and `First::Unknown`) so activating
        // the namespace adds those tokens to the lexer trie.
        let ns_unknown = names.of("ScopedUnknownNs");
        let decl_scoped_unknown = names.of("ScopedUnknownNs.manyTok");
        let p_scoped_unknown: Pid = 13;
        ps.builtin.tokens.insert("!");
        ps.builtin.tokens.insert("?");
        ps.builtin.scoped.entry(ns_unknown).or_default().push_back(Scoped::Parser {
            cat, decl: decl_scoped_unknown, leading: true, p: p_scoped_unknown, prio: 100, first: First::Unknown,
        });

        let scoped_first = First::Tokens(vec!["!!".into()]);
        let scoped_tokens = vec!["!!".into()];
        assert!(ps.builtin.needs_reindex(p_scoped, &scoped_first, &scoped_tokens));
        ps.builtin.reindex_parser(p_scoped, &scoped_first, &scoped_tokens);
        assert!(!ps.builtin.needs_reindex(p_scoped, &scoped_first, &scoped_tokens));
        assert_eq!(ps.builtin.tokens.longest_match(b"!!x", 0), Some(1));
        ps.builtin.activate(ns);
        assert!(ps.builtin.cats[&cat].tables.leading_parsers.is_empty());
        assert_eq!(&*ps.builtin.cats[&cat].tables.leading_table["!!"], &[(p_scoped, 100)]);
        assert_eq!(ps.builtin.tokens.longest_match(b"!!x", 0), Some(2));

        let unknown_tokens = vec!["??".into()];
        assert!(ps.builtin.needs_reindex(p_scoped_unknown, &First::Unknown, &unknown_tokens));
        ps.builtin.reindex_parser(p_scoped_unknown, &First::Unknown, &unknown_tokens);
        assert!(!ps.builtin.needs_reindex(p_scoped_unknown, &First::Unknown, &unknown_tokens));
        assert_eq!(ps.builtin.tokens.longest_match(b"??x", 0), Some(1));
        ps.builtin.activate(ns_unknown);
        assert_eq!(ps.builtin.tokens.longest_match(b"??x", 0), Some(2));
    }

    #[test]
    fn compile_module_skips_caching_module_whose_parser_records_unsupported_failure() {
        let mut st = crate::env::Store::empty();
        let cat = st.names.of("term");
        let parser_ty_name = st.names.of("Lean.Parser.Parser");
        let parser_abbrev = st.names.of("Mathlib.Tactic.MyParser");
        let decl = st.names.of("Mathlib.Tactic.superscriptTerm");
        let mid = st.names.of("Mathlib.Tactic.superscriptMid");
        let helper = st.names.of("Mathlib.Tactic.superscriptHelper");
        let bad_fn = st.names.of("Mathlib.Util.Superscript.scriptFnNoAntiquot");
        let mut parsers = Parsers::empty(&mut st.names);
        parsers.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));

        // Define `decl : Lean.Parser.Parser := mid`, `mid : MyParser := helper`, `helper : Lean.Parser.Parser := bad_fn`
        // where `MyParser` is an abbreviation of `Lean.Parser.Parser` (so `mid` is memoized as an ordinary def without
        // a `decl_nodes` entry) and `bad_fn` is unknown so `helper` records a failure and yields `P::Unsupported`.
        let ty_expr = st.ex.intern_persisted(
            &st.lv,
            crate::expr::Node::of(crate::expr::E::Const(parser_ty_name, crate::level::Levels(0))),
        ).unwrap();
        let abbrev_ty_expr = st.ex.intern_persisted(
            &st.lv,
            crate::expr::Node::of(crate::expr::E::Const(parser_abbrev, crate::level::Levels(0))),
        ).unwrap();
        let mid_expr = st.ex.intern_persisted(
            &st.lv,
            crate::expr::Node::of(crate::expr::E::Const(mid, crate::level::Levels(0))),
        ).unwrap();
        let helper_expr = st.ex.intern_persisted(
            &st.lv,
            crate::expr::Node::of(crate::expr::E::Const(helper, crate::level::Levels(0))),
        ).unwrap();
        let val_expr = st.ex.intern_persisted(
            &st.lv,
            crate::expr::Node::of(crate::expr::E::Const(bad_fn, crate::level::Levels(0))),
        ).unwrap();
        let env = Env::new(vec![
            crate::env::Const {
                name: helper,
                lparams: Vec::new(),
                ty: ty_expr,
                kind: crate::env::Kind::Def {
                    value: val_expr,
                    hints: crate::env::Hints::Opaque,
                    all: crate::env::Block::Alone,
                    partial: false,
                },
                unsafe_: false,
            },
            crate::env::Const {
                name: mid,
                lparams: Vec::new(),
                ty: abbrev_ty_expr,
                kind: crate::env::Kind::Def {
                    value: helper_expr,
                    hints: crate::env::Hints::Abbrev,
                    all: crate::env::Block::Alone,
                    partial: false,
                },
                unsafe_: false,
            },
            crate::env::Const {
                name: decl,
                lparams: Vec::new(),
                ty: ty_expr,
                kind: crate::env::Kind::Def {
                    value: mid_expr,
                    hints: crate::env::Hints::Opaque,
                    all: crate::env::Block::Alone,
                    partial: false,
                },
                unsafe_: false,
            },
        ]);
        let mut export = Export::default();
        export.add("Mathlib.Util.Superscript".into(), Module {
            entries: vec![(None, Entry::Parser { cat, decl, prio: 1024 })],
            ..Module::default()
        });

        let mut tables = Plain { names: &mut st.names, ex: &st.ex, env: &env, ns: &TopScope };
        let mut src = Src::new(&mut tables, None);
        parsers.compile_module(&mut src, &export, "Mathlib.Util.Superscript");

        assert!(
            !parsers.has_compiled_module("Mathlib.Util.Superscript"),
            "compile_module must not cache a module whose parser recorded an Unsupported failure"
        );
        assert!(
            parsers.decl_get(&decl).is_none(),
            "failed compile_module must not leave a stale entry in decls"
        );
        assert!(
            !parsers.unreadable_without_lean(decl) && !parsers.unreadable_without_lean(helper),
            "failed compile_module must not leave orphan unsupported decl_nodes"
        );

        // A second read must also fail rather than reusing a memoized `mid -> V::P(helper_hole)` and caching
        // the module with an un-upgradeable Unsupported PID.
        parsers.compile_module(&mut src, &export, "Mathlib.Util.Superscript");
        assert!(
            !parsers.has_compiled_module("Mathlib.Util.Superscript"),
            "second compile_module must not reuse memoized ordinary defs pointing to rolled-back Unsupported holes"
        );
        assert!(parsers.decl_get(&decl).is_none());
        assert!(!parsers.unreadable_without_lean(decl) && !parsers.unreadable_without_lean(helper));
    }

    #[test]
    fn upgrade_holes_refreshes_cached_info_for_holes_and_dependent_wrappers() {
        use super::super::engine::{First, P};
        let mut names = Names::new();
        let cat = names.of("term");
        let helper_decl = names.of("Mathlib.Util.Superscript.helper");
        let wrapper_decl = names.of("Mathlib.Tactic.superscriptTerm");
        let seq_decl = names.of("Mathlib.Tactic.barThenSuper");
        let many_decl = names.of("Mathlib.Tactic.manySuper");
        let mut ps = Parsers::empty(&mut names);
        ps.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));

        let helper_hole = ps.g.add(P::Unsupported(helper_decl));
        ps.g.decl_node_insert(helper_hole, helper_decl);
        ps.g.decl_insert(helper_decl, helper_hole);
        let wrapper_alias = ps.g.add(P::Alias(helper_hole));
        ps.g.decl_insert(wrapper_decl, wrapper_alias);
        let sym_bar = ps.g.add(P::SymbolNoAntiquot("bar".into()));
        let wrapper_seq = ps.g.add(P::AndThen(sym_bar, helper_hole));
        ps.g.decl_insert(seq_decl, wrapper_seq);
        let wrapper_many = ps.g.add(P::ManyNoAntiquot(helper_hole));
        ps.g.decl_insert(many_decl, wrapper_many);

        // Compute initial infos before upgrade (`wrapper_alias` and `wrapper_many` start with `First::Unknown`).
        assert_eq!(ps.g.info(helper_hole).first, First::Unknown);
        assert_eq!(ps.g.info(wrapper_alias).first, First::Unknown);
        assert_eq!(ps.g.info(wrapper_seq).first, First::Tokens(vec!["bar".into()]));
        assert_eq!(ps.g.info(wrapper_many).first, First::Unknown);

        ps.builtin.apply(&Scoped::Parser {
            cat, decl: wrapper_decl, leading: true, p: wrapper_alias, prio: 1024, first: First::Unknown,
        });
        assert_eq!(ps.builtin.cats[&cat].tables.leading_parsers, vec![(wrapper_alias, 1024)]);

        let target = ps.g.add(P::SymbolNoAntiquot("⁻".into()));
        let upgraded = ps.g.upgrade_holes(&[helper_hole], target);

        // Cached info is refreshed for the hole itself and every dependent root (`parserOfStack` lookup never panics).
        let mut hole_tokens = Vec::new();
        ps.g.for_each_info_cached_token(helper_hole, |tk| hole_tokens.push(tk.to_owned()));
        assert_eq!(hole_tokens, vec!["⁻"]);

        let mut wrapper_tokens = Vec::new();
        ps.g.for_each_info_cached_token(wrapper_alias, |tk| wrapper_tokens.push(tk.to_owned()));
        assert_eq!(wrapper_tokens, vec!["⁻"]);

        let mut seq_tokens = Vec::new();
        ps.g.for_each_info_cached_token(wrapper_seq, |tk| seq_tokens.push(tk.to_owned()));
        assert_eq!(seq_tokens, vec!["bar", "⁻"]);

        assert!(upgraded.iter().any(|(p, f, t)| *p == helper_hole && *f == First::Tokens(vec!["⁻".into()]) && t == &["⁻".into()]));
        assert!(upgraded.iter().any(|(p, f, t)| *p == wrapper_alias && *f == First::Tokens(vec!["⁻".into()]) && t == &["⁻".into()]));
        assert!(upgraded.iter().any(|(p, f, t)| *p == wrapper_seq && *f == First::Tokens(vec!["bar".into()]) && t == &["bar".into(), "⁻".into()]));
        assert!(upgraded.iter().any(|(p, f, t)| *p == wrapper_many && *f == First::Unknown && t == &["⁻".into()]));

        for (pid, first, tokens) in &upgraded {
            if ps.builtin.needs_reindex(*pid, first, tokens) {
                ps.builtin.reindex_parser(*pid, first, tokens);
            }
        }
        assert!(ps.builtin.cats[&cat].tables.leading_parsers.is_empty());
        assert_eq!(&*ps.builtin.cats[&cat].tables.leading_table["⁻"], &[(wrapper_alias, 1024)]);
        assert!(ps.builtin.tokens.contains("⁻"));
    }

    #[test]
    fn builtin_wrapper_reindexes_and_updates_lexer_tokens_after_cache_reload() {
        use super::super::engine::{First, P};
        let mut st = crate::env::Store::empty();
        let first_name = st.names.len();
        let cat = st.names.of("term");
        let helper_decl = st.names.of("Builtin.helper");
        let wrapper_decl = st.names.of("Builtin.bangBang");
        let mut ps = Parsers::empty(&mut st.names);
        ps.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));
        // Only "!" is initially in the lexer token trie.
        ps.builtin.tokens.insert("!");

        let helper_hole = ps.g.add(P::Unsupported(helper_decl));
        ps.g.decl_node_insert(helper_hole, helper_decl);
        let wrapper_alias = ps.g.add(P::Alias(helper_hole));
        // Register via `add_parser` without `g.decl_insert` (matching `builtin_registration`), then round-trip
        // through `cache::save`/`cache::load` so `retain_decl_infos` drops `wrapper_alias`'s cached info.
        add_parser(&mut ps.g, &mut ps.builtin, cat, wrapper_decl, true, wrapper_alias, 1024).unwrap();
        let path = std::env::temp_dir().join(format!("leap-builtin-upgrade-test-{}", std::process::id()));
        let _saved = super::super::cache::save(&path, &st, first_name, ps);
        let mut fresh = crate::env::Store::empty();
        let mut restored = super::super::cache::load(&path, &mut fresh).unwrap();
        let _ = std::fs::remove_file(&path);

        assert!(restored.flat.as_ref().unwrap().lookup_info_idx(wrapper_alias).is_none());
        assert_eq!(restored.builtin.tokens.longest_match(b"!!x", 0), Some(1));

        let target = restored.g.add(P::SymbolNoAntiquot("!!".into()));
        let upgraded = restored.g.upgrade_holes(&[helper_hole], target);
        assert!(upgraded.iter().any(|(p, f, t)| *p == wrapper_alias && *f == First::Tokens(vec!["!!".into()]) && t == &["!!".into()]));

        for (pid, first, tokens) in &upgraded {
            if restored.builtin.needs_reindex(*pid, first, tokens) {
                restored.builtin.reindex_parser(*pid, first, tokens);
            }
        }
        assert!(restored.builtin.cats[&cat].tables.leading_parsers.is_empty());
        assert_eq!(&*restored.builtin.cats[&cat].tables.leading_table["!!"], &[(wrapper_alias, 1024)]);
        assert_eq!(restored.builtin.tokens.longest_match(b"!!x", 0), Some(2));
    }

    #[test]
    fn reindex_parser_preserves_registration_order_matching_eager_registration() {
        use super::super::engine::First;
        let mut st = crate::env::Store::empty();
        let first_name = st.names.len();
        let cat = st.names.of("term");
        let da = st.names.of("P.a");
        let db = st.names.of("P.b");
        let dc = st.names.of("P.c");
        let dd = st.names.of("P.d");
        let (pa, pb, pc, pd): (Pid, Pid, Pid, Pid) = (10, 20, 30, 40);
        let fx = First::Tokens(vec!["!!".into()]);
        let tx = vec!["!!".into()];

        // Eager registration in order: A, B, D, C (newest first -> [C, D, B, A]).
        let mut eager = Parsers::empty(&mut st.names);
        eager.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));
        eager.builtin.tokens.insert("!");
        eager.builtin.tokens.insert("!!");
        for (decl, p) in [(da, pa), (db, pb), (dd, pd), (dc, pc)] {
            eager.builtin.apply(&Scoped::Parser { cat, decl, leading: true, p, prio: 100, first: fx.clone() });
        }
        let expected = eager.builtin.cats[&cat].tables.leading_table["!!"].clone();
        assert_eq!(&*expected, &[(pc, 100), (pd, 100), (pb, 100), (pa, 100)]);

        // Lazy registration in the same order: A (unindexed), B ("!!"), D (unindexed), C ("!!"); upgrade A then D.
        let mut lazy = Parsers::empty(&mut st.names);
        lazy.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));
        lazy.builtin.tokens.insert("!");
        lazy.builtin.apply(&Scoped::Parser { cat, decl: da, leading: true, p: pa, prio: 100, first: First::Unknown });
        lazy.builtin.apply(&Scoped::Parser { cat, decl: db, leading: true, p: pb, prio: 100, first: fx.clone() });
        lazy.builtin.apply(&Scoped::Parser { cat, decl: dd, leading: true, p: pd, prio: 100, first: First::Unknown });
        lazy.builtin.apply(&Scoped::Parser { cat, decl: dc, leading: true, p: pc, prio: 100, first: fx.clone() });
        assert_eq!(lazy.builtin.tokens.longest_match(b"!!x", 0), Some(1));
        lazy.builtin.reindex_parser(pa, &fx, &tx);
        lazy.builtin.reindex_parser(pd, &fx, &tx);
        assert_eq!(&*lazy.builtin.cats[&cat].tables.leading_table["!!"], &*expected);
        assert_eq!(lazy.builtin.tokens.longest_match(b"!!x", 0), eager.builtin.tokens.longest_match(b"!!x", 0));

        // Also preserve order and lexer tokens across flat-parser save/reload when A and B live in `builtin` and C is added later.
        let mut persisted = Parsers::empty(&mut st.names);
        persisted.builtin.apply(&Scoped::Category(cat, Category {
            decl: cat, behavior: Behavior::Both, antiquot: 0, decls: Default::default(), tables: Tables::default(),
        }.into()));
        persisted.builtin.tokens.insert("!");
        persisted.builtin.apply(&Scoped::Parser { cat, decl: da, leading: true, p: pa, prio: 100, first: First::Unknown });
        persisted.builtin.apply(&Scoped::Parser { cat, decl: db, leading: true, p: pb, prio: 100, first: fx.clone() });
        let path = std::env::temp_dir().join(format!("leap-reindex-order-test-{}", std::process::id()));
        let _saved = super::super::cache::save(&path, &st, first_name, persisted);
        let mut fresh = crate::env::Store::empty();
        let mut restored = super::super::cache::load(&path, &mut fresh).unwrap().builtin;
        let _ = std::fs::remove_file(&path);
        restored.apply(&Scoped::Parser { cat, decl: dc, leading: true, p: pc, prio: 100, first: fx.clone() });
        restored.reindex_parser(pa, &fx, &tx);
        assert_eq!(&*restored.cats[&cat].tables.leading_table["!!"], &[(pc, 100), (pb, 100), (pa, 100)]);
        assert_eq!(restored.tokens.longest_match(b"!!x", 0), Some(2));
    }
}

