//! `syntax-check STOCK P=ROOT=ENV...`: the syntax-extending commands of every file that has them, run natively
//! against stock: each command's constants against stock's constants of the same name in the environment
//! snapshot ENV (type, value, hints and universe parameters), its parser entries against the parser-state change
//! stock's elaboration of the command made, and the file's constants of these kinds that no command produced.
//! The file is parsed by leap's parser with the stock-state scaffold (`parse-diff`'s), and the module's own
//! constants of these kinds are hidden until a command produces them.
use std::sync::Arc;
use super::{Host, Out, R};
use crate::elab::Elab;
use crate::elab::syntax_cmds::elab_host::ParserView;
use crate::env::Const;
use crate::expr::E;
use crate::name::Name;
use crate::parse::diff::{NsTrack, apply_stock_state, collect, parse_json, stx_json};
use crate::parse::engine::Scope;
use crate::parse::module::{Frontend, Kind};
use crate::parse::parsers::{AliasInfo, Parsers, Plain, Src, TopScope};
use crate::parse::state::{Entry, Export};
use crate::parse::stx::Stx;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;

/// The command kinds this module elaborates, as the census names them.
const KINDS: [&str; 7] = ["syntax", "syntaxAbbrev", "syntaxCat", "notation", "mixfix", "macro", "macro_rules"];

/// The types of the constants these commands produce.
const TYPES: [&str; 5] = ["Lean.ParserDescr", "Lean.TrailingParserDescr", "Lean.Parser.Category", "Lean.Macro", "Lean.PrettyPrinter.Unexpander"];

struct Checker<'a> {
    e: &'a mut Elab<crate::meta::Meta>,
    scope: Arc<Scope>,
    aliases: &'a FxHashMap<Name, AliasInfo>,
    /// The module's own constants of the commands' kinds, hidden until produced.
    hidden: FxHashSet<Name>,
    made: FxHashMap<Name, Const>,
    src: std::sync::Arc<str>,
    fresh: u64,
    /// The node kinds the file's commands declared so far.
    kinds: FxHashSet<Name>,
}

/// `base._@.module._hyg.k`, Lean's macro-scoped name.
fn hygienic(names: &mut crate::name::Names, base: &str, module: Name, k: u64) -> Name {
    let b = names.str(Name::ANON, base);
    let at = names.str(b, "_@");
    let m = names.append(at, module);
    let hyg = names.str(m, "_hyg");
    names.num(hyg, k)
}

impl Host for Checker<'_> {
    fn log_error(&mut self, reference: &crate::syntax::Syntax, message: String) -> R<()> {
        self.e.log_at(reference, crate::elab::log::Severity::Error, message.into()).map_err(|e| format!("{e:?}").into())
    }
    fn st(&mut self) -> &mut crate::env::Store {
        &mut self.e.m.st
    }
    fn st_ref(&self) -> &crate::env::Store {
        &self.e.m.st
    }
    fn find(&self, n: Name) -> Option<&Const> {
        if let Some(c) = self.made.get(&n) {
            return Some(c);
        }
        if self.hidden.contains(&n) {
            return None;
        }
        self.e.m.env.get(&self.e.m.st, n)
    }
    fn finish_syntax(&mut self, out: &mut Out) -> R<()> {
        for (c, _) in &out.consts {
            self.made.insert(c.name, c.clone());
        }
        for (entry, _) in &out.parser {
            if let Entry::Kind(k) = entry {
                self.kinds.insert(*k);
            }
        }
        Ok(())
    }
    fn namespace(&self) -> Name {
        self.e.command.scope.ns
    }
    fn module(&self) -> Name {
        self.e.module
    }
    fn parser_scope(&self) -> &Scope {
        &self.scope
    }
    fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<String>)> {
        let r = self.e.resolve_global(id);
        r.into_iter().map(|(n, fs)| (n, fs.iter().map(|f| self.e.m.st.names.display(*f)).collect())).collect()
    }
    fn resolve_namespace(&mut self, id: Name) -> Vec<Name> {
        self.e.resolve_namespace(id).unwrap_or_default()
    }
    fn section_var_uid(&self, id: Name) -> Option<Name> {
        self.e.command.scope.vars.iter().rev().find(|v| v.name == id).map(|v| v.uid)
    }
    fn source(&self) -> &str {
        &self.src
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        self.fresh += 1;
        hygienic(&mut self.e.m.st.names, base, self.e.module, self.fresh)
    }
    fn quoted_name(&mut self, base: &str) -> Name {
        hygienic(&mut self.e.m.st.names, base, self.e.module, self.fresh)
    }
    fn take_macro_scopes(&mut self, n: usize) {
        self.fresh += n as u64;
    }
    fn take_section_variable_scopes(&mut self) {}
    type DeclContext = ();
    fn enter_decl_context(&mut self, _: Name) {}
    fn leave_decl_context(&mut self, (): ()) {}
    fn hygiene(&self) -> bool {
        self.e.m.opts.hygiene
    }
    fn quot_vars(&mut self) -> [Name; 3] {
        self.fresh += 1;
        ["info", "scp", "quotCtx"].map(|b| hygienic(&mut self.e.m.st.names, b, self.e.module, self.fresh))
    }
    fn is_node_kind(&self, n: Name) -> bool {
        self.scope.kinds.contains(&n) || self.kinds.contains(&n)
    }
    fn elab_value(&mut self, v: &crate::syntax::Syntax, ty: Name, decl: Name, attrs: &Stx) -> R<super::Definition> {
        self.e.syntax_value(v, ty, decl, attrs)
    }
    fn decl_export(&self, c: &Const, attrs: &Stx) -> crate::modules::Exported {
        self.e.syntax_export(c, attrs)
    }
    fn regular_hints(&self, value: crate::expr::Expr) -> crate::env::Hints {
        self.e.regular_hints(value)
    }
    fn expand_macro(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.e.lean_meta_expand_macro(&stx.to_syntax()).map(|r| r.map(|x| Stx::of_syntax(&x)).map_err(super::Error::from))
    }
    fn expand_macro_reporting_deprecated(&mut self, stx: &Stx) -> Option<R<Stx>> {
        self.e.expand_macro_reporting_deprecated(&stx.to_syntax()).map(|r| r.map(|x| Stx::of_syntax(&x)).map_err(super::Error::from))
    }
    fn with_macro_stack_entry<T>(&mut self, stx: &Stx, new: &Stx, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.e.term_reader.expansions.push_back((stx.to_syntax(), new.to_syntax()));
        let r = f(self);
        self.e.term_reader.expansions.pop_back();
        r
    }
    fn has_cdot(&self, stx: &Stx) -> bool {
        self.e.has_cdot(&stx.to_syntax(), None)
    }
    fn expand_cdot(&mut self, e: &Stx, info: Option<Name>) -> R<Option<Stx>> {
        Ok(self.e.expand_cdot(&e.to_syntax(), info)?.map(|s| Stx::of_syntax(&s)))
    }
    fn precheck_notation(&mut self, qrhs: &Stx, local: bool) -> R<()> {
        let decl = if local { "Leap.precheckLocalNotationCommand" } else { "Leap.precheckNotationCommand" };
        self.e.lean_builtin_command(decl, "notation", false, qrhs).map_err(|e| format!("{e:?}").into())
    }
    fn set_exporting(&mut self, exporting: bool) -> bool {
        let old = self.e.exporting();
        self.e.set_exporting(exporting);
        old
    }
    fn scope_public(&self) -> bool {
        self.e.command.scope.public
    }
    fn record_extra_mod_use_from_decl(&mut self, decl: Name, is_meta: bool) -> R<()> {
        self.e.record_extra_mod_use_from_decl(decl, is_meta).map_err(super::Error::from)
    }
    fn alias(&self, n: Name) -> Option<AliasInfo> {
        self.aliases.get(&n).copied()
    }
    fn check_deprecated_const(&mut self, stx: &Stx, c: Name) -> R<()> {
        use crate::core::Core as _;
        let e = self.e.m.st().cnst(c, &[]);
        self.e.check_term_deprecation(&stx.to_syntax(), e, None, crate::elab::lean_meta::DeprecationHint::Ident).map_err(super::Error::from)
    }
    fn with_deprecation_context<T>(&mut self, deprecated: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.e.check_deprecated;
        if deprecated {
            self.e.check_deprecated = crate::elab::DeprecationCheck::None;
        }
        let r = f(self);
        self.e.check_deprecated = prev;
        r
    }
    fn is_deprecated_syntax(&mut self, kind: Name) -> bool {
        self.e.syntax_is_deprecated(kind).unwrap_or(false)
    }
}

#[derive(Default)]
struct Stats {
    files: usize,
    commands: usize,
    commands_ok: usize,
    consts: usize,
    consts_ok: usize,
    entries: usize,
    entries_ok: usize,
    unproduced: usize,
    failures: FxHashMap<String, usize>,
    samples: Vec<String>,
}

fn kind_of(v: &Value) -> String {
    v.get("k").and_then(Value::as_array).and_then(|a| a.last()).and_then(Value::as_str).unwrap_or("").to_string()
}

/// The constants of `module` in the snapshot whose type is one of `TYPES`.
fn module_consts(e: &mut Elab<crate::meta::Meta>, lo: usize, hi: usize) -> FxHashSet<Name> {
    let types: Vec<Name> = TYPES.iter().map(|t| e.m.st.names.of(t)).collect();
    let mut out = FxHashSet::default();
    for i in 0..e.m.st.names.len() as u32 {
        let n = Name(i);
        if let Some(pos) = e.m.env.index_of(n)
            && (lo..hi).contains(&pos)
            && let E::Const(t, _) = e.m.st.get(e.m.env.at(&e.m.st, pos).ty)
            && types.contains(&t)
        {
            out.insert(n);
        }
    }
    // The auxiliary declarations of those (`d.match_1`, private or not), which their elaboration makes again.
    let user = |names: &mut crate::name::Names, n: Name| -> Name {
        if names.display(names.root(n)) != "_private" {
            return n;
        }
        let parts = names.parts(n);
        let k = parts.iter().position(|p| matches!(p, crate::name::Part::Num(0))).map_or(0, |k| k + 1);
        parts[k..].iter().fold(Name::ANON, |m, p| names.mk(m, *p))
    };
    let decls: FxHashSet<Name> = out.iter().map(|n| user(&mut e.m.st.names, *n)).collect();
    for i in 0..e.m.st.names.len() as u32 {
        let n = Name(i);
        if let Some(pos) = e.m.env.index_of(n)
            && (lo..hi).contains(&pos)
        {
            let u = user(&mut e.m.st.names, n);
            let mut p = e.m.st.names.prefix(u);
            while !p.is_anon() {
                if decls.contains(&p) {
                    out.insert(n);
                    break;
                }
                p = e.m.st.names.prefix(p);
            }
        }
    }
    out
}

/// Whether a produced constant is stock's: same type, value, hints and universe parameters.
fn same(e: &Elab<crate::meta::Meta>, ours: &Const) -> Result<(), String> {
    let Some(stock) = e.m.env.get(&e.m.st, ours.name) else { return Err("no stock constant of that name".into()) };
    if stock.ty != ours.ty {
        return Err("type".into());
    }
    if stock.lparams != ours.lparams {
        return Err("universe parameters".into());
    }
    match (&stock.kind, &ours.kind) {
        (crate::env::Kind::Def { value: a, hints: ha, .. }, crate::env::Kind::Def { value: b, hints: hb, .. }) => {
            if !alpha_eq(&e.m.st, *a, *b, &mut FxHashSet::default()) {
                let (x, y) = first_diff(&e.m.st, *a, *b);
                let show = |t| crate::pp::pp(&e.m, t, 6).chars().take(300).collect::<String>();
                // Where the two values' literals (the quoted names and strings) part, with some before.
                let (la, lb) = (lits(&e.m.st, *a), lits(&e.m.st, *b));
                let i = la.iter().zip(&lb).position(|(p, q)| p != q).unwrap_or(la.len().min(lb.len()));
                let around = |l: &[String]| l[i.saturating_sub(6)..(i + 4).min(l.len())].join(" ");
                return Err(format!("value: ours {} for stock {}; literals ours [{}] for stock [{}]", show(y), show(x), around(&lb), around(&la)).into());
            }
            if ha != hb {
                // The constant that sets our height.
                let mut stack = vec![*b];
                let mut seen = FxHashSet::default();
                let mut top = (0, Name::ANON);
                while let Some(x) = stack.pop() {
                    if !seen.insert(x.0) {
                        continue;
                    }
                    match e.m.st.get(x) {
                        E::Const(c, _) => {
                            if let Some(crate::env::Kind::Def { hints: crate::env::Hints::Regular(k), .. }) = e.m.find(c).map(|c| &c.kind)
                                && *k > top.0
                            {
                                top = (*k, c);
                            }
                        }
                        E::App(f, a) => stack.extend([f, a]),
                        E::Lam(_, _, t, y) | E::Pi(_, _, t, y) => stack.extend([t, y]),
                        E::Let(_, t, v, y, _) => stack.extend([t, v, y]),
                        E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
                        _ => {}
                    }
                }
                return Err(format!("hints {hb:?} for {ha:?} (height {} of {})", top.0, e.m.st.names.display(top.1)).into());
            }
            Ok(())
        }
        _ => Err("kind".into()),
    }
}

/// Whether two terms are equal up to their binders' names (which carry macro scopes). The let/have flag is not
/// compared: stock's environment exports have `nondep := false` on every let.
fn alpha_eq(st: &crate::env::Store, a: crate::expr::Expr, b: crate::expr::Expr, seen: &mut FxHashSet<(u32, u32)>) -> bool {
    if a == b || !seen.insert((a.0, b.0)) {
        return a == b || seen.contains(&(a.0, b.0));
    }
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => alpha_eq(st, f, g, seen) && alpha_eq(st, x, y, seen),
        (E::Lam(_, bi, t, x), E::Lam(_, bj, u, y)) | (E::Pi(_, bi, t, x), E::Pi(_, bj, u, y)) => bi == bj && alpha_eq(st, t, u, seen) && alpha_eq(st, x, y, seen),
        // Stock's export writes every `let` as dependent, so the flag is not compared.
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq(st, t, u, seen) && alpha_eq(st, v, w, seen) && alpha_eq(st, x, y, seen),
        (E::Proj(s1, i, x), E::Proj(s2, j, y)) => s1 == s2 && i == j && alpha_eq(st, x, y, seen),
        (E::MData(_, x), E::MData(_, y)) => alpha_eq(st, x, y, seen),
        (E::MData(_, x), _) => alpha_eq(st, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq(st, a, y, seen),
        (x, y) => st.same_leaf(x, y),
    }
}

/// The first subterms where two terms differ beyond binder names (stock's first).
fn first_diff(st: &crate::env::Store, a: crate::expr::Expr, b: crate::expr::Expr) -> (crate::expr::Expr, crate::expr::Expr) {
    let eq = |x, y| alpha_eq(st, x, y, &mut FxHashSet::default());
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => {
            if !eq(f, g) { first_diff(st, f, g) } else if !eq(x, y) { first_diff(st, x, y) } else { (a, b) }
        }
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => {
            if !eq(t, u) { first_diff(st, t, u) } else if !eq(x, y) { first_diff(st, x, y) } else { (a, b) }
        }
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => {
            if !eq(t, u) { first_diff(st, t, u) } else if !eq(v, w) { first_diff(st, v, w) } else if !eq(x, y) { first_diff(st, x, y) } else { (a, b) }
        }
        (E::MData(_, x), E::MData(_, y)) => first_diff(st, x, y),
        (E::MData(_, x), _) => first_diff(st, x, b),
        (_, E::MData(_, y)) => first_diff(st, a, y),
        _ => (a, b),
    }
}

/// Whether stock's parser-state change for the command has the entry.
/// Whether the `ParserDescr` definition `c` of `decl` is a node of kind `decl`.
fn kinds_include_decl(e: &Elab<crate::meta::Meta>, c: Option<&Const>, decl: Name) -> bool {
    let Some(crate::env::Kind::Def { value, .. }) = c.map(|c| &c.kind) else { return false };
    let st = &e.m.st;
    let (f, args) = st.app_args(*value);
    let kind_arg = match st.get(f) {
        E::Const(n, _) if matches!(st.names.display(n).as_str(), "Lean.ParserDescr.node" | "Lean.TrailingParserDescr.trailingNode") => args.first(),
        E::Const(n, _) if st.names.display(n) == "Lean.ParserDescr.nodeWithAntiquot" => args.get(1),
        _ => None,
    };
    kind_arg.is_some_and(|k| lits(st, *k).join(".").replace('"', "") == st.names.display(decl))
}

fn entry_in_delta(e: &Elab<crate::meta::Meta>, ps: &Parsers, scope: &Scope, made: &FxHashMap<Name, Const>, (entry, _): &(Entry, Kind), delta: Option<&Value>) -> bool {
    let names = &e.m.st.names;
    let disp = |n: Name| names.parts(n).into_iter().map(|p| match p {
        crate::name::Part::Str(s) => Value::String(names.sym_str(s).into()),
        crate::name::Part::Num(k) => Value::from(k),
    }).collect::<Vec<_>>();
    let Some(d) = delta else { return false };
    let cats = d["cats"].as_array().cloned().unwrap_or_default();
    match entry {
        Entry::Parser { cat, decl, prio } => cats.iter().any(|c| {
            // ParseDump finds a parser's priority by its declaration name among the parser's node kinds, and records 0
            // for one whose node kinds do not include it (a category's quotation parser).
            let prio_ok = |p: u64| p == *prio as u64 || p == 0 && !kinds_include_decl(e, made.get(decl), *decl);
            c["cat"].as_array() == Some(&disp(*cat))
                && c["add"].as_array().is_some_and(|a| a.iter().any(|x| x[0].as_array() == Some(&disp(*decl)) && x[2].as_u64().is_some_and(prio_ok)))
        }),
        Entry::Category { cat, decl, behavior } => cats.iter().any(|c| {
            let b = match behavior {
                crate::parse::engine::Behavior::Default => "default",
                crate::parse::engine::Behavior::Symbol => "symbol",
                crate::parse::engine::Behavior::Both => "both",
            };
            c["cat"].as_array() == Some(&disp(*cat)) && c["new"].as_bool() == Some(true) && c["decl"].as_array() == Some(&disp(*decl)) && c["behavior"].as_str() == Some(b)
        }),
        // Stock's change records no node kinds.
        Entry::Kind(_) => unreachable!(),
        Entry::Token(t) => scope.tokens.contains(t) || d["tokAdd"].as_array().is_some_and(|a| a.iter().any(|x| x.as_str() == Some(t))) || ps.builtin.tokens.contains(t),
    }
}

pub fn main(args: &[String]) {
    let stock_dir = &args[0];
    let only = std::env::var("LEAP_PARSE_DIFF_ONLY").ok();
    for a in &args[1..] {
        let mut it = a.splitn(3, '=');
        let (Some(p), Some(root), Some(snap)) = (it.next(), it.next(), it.next()) else { continue };
        let dir = format!("{stock_dir}/{p}");
        let mut m = crate::load(snap);
        m.modules = Some(crate::modules::Modules::load(std::path::Path::new(snap), &mut m.st.names, &m.env));
        let export = Export::load(&format!("{dir}/export.jsonl"), &mut m.st.names);
        let mut ps = {
            let mut tables = crate::parse::parsers::PlainStore { st: &mut m.st, env: &m.env, ns: &TopScope };
            Parsers::new(&mut Src::new(&mut tables, None), &export)
        };
        let namespaces = m.info.namespaces.clone();
        let modules = crate::env::read_modules(std::path::Path::new(snap));
        let module_names: Vec<String> = std::fs::read_to_string(format!("{snap}/modules.txt")).unwrap().lines().map(str::to_string).collect();
        let mut e = Elab::new(m);
        let mut st = Stats::default();
        let mut files = Vec::new();
        collect(std::path::Path::new(&dir), &mut files);
        files.sort();
        for f in files {
            let rel = f.strip_prefix(&dir).unwrap().trim_start_matches('/').to_string();
            if only.as_ref().is_some_and(|o| !rel.contains(o.as_str())) {
                continue;
            }
            let stock = std::fs::read_to_string(&f).unwrap();
            let lines: Vec<Value> = stock.lines().map(parse_json).collect();
            if !lines.iter().skip(1).any(|v| KINDS.contains(&kind_of(&v["stx"]).as_str())) {
                continue;
            }
            let module = rel.trim_end_matches(".jsonl").replace('/', ".");
            let Some(mi) = module_names.iter().position(|m| *m == module) else { continue };
            let lo = if mi == 0 { 0 } else { modules[mi - 1].bounds[7] as usize };
            let hi = modules[mi].bounds[7] as usize;
            let src_text = std::fs::read_to_string(format!("{root}/{}.lean", rel.trim_end_matches(".jsonl"))).unwrap();
            check_file(&mut e, &mut ps, &export, &namespaces, &module, lo, hi, &src_text, &lines, &rel, &mut st);
        }
        println!(
            "== {p}: {} files, syntax commands {}/{} identical, constants {}/{}, parser entries {}/{}, {} constants of these kinds no command produced",
            st.files, st.commands_ok, st.commands, st.consts_ok, st.consts, st.entries_ok, st.entries, st.unproduced
        );
        let mut fs: Vec<_> = st.failures.iter().collect();
        fs.sort_by(|a, b| b.1.cmp(a.1));
        for (f, n) in fs.iter().take(25) {
            println!("   {n:5} {f}");
        }
        for s in &st.samples {
            println!("   {s}");
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_file(e: &mut Elab<crate::meta::Meta>, ps: &mut Parsers, export: &Export, namespaces: &crate::name::NameSet, module: &str, lo: usize, hi: usize, text: &str, lines: &[Value], rel: &str, st: &mut Stats) {
    st.files += 1;
    e.module = crate::meta::discr::parse_name(&mut e.m.st.names, module);
    // The environment and the meta layer's entries as the module sees them.
    e.m.enter_module(e.module);
    let (view, order) = (e.m.module_view(), e.m.module_import_order());
    crate::elab::lean_meta::enter_module(e, &view, &order);
    let hidden = module_consts(e, lo, hi);
    // What the commands make is not in the environment yet as they elaborate.
    crate::core::Core::set_hidden(&mut e.m, &hidden.iter().copied().collect::<Vec<_>>());
    let mut made: FxHashMap<Name, Const> = FxHashMap::default();
    let mut kinds: FxHashSet<Name> = FxHashSet::default();
    let mut ns = NsTrack::new(namespaces);
    let aliases = ps.alias_info.clone();
    let mut fe = None;
    for (idx, v) in lines.iter().enumerate() {
        if v.get("errors").is_some() {
            continue;
        }
        let got = {
            let mut tables = crate::parse::parsers::PlainStore { st: &mut e.m.st, env: &e.m.env, ns: &ns };
            let mut src = Src::new(&mut tables, None);
            match &mut fe {
                None => {
                    let (f, h) = Frontend::new(ps, &mut src, text);
                    fe = Some(f);
                    h
                }
                Some(f) => f.next_command(ps, &mut src),
            }
        };
        let fe = fe.as_mut().unwrap();
        if idx == 0 {
            let mut tables = crate::parse::parsers::PlainStore { st: &mut e.m.st, env: &e.m.env, ns: &ns };
            fe.start(ps, &mut Src::new(&mut tables, None), export);
            let m = e.module;
            e.new_file(m, got.to_syntax().has_atom("module"));
            continue;
        }
        ns.update(&mut e.m.st.names, &got);
        // The elaborator's scope: its scope commands elaborated, `cmd` of `cmd in cmd'` until the command's end.
        let k = got.node_kind().map(|k| e.m.st.names.display(k)).unwrap_or_default();
        let saved = (k == "Lean.Parser.Command.in").then(|| e.command.scope.clone());
        let scope_cmd = if saved.is_some() { got.args()[0].clone() } else { got.clone() };
        if SCOPE_KINDS.contains(&kind_of_stx(e, &scope_cmd).as_str()) {
            e.set_parser_view(ParserView { scope: fe.scope().clone(), aliases: aliases.clone(), src: fe.file.src.clone() });
            if let Err(x) = e.elab_command(&scope_cmd) {
                let what = match x.report_message() {
                    Ok(m) => format!("scope command: {}", e.error_text(&m)),
                    Err(_) => "scope command: postponed or out of fuel".into(),
                };
                *st.failures.entry(what).or_default() += 1;
            }
            e.take_effects();
        }
        let want = &v["stx"];
        if stx_json(&e.m.st.names, &got) != *want {
            if let Some(end) = crate::parse::diff::stock_end(want) {
                fe.file.pos = end as u32;
            }
        }
        // `cmd in cmd'` is the elaborator's: the syntax command is the inner one.
        let (got, want) = unwrap_in(e, &got, want);
        if KINDS.contains(&kind_of(&want).as_str()) {
            st.commands += 1;
            let mut ck = Checker { e: &mut *e, scope: fe.scope().clone(), aliases: &ps.alias_info, hidden: hidden.clone(), made: std::mem::take(&mut made), src: fe.file.src.clone(), fresh: 0, kinds: std::mem::take(&mut kinds) };
            for n in ck.made.keys().copied().collect::<Vec<_>>() {
                ck.hidden.remove(&n);
            }
            let r: Option<R<Out>> = super::command(&mut ck, &got);
            made = std::mem::take(&mut ck.made);
            kinds = std::mem::take(&mut ck.kinds);
            if let Some(Ok(out)) = &r {
                for (en, _) in &out.parser {
                    if let Entry::Kind(k) = en {
                        kinds.insert(*k);
                    }
                }
            }
            let mut ok = true;
            let mut fail = |st: &mut Stats, what: String| {
                ok = false;
                *st.failures.entry(what.clone()).or_default() += 1;
                if st.samples.len() < 60 {
                    let line = text[..stock_start(&want).unwrap_or(0)].matches('\n').count() + 1;
                    st.samples.push(format!("{rel}:{line}: {what}"));
                }
            };
            match r {
                None => fail(st, format!("{}: not ported", kind_of(&want))),
                Some(Err(err)) => fail(st, format!("{}: {}", kind_of(&want), e.error_text(&err.message))),
                Some(Ok(out)) => {
                    for m in &out.errors {
                        fail(st, format!("{}: {}", kind_of(&want), e.error_text(&m.message)));
                    }
                    for (c, _) in &out.consts {
                        st.consts += 1;
                        match same(e, c) {
                            Ok(()) => st.consts_ok += 1,
                            Err(w) => fail(st, format!("constant {}: {w}", e.m.st.names.display(c.name))),
                        }
                        made.insert(c.name, c.clone());
                    }
                    for x in out.parser.iter().filter(|x| !matches!(x.0, Entry::Kind(_))) {
                        st.entries += 1;
                        if entry_in_delta(e, ps, fe.scope(), &made, x, v.get("state")) {
                            st.entries_ok += 1;
                        } else {
                            fail(st, format!("parser entry {:?}", x.0));
                        }
                    }
                }
            }
            if ok {
                st.commands_ok += 1;
            }
        }
        if let Some(sc) = saved {
            e.command.scope = sc;
        }
        // What the commands so far made is in the environment for the later ones.
        let still: Vec<Name> = hidden.iter().copied().filter(|n| !made.contains_key(n)).collect();
        crate::core::Core::set_hidden(&mut e.m, &still);
        if let Some(s) = v.get("state") {
            let mut tables = crate::parse::parsers::PlainStore { st: &mut e.m.st, env: &e.m.env, ns: &ns };
            apply_stock_state(ps, &mut Src::new(&mut tables, None), Arc::make_mut(fe.scopes.last_mut().unwrap()), s);
        }
    }
    for n in &hidden {
        if !made.contains_key(n) {
            st.unproduced += 1;
            if st.samples.len() < 60 {
                st.samples.push(format!("{rel}: {} not produced", e.m.st.names.display(*n)));
            }
        }
    }
}

/// A term's string and number literals, functions before arguments.
fn lits(st: &crate::env::Store, e: crate::expr::Expr) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        match st.get(x) {
            E::App(f, a) => stack.extend([a, f]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([b, t]),
            E::Let(_, t, v, b, _) => stack.extend([b, v, t]),
            E::Proj(_, _, y) | E::MData(_, y) => stack.push(y),
            E::Str(i) => out.push(format!("{:?}", &*st.ex.strs[i as usize])),
            E::Nat(k) => out.push(format!("#{k}")),
            _ => {}
        }
    }
    out
}

/// The commands that change the elaborator's scope.
const SCOPE_KINDS: &[&str] = &[
    "Lean.Parser.Command.namespace",
    "Lean.Parser.Command.section",
    "Lean.Parser.Command.noncomputableSection",
    "Lean.Parser.Command.end",
    "Lean.Parser.Command.open",
    "Lean.Parser.Command.variable",
    "Lean.Parser.Command.universe",
    "Lean.Parser.Command.include",
    "Lean.Parser.Command.omit",
    "Lean.Parser.Command.set_option",
];

fn kind_of_stx(e: &Elab<crate::meta::Meta>, stx: &Stx) -> String {
    stx.node_kind().map(|k| e.m.st.names.display(k)).unwrap_or_default()
}

/// The command inside `cmd in cmd'`, with stock's tree of it.
fn unwrap_in(e: &mut Elab<crate::meta::Meta>, got: &Stx, want: &Value) -> (Stx, Value) {
    let k = e.m.st.names.of("Lean.Parser.Command.in");
    if got.node_kind() == Some(k) {
        return unwrap_in(e, &got.args()[2], &want["c"][2]);
    }
    (got.clone(), want.clone())
}

fn stock_start(v: &Value) -> Option<usize> {
    if let Some(s) = v.get("s").and_then(Value::as_array)
        && s.first().and_then(Value::as_str) == Some("o")
    {
        return s[2].as_u64().map(|x| x as usize);
    }
    v.get("c")?.as_array()?.iter().find_map(stock_start)
}
