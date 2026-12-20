//! The parse diff against stock Lean's syntax trees (`bench/file-build/parse.sh`): each file parsed by leap's
//! parser, header and commands, against stock's trees with their source information, and the builtin parsing
//! tables leap rebuilds against stock's.
use super::engine::Behavior;
use super::eval::NsScope;
use super::module::Frontend;
use super::parsers::{Parsers, Plain, Src, TopScope, add_parser, remove_parser};
use super::state::{Entry, Export, behavior_of, name_in};
use super::stx::{Info, Stx};
use crate::env::Env;
use crate::expr::Exprs;
use crate::name::{Name, Names, Part};
use rustc_hash::FxHashMap;
use serde_json::{Value, json};
use std::sync::Arc;

/// One JSON line: syntax trees nest deeper than serde_json's default limit.
pub(crate) fn parse_json(line: &str) -> Value {
    crate::json::from_str_deep(line).expect("stock line")
}

fn name_json(names: &Names, n: Name) -> Value {
    Value::Array(names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => json!(names.sym_str(s)),
        Part::Num(k) => json!(k),
    }).collect())
}

fn info_json(i: Info) -> Value {
    match i {
        Info::None => Value::Null,
        Info::Orig { lead, pos, trail, end } => json!(["o", lead, pos, trail, end]),
        Info::Synth { pos, end, canonical } => json!(["s", pos, end, canonical]),
    }
}

/// A tree as `ParseDump.lean` writes it.
pub fn stx_json(names: &Names, s: &Stx) -> Value {
    match s {
        Stx::Missing => Value::Null,
        Stx::Atom(i, v) => json!({"a": &**v, "s": info_json(*i)}),
        Stx::Ident(i, _, v, pre) => {
            let pre: Vec<Value> = pre
                .iter()
                .map(|p| match p {
                    crate::syntax::Pre::Namespace(ns) => json!({"ns": name_json(names, *ns)}),
                    crate::syntax::Pre::Decl(n, fs) => json!({"decl": name_json(names, *n), "fields": fs.iter().map(|f| &**f).collect::<Vec<_>>()}),
                })
                .collect();
            json!({"i": name_json(names, *v), "s": info_json(*i), "p": pre})
        }
        Stx::Node(i, k, a) => {
            let mut m = serde_json::Map::new();
            m.insert("k".into(), name_json(names, *k));
            m.insert("c".into(), Value::Array(a.iter().map(|x| stx_json(names, x)).collect()));
            if *i != Info::None {
                m.insert("s".into(), info_json(*i));
            }
            Value::Object(m)
        }
    }
}

fn kind_str(v: &Value) -> String {
    if v.is_null() {
        return "missing".into();
    }
    if let Some(a) = v.get("a") {
        return format!("atom {a}");
    }
    if v.get("i").is_some() {
        return "ident".into();
    }
    v["k"].as_array().map_or("?".into(), |a| a.iter().map(|p| p.as_str().map_or_else(|| p.to_string(), str::to_string)).collect::<Vec<_>>().join("."))
}

/// Where two trees first differ: the path of kinds to it, and what differs.
pub(crate) fn first_diff(ours: &Value, stock: &Value, path: &mut Vec<String>) -> String {
    let (ko, ks) = (kind_str(ours), kind_str(stock));
    if std::env::var("LEAP_PARSE_DIFF_SHOW").is_ok() && (ko != ks || ours.get("s") != stock.get("s")) {
        let cut = |v: &Value| v.to_string().chars().take(700).collect::<String>();
        eprintln!("ours:  {}\nstock: {}", cut(ours), cut(stock));
    }
    if ko != ks {
        return format!("{ko} for {ks}");
    }
    if ours.get("s") != stock.get("s") {
        return format!("info of {ko}");
    }
    if ours.get("i").is_some() {
        return "identifier value".into();
    }
    let (co, cs) = (ours["c"].as_array(), stock["c"].as_array());
    if let (Some(co), Some(cs)) = (co, cs) {
        path.push(ko.clone());
        for (a, b) in co.iter().zip(cs) {
            if a != b {
                return first_diff(a, b, path);
            }
        }
        return format!("{} children for {} in {ko}", co.len(), cs.len());
    }
    "?".into()
}

/// The end of stock's command: the trailing whitespace end of its last token.
pub(crate) fn stock_end(v: &Value) -> Option<u64> {
    if let Some(s) = v.get("s").and_then(Value::as_array)
        && s.first().and_then(Value::as_str) == Some("o")
        && (v.get("a").is_some() || v.get("i").is_some())
    {
        return s[3].as_u64();
    }
    v.get("c")?.as_array()?.iter().rev().find_map(stock_end)
}

/// The namespace scope as the file's own `namespace`, `section`, `end` and `open` commands make it (what the
/// elaborator's scope tracks).
pub(crate) struct NsTrack<'a> {
    pub(crate) cur: Name,
    opened: Vec<Name>,
    stack: Vec<(Name, Vec<Name>)>,
    namespaces: &'a crate::name::NameSet,
}

impl NsScope for NsTrack<'_> {
    fn current(&self) -> Name {
        self.cur
    }
    fn opened(&self) -> Vec<Name> {
        self.opened.clone()
    }
    fn is_namespace(&self, n: Name) -> bool {
        self.namespaces.contains(&n)
    }
}

impl<'a> NsTrack<'a> {
    pub(crate) fn new(namespaces: &'a crate::name::NameSet) -> NsTrack<'a> {
        NsTrack { cur: Name::ANON, opened: Vec::new(), stack: Vec::new(), namespaces }
    }
    pub(crate) fn opened_names(&self) -> Vec<Name> {
        self.opened.clone()
    }
    pub(crate) fn update(&mut self, names: &mut Names, stx: &Stx) {
        let Some(k) = stx.node_kind() else { return };
        let ident = |s: &Stx| if let Stx::Ident(_, _, n, _) = s { Some(*n) } else { None };
        match names.display(k).as_str() {
            "Lean.Parser.Command.namespace" => {
                self.stack.push((self.cur, self.opened.clone()));
                if let Some(n) = stx.args().get(1).and_then(ident) {
                    self.cur = names.append(self.cur, n);
                }
            }
            "Lean.Parser.Command.section" | "Lean.Parser.Command.noncomputableSection" => self.stack.push((self.cur, self.opened.clone())),
            "Lean.Parser.Command.end" => {
                if let Some((c, o)) = self.stack.pop() {
                    self.cur = c;
                    self.opened = o;
                }
            }
            "Lean.Parser.Command.open" => {
                let decl = stx.args().get(1).cloned().unwrap_or(Stx::Missing);
                if decl.node_kind().map(|k| names.display(k)).as_deref() == Some("Lean.Parser.Command.openSimple") {
                    for id in decl.args().first().map(|a| a.args().to_vec()).unwrap_or_default() {
                        let Some(id) = ident(&id) else { continue };
                        let mut found = Vec::new();
                        let mut cur = self.cur;
                        loop {
                            let n = names.append(cur, id);
                            if self.namespaces.contains(&n) {
                                found.push(n);
                                break;
                            }
                            if cur.is_anon() {
                                break;
                            }
                            cur = names.prefix(cur);
                        }
                        for o in self.opened.clone() {
                            let n = names.append(o, id);
                            if self.namespaces.contains(&n) {
                                found.push(n);
                            }
                        }
                        for n in found {
                            self.opened.insert(0, n);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

#[derive(Default)]
pub struct Stats {
    pub files: usize,
    pub files_ok: usize,
    pub commands: usize,
    pub commands_ok: usize,
    pub stock_instr: u64,
    pub ours_instr: u64,
    pub scope_instr: u64,
    pub bytes: u64,
    /// Errors stock's elaboration of the files reported (none expected).
    pub stock_errors: usize,
    /// Files whose source changed since stock's parse, left out.
    pub changed: usize,
    pub samples: Vec<String>,
    pub reasons: FxHashMap<String, usize>,
    pub unsupported: FxHashMap<String, u32>,
}

/// Apply the change stock's command made to the parser state (measurement scaffolding only).
pub(crate) fn apply_stock_state(ps: &mut Parsers, src: &mut Src, scope: &mut super::engine::Scope, s: &Value) {
    for t in s["tokAdd"].as_array().into_iter().flatten() {
        scope.tokens.insert(t.as_str().unwrap());
    }
    for t in s["tokDel"].as_array().into_iter().flatten() {
        scope.tokens.remove(t.as_str().unwrap());
    }
    for c in s["cats"].as_array().into_iter().flatten() {
        let cat = name_in(src.names_mut(), &c["cat"]);
        if c.get("gone").is_some() {
            scope.cats.remove(&cat);
            continue;
        }
        if !scope.cats.contains_key(&cat) {
            let entry = Entry::Category { cat, decl: name_in(src.names_mut(), &c["decl"]), behavior: behavior_of(&c["behavior"]) };
            let cats = scope.cats.keys().copied().collect();
            match ps.read(src, &cats, &entry) {
                Ok(x) => scope.apply(&x),
                Err(e) => ps.failures.push((cat, e)),
            }
        }
        for d in c["del"].as_array().into_iter().flatten() {
            let decl = name_in(src.names_mut(), d);
            remove_parser(scope, cat, decl);
        }
        for a in c["add"].as_array().into_iter().flatten() {
            let decl = name_in(src.names_mut(), &a[0]);
            // A syntax command's parser declaration is its node kind.
            if !scope.kinds.contains(&decl) {
                scope.kinds.insert(decl);
            }
            let prio = a[2].as_u64().unwrap() as u32;
            let cats = scope.cats.keys().copied().collect();
            match ps.parser_of_decl(src, &cats, decl) {
                Ok((leading, p)) => {
                    if let Err(e) = add_parser(&mut ps.g, scope, cat, decl, leading, p, prio) {
                        ps.failures.push((decl, e));
                    }
                }
                Err(e) => ps.failures.push((decl, e)),
            }
        }
    }
}

/// Diff one file: `stock` is its `ParseDump.lean` output, `src` its source. With `scaffold`, the parser state
/// changes stock's commands make are applied after each command (measurement scaffolding only).
#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
pub fn diff_file(ps: &mut Parsers, names: &mut Names, ex: &Exprs, env: &Env, namespaces: &crate::name::NameSet, export: &Export, src: &str, stock: &str, scaffold: bool, name: &str, st: &mut Stats, mut fmt: Option<&mut crate::pretty::check::FormatCheck>) {
    let mut ns = NsTrack::new(namespaces);
    let mut fe = None;
    let mut ok = true;
    for (idx, line) in stock.lines().enumerate() {
        let v = parse_json(line);
        if let Some(n) = v.get("errors").and_then(Value::as_u64) {
            st.stock_errors += n as usize;
            continue;
        }
        st.stock_instr += v["instr"].as_u64().unwrap_or(0);
        let want = if idx == 0 {
            st.bytes += v["bytes"].as_u64().unwrap_or(0);
            &v["header"]
        } else {
            &v["stx"]
        };
        let i0 = crate::instr::count();
        let got = {
            let mut tables = Plain { names: &mut *names, ex, env, ns: &ns };
            let mut srcenv = Src::new(&mut tables, None);
            match &mut fe {
                None => {
                    let (f, h) = Frontend::new(ps, &mut srcenv, src);
                    fe = Some(f);
                    h
                }
                Some(f) => f.next_command(ps, &mut srcenv),
            }
        };
        st.ours_instr += crate::instr::count() - i0;
        let fe = fe.as_mut().unwrap();
        if idx == 0 {
            let i0 = crate::instr::count();
            fe.start(ps, &mut Src::new(&mut Plain { names: &mut *names, ex, env, ns: &ns }, None), export);
            st.scope_instr += crate::instr::count() - i0;
        }
        ns.update(names, &got);
        if let Some(fc) = fmt.as_deref_mut() {
            let tokens = fe.scope().tokens.clone();
            fc.at_command(idx as u64, ps, &mut Src::new(&mut Plain { names: &mut *names, ex, env, ns: &ns }, None), &tokens, name);
        }
        let got = stx_json(names, &got);
        st.commands += 1;
        if got == *want {
            st.commands_ok += 1;
        } else {
            ok = false;
            let mut path = Vec::new();
            let reason = first_diff(&got, want, &mut path);
            let wanted = std::env::var("LEAP_PARSE_DIFF_REASON").map_or(true, |r| reason.contains(r.as_str()));
            if wanted && st.samples.len() < 40 {
                let at = stock_start(want).unwrap_or(0) as usize;
                let excerpt: String = src.get(at..).unwrap_or("").chars().take(60).collect::<String>().replace('\n', "⏎");
                st.samples.push(format!("{name} command {idx}: {reason} (in {}) at «{excerpt}»", path.join(" > ")));
            }
            *st.reasons.entry(reason).or_default() += 1;
            // Go on from where stock's command ends.
            if let Some(e) = stock_end(want) {
                fe.file.pos = e as u32;
            }
        }
        if scaffold && let Some(s) = v.get("state") {
            apply_stock_state(ps, &mut Src::new(&mut Plain { names: &mut *names, ex, env, ns: &ns }, None), Arc::make_mut(fe.scopes.last_mut().unwrap()), s);
        }
    }
    if let Some(fe) = &mut fe {
        for (n, k) in std::mem::take(&mut fe.file.unsupported) {
            *st.unsupported.entry(names.display(n)).or_default() += k;
        }
    }
    st.files += 1;
    st.files_ok += ok as usize;
}

fn stock_start(v: &Value) -> Option<u64> {
    if let Some(s) = v.get("s").and_then(Value::as_array)
        && s.first().and_then(Value::as_str) == Some("o")
    {
        return s[2].as_u64();
    }
    v.get("c")?.as_array()?.iter().find_map(stock_start)
}

/// Compare the rebuilt builtin tables with stock's: the mismatching entries.
fn check_builtin(ps: &Parsers, names: &mut Names, export: &Export) -> Vec<String> {
    let mut out = Vec::new();
    let b = export.builtin();
    for c in b["categories"].as_array().unwrap() {
        let cat = name_in(names, &c["cat"]);
        let Some(ours) = ps.builtin.cats.get(&cat) else {
            out.push(format!("category {} missing", names.display(cat)));
            continue;
        };
        let behavior = match c["behavior"].as_str() {
            Some("default") => Behavior::Default,
            Some("symbol") => Behavior::Symbol,
            _ => Behavior::Both,
        };
        if behavior != ours.behavior {
            out.push(format!("category {} behavior", names.display(cat)));
        }
        let decl_of: FxHashMap<u32, Name> = ours.decls.iter().map(|(d, p)| (*p, *d)).collect();
        let t = &c["tables"];
        let check = |names: &mut Names, out: &mut Vec<String>, what: String, stock: &Value, ours: &[(u32, u32)]| {
            let stock = stock.as_array().unwrap();
            if stock.len() != ours.len() {
                out.push(format!("{what}: {} entries for {}", ours.len(), stock.len()));
                return;
            }
            for (i, (s, o)) in stock.iter().zip(ours).enumerate() {
                let kinds: Vec<Name> = s[0].as_array().unwrap().iter().map(|k| name_in(names, k)).collect();
                let d = decl_of.get(&o.0).copied().unwrap_or(Name::ANON);
                if !kinds.contains(&d) || s[1].as_u64() != Some(o.1 as u64) {
                    out.push(format!("{what} #{i}: {} prio {} for {:?} prio {}", names.display(d), o.1, kinds.iter().map(|k| names.display(*k)).collect::<Vec<_>>(), s[1]));
                }
            }
        };
        let cname = names.display(cat);
        for (key, table) in [("leadingTable", &ours.tables.leading_table), ("trailingTable", &ours.tables.trailing_table)] {
            let stock = t[key].as_array().unwrap();
            if stock.len() != table.len() {
                out.push(format!("{cname} {key}: {} tokens for {}", table.len(), stock.len()));
            }
            for e in stock {
                let tk = e[0].as_array().unwrap().iter().map(|p| p.as_str().unwrap()).collect::<Vec<_>>().join(".");
                let candidates = table.get(tk.as_str()).map_or(&[][..], |row| row.as_ref());
                check(names, &mut out, format!("{cname} {key}[{tk}]"), &e[1], candidates);
            }
        }
        check(names, &mut out, format!("{cname} leadingParsers"), &t["leadingParsers"], &ours.tables.leading_parsers);
        check(names, &mut out, format!("{cname} trailingParsers"), &t["trailingParsers"], &ours.tables.trailing_parsers);
    }
    for tk in b["tokens"].as_array().unwrap().iter().filter_map(Value::as_str) {
        if !ps.builtin.tokens.contains(tk) {
            out.push(format!("builtin token {tk:?} missing"));
        }
    }
    out
}

/// `parse-diff STOCK P=ROOT=ENV... [--stock-state-scaffold]`: the diff over every file of the projects, STOCK
/// being `parse.sh`'s output directory, ROOT each project's source directory and ENV its environment snapshot.
pub fn main(args: &[String]) {
    let stock_dir = &args[0];
    let scaffold = args.iter().any(|a| a == "--stock-state-scaffold");
    let only = std::env::var("LEAP_PARSE_DIFF_ONLY").ok();
    for a in &args[1..] {
        let mut it = a.splitn(3, '=');
        let (Some(p), Some(root), Some(snap)) = (it.next(), it.next(), it.next()) else { continue };
        let dir = format!("{stock_dir}/{p}");
        let export_path = format!("{dir}/export.jsonl");
        let (mut store, env, stamp) = crate::env::load(std::path::Path::new(snap));
        let namespaces = crate::info::Info::read(std::path::Path::new(snap), stamp).namespaces;
        let export = Export::load(&export_path, &mut store.names);
        let i0 = crate::instr::count();
        let mut ps = Parsers::new(&mut Src::new(&mut crate::parse::parsers::PlainStore { st: &mut store, env: &env, ns: &TopScope }, None), &export);
        let build = crate::instr::count() - i0;
        let mism = check_builtin(&ps, &mut store.names, &export);
        println!("== {p}: builtin state rebuilt in {:.1} M instructions, {} table mismatches", build as f64 / 1e6, mism.len());
        for m in mism.iter().take(20) {
            println!("   {m}");
        }
        let mut st = Stats::default();
        // With `LEAP_PP_DUMPS` (`PPDump.lean`'s output directory), only the files it has, and the formatter on their
        // printed expressions.
        let pp_dumps = std::env::var("LEAP_PP_DUMPS").ok();
        let mut fmt_total = crate::pretty::check::FormatCheck::default();
        let mut files = Vec::new();
        collect(std::path::Path::new(&dir), &mut files);
        files.sort();
        for f in files {
            let rel = f.strip_prefix(&dir).unwrap().trim_start_matches('/');
            if only.as_ref().is_some_and(|o| !rel.contains(o.as_str())) {
                continue;
            }
            let src_path = format!("{root}/{}.lean", rel.trim_end_matches(".jsonl"));
            let (Ok(src), Ok(stock)) = (std::fs::read_to_string(&src_path), std::fs::read_to_string(&f)) else { continue };
            // A source that changed since stock's parse cannot be compared.
            let bytes = stock.lines().next().map(parse_json).and_then(|v| v["bytes"].as_u64());
            if bytes != Some(src.len() as u64) {
                st.changed += 1;
                continue;
            }
            let module = rel.trim_end_matches(".jsonl").replace('/', ".");
            let mut fmt = pp_dumps.as_ref().and_then(|d| crate::pretty::check::FormatCheck::load(&std::path::Path::new(d).join(format!("{module}.jsonl"))));
            if pp_dumps.is_some() && fmt.is_none() {
                continue;
            }
            diff_file(&mut ps, &mut store.names, &store.ex, &env, &namespaces, &export, &src, &stock, scaffold, rel, &mut st, fmt.as_mut());
            if let Some(f) = fmt {
                fmt_total.add(f);
            }
        }
        if pp_dumps.is_some() {
            fmt_total.report();
        }
        println!("   files {}/{}, commands {}/{} ({:.2}%); parsing {:.1} M instructions, stock parse {:.1} M, scopes {:.1} M, {:.1} MB; stock elaboration errors {}; {} files changed since, left out",
            st.files_ok, st.files, st.commands_ok, st.commands, 100.0 * st.commands_ok as f64 / st.commands.max(1) as f64,
            st.ours_instr as f64 / 1e6, st.stock_instr as f64 / 1e6, st.scope_instr as f64 / 1e6, st.bytes as f64 / 1e6, st.stock_errors, st.changed);
        let mut fs: FxHashMap<String, usize> = FxHashMap::default();
        for (n, e) in &ps.failures {
            if std::env::var("LEAP_PARSE_DIFF_FAILURES").is_ok() {
                println!("   failure {}: {e}", store.names.display(*n));
            }
            let e = e.split(": ").last().unwrap_or(e);
            *fs.entry(e.to_string()).or_default() += 1;
        }
        println!("   {} parser declarations not read:", ps.failures.len());
        let mut fs: Vec<_> = fs.into_iter().collect();
        fs.sort_by(|a, b| b.1.cmp(&a.1));
        for (f, n) in fs.iter().take(25) {
            println!("   {n:6} {f}");
        }
        let mut us: Vec<_> = st.unsupported.iter().collect();
        us.sort_by(|a, b| b.1.cmp(a.1));
        for (u, n) in us.iter().take(10) {
            println!("   ran unsupported {u}: {n}");
        }
        let mut rs: Vec<_> = st.reasons.iter().collect();
        rs.sort_by(|a, b| b.1.cmp(a.1));
        for (r, n) in rs.iter().take(20) {
            println!("   {n:6} {r}");
        }
        for s in st.samples.iter().take(20) {
            println!("   {s}");
        }
    }
}

pub(crate) fn collect(dir: &std::path::Path, out: &mut Vec<String>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            collect(&p, out);
        } else if p.extension().is_some_and(|x| x == "jsonl") && p.file_name().is_some_and(|n| n != "export.jsonl") {
            out.push(p.to_string_lossy().into_owned());
        }
    }
}
