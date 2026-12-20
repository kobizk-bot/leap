//! `leap-elab parse-stage PROJECT EXPORT META STOCK OUT` (bench/file-build.md): the parse stage of a file build of
//! the project checked out at PROJECT, as the driver runs it, against stock's parse (STOCK: `parse.sh`'s output for
//! the project, its `export.jsonl` and a tree file per module). The environment and the parser state start from the
//! dependencies alone (EXPORT, META, and STOCK's parser entries without the project's modules); each project module,
//! in build order, is parsed command by command with the parser state its imports and its commands so far leave,
//! each command elaborated and its parser effects applied, and its parser entries passed to its importers. Parsers
//! written in Lean run on the meta layer. A command the elaborator fails on is passed over; one whose stock
//! elaboration changed the parser state leaves the module's parser state, and its importers', incomplete.
//!
//! `OUT/parse-stage.jsonl` has a line per project module: `identical` (every command's tree is stock's),
//! `different` (the first command whose tree is not stock's, with the parser state complete up to it), or `blocked`
//! (the first difference comes after the parser state became incomplete: by which command of which module).
use super::diff::{first_diff, parse_json, stx_json};
use super::module::Frontend;
use super::parsers::{Parsers, Plain, Src, TopScope};
use super::state::{Export, Module};
use crate::build::layout::{Layout, source};
use crate::elab::Elab;
use crate::elab::command::ParserEffect;
use crate::elab::syntax_cmds::elab_host::ParserView;
use crate::meta::Meta;
use crate::parse::module::Kind;
use serde_json::json;
use std::io::Write;
use std::path::Path;
use std::sync::Arc;

pub fn main(args: &[String]) {
    let p = |i: usize| Path::new(&args[i]);
    let (project, set, export, stock, out) = (p(0), p(1), p(2), p(3), p(4));
    std::fs::create_dir_all(out).expect("create OUT");
    let set = crate::build::deps::DependencySet::load(set).within(export);
    let layout = Layout::new(&set, export, project);
    let deps = out.join("deps");
    std::fs::create_dir_all(&deps).expect("create OUT/deps");
    let snap = deps.join("snap");
    let _cache_lease = crate::build::driver::deps_snapshot(&set, &snap, export)
        .unwrap_or_else(|e| crate::cli::fail(&format!("prepare dependency snapshot: {e}")));
    let mut m = crate::load(snap.to_str().expect("a path in UTF-8"));
    let mut modules = crate::modules::Modules::load(&snap, &mut m.st.names, &m.env);
    for k in layout.deps..layout.names.len() {
        let name = crate::meta::discr::parse_name(&mut m.st.names, &layout.names[k]);
        let imports: Vec<(u32, bool, bool, bool)> =
            layout.imports[k].iter().map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m'))).collect();
        modules.add_module(name, &imports, true);
    }
    m.modules = Some(modules);
    let mut pexport = Export::load(stock.join("export.jsonl").to_str().expect("a path in UTF-8"), &mut m.st.names);
    let builtin = pexport.take_builtin();
    pexport.set_builtin(set.renaming(&mut m.st.names).apply(builtin));
    for k in layout.deps..layout.names.len() {
        pexport.remove(&layout.names[k]);
    }
    let mut ps = {
        let mut tables = crate::parse::parsers::PlainStore { st: &mut m.st, env: &m.env, ns: &TopScope };
        Parsers::new(&mut Src::new(&mut tables, None), &pexport)
    };
    let mut e = Elab::new(m);
    let mut lines = std::io::BufWriter::new(std::fs::File::create(out.join("parse-stage.jsonl")).expect("parse-stage.jsonl"));
    // The modules whose parser state became incomplete, with why.
    let mut incomplete: Vec<Option<String>> = vec![None; layout.names.len()];
    let mut counts = [0usize; 4];
    // With `LEAP_PP_DUMPS` (`PPDump.lean`'s output directory), the formatter on each module's printed expressions.
    let pp_dumps = std::env::var("LEAP_PP_DUMPS").ok();
    let mut fmt_total = crate::pretty::check::FormatCheck::default();
    for k in layout.deps..layout.names.len() {
        let name = &layout.names[k];
        // The first import, transitively, whose parser state is incomplete.
        let mut seen = vec![false; k];
        let mut todo: Vec<usize> = layout.imports[k].iter().map(|&(j, _)| j).collect();
        let mut upstream = None;
        while let Some(j) = todo.pop() {
            if j < layout.deps || std::mem::replace(&mut seen[j], true) {
                continue;
            }
            if let Some(why) = &incomplete[j] {
                upstream = Some(why.clone());
                break;
            }
            todo.extend(layout.imports[j].iter().map(|&(i, _)| i));
        }
        let rel = name.replace('.', "/");
        let mut fmt = pp_dumps.as_ref().and_then(|d| crate::pretty::check::FormatCheck::load(&Path::new(d).join(format!("{name}.jsonl"))));
        let r = module(&mut e, &mut ps, &mut pexport, project, &stock.join(format!("{rel}.jsonl")), name, fmt.as_mut());
        if let Some(f) = fmt {
            fmt_total.add(f);
        }
        // An import's incomplete parser state reaches the importers through this module too, as the cause.
        incomplete[k] = upstream.clone().or_else(|| r.incomplete.clone());
        let line = match (&r.first_difference, r.incomplete_at, &upstream) {
            (None, _, _) if r.error.is_none() => {
                counts[0] += 1;
                json!({"module": name, "status": "identical", "commands": r.commands})
            }
            (_, _, Some(by)) => {
                counts[2] += 1;
                json!({"module": name, "status": "blocked", "by": by, "difference": r.first_difference.map(|d| d.1), "error": r.error})
            }
            (_, Some(at), _) if r.incomplete_blocks && r.first_difference.as_ref().is_none_or(|d| d.0 > at) => {
                counts[2] += 1;
                json!({"module": name, "status": "blocked", "by": r.incomplete, "difference": r.first_difference.map(|d| d.1), "error": r.error})
            }
            _ => {
                counts[1] += 1;
                json!({"module": name, "status": "different", "difference": r.first_difference.map(|d| d.1), "error": r.error})
            }
        };
        writeln!(lines, "{line}").expect("write parse-stage.jsonl");
        lines.flush().expect("write parse-stage.jsonl");
        counts[3] += 1;
    }
    println!("{} modules: {} identical, {} different, {} blocked", counts[3], counts[0], counts[1], counts[2]);
    if pp_dumps.is_some() {
        fmt_total.report();
    }
    for (d, why) in &ps.failures {
        println!("   parser declaration {} not read: {why}", e.m.st.names.display(*d));
    }
}

/// What the parse of a module found.
struct ModuleParse {
    commands: usize,
    /// The first command whose tree is not stock's, with what differs.
    first_difference: Option<(usize, String)>,
    /// The first command after which the module's parser state is not stock's, why, and whether because the
    /// elaborator does not do the command yet (rather than doing it differently).
    incomplete_at: Option<usize>,
    incomplete: Option<String>,
    incomplete_blocks: bool,
    /// Why the module could not be read or parsed to its end.
    error: Option<String>,
}

#[allow(clippy::too_many_arguments)]
fn module(e: &mut Elab<Meta>, ps: &mut Parsers, export: &mut Export, project: &Path, stock: &Path, m: &str, mut fmt: Option<&mut crate::pretty::check::FormatCheck>) -> ModuleParse {
    let mut r = ModuleParse { commands: 0, first_difference: None, incomplete_at: None, incomplete: None, incomplete_blocks: false, error: None };
    let (text, stock_text) = match (std::fs::read_to_string(source(project, m)), std::fs::read_to_string(stock)) {
        (Ok(t), Ok(s)) => (t, s),
        (t, s) => {
            r.error = Some(format!("unreadable: {:?} {:?}", t.err(), s.err()));
            r.incomplete = Some(format!("{m}: not read"));
            r.incomplete_at = Some(0);
            return r;
        }
    };
    let name = crate::meta::discr::parse_name(&mut e.m.st.names, m);
    e.m.enter_module(name);
    let mut fe: Option<Frontend> = None;
    let mut parser_entries = Vec::new();
    let mut idx = 0usize;
    for line in stock_text.lines() {
        let v = parse_json(line);
        if v.get("errors").is_some() {
            continue;
        }
        let header = fe.is_none();
        let want = if header { &v["header"] } else { &v["stx"] };
        let got = {
            let mut src = Src::new(&mut *e, None);
            match &mut fe {
                None => {
                    let (mut f, h) = Frontend::new(ps, &mut src, &text);
                    f.start(ps, &mut src, export);
                    fe = Some(f);
                    h
                }
                Some(f) => f.next_command(ps, &mut src),
            }
        };
        let f = fe.as_mut().unwrap();
        if let Some((d, _)) = f.file.unsupported.iter().next() {
            r.error = Some(format!("command {idx}: parser {} is not supported", e.m.st.names.display(*d)));
            r.first_difference.get_or_insert((idx, "unsupported parser".into()));
            break;
        }
        if stx_json(&e.m.st.names, &got) != *want {
            let mut path = Vec::new();
            let reason = first_diff(&stx_json(&e.m.st.names, &got), want, &mut path);
            r.first_difference = Some((idx, format!("command {idx}: {reason} (in {})", path.join(" > "))));
            break;
        }
        r.commands += 1;
        if header {
            e.new_file(name, got.to_syntax().has_atom("module"));
            idx += 1;
            continue;
        }
        if Frontend::is_eoi(ps, &got) {
            break;
        }
        let before = f.scope().clone();
        if let Some(fc) = fmt.as_deref_mut() {
            let mut src = Src::new(&mut *e, None);
            fc.at_command(idx as u64, ps, &mut src, &before.tokens, m);
        }
        e.set_parser_view(ParserView { scope: f.scope().clone(), aliases: ps.alias_info.clone(), src: f.file.src.clone() });
        e.begin_command_records();
        let res = e.elab_command(&got);
        let effects = e.take_effects();
        if std::env::var("LEAP_PARSE_STAGE_TRACE").is_ok_and(|t| t == m) {
            let kind = got.node_kind().map(|k| e.m.st.names.display(k)).unwrap_or_default();
            let res = match &res {
                Ok(()) => "ok".to_string(),
                Err(x) => match x.message() {
                    Some(x) => e.error_text(x).to_owned(),
                    None => "postponed".into(),
                },
            };
            let fx: Vec<String> = effects.parser.iter().map(|p| match p {
                ParserEffect::Register(en, ..) => format!("register {en:?}"),
                ParserEffect::PushScope(_) => "push".into(),
                ParserEffect::PopScope(_) => "pop".into(),
                ParserEffect::EndLocalScope(d, _) => format!("end_local_scope {d}"),
                ParserEffect::Activate(ns, _) => format!("activate {}", e.m.st.names.display(*ns)),
            }).collect();
            eprintln!("{m} command {idx} {kind}: {res}; effects {fx:?}");
        }
        for p in effects.parser {
            let mut src = Src::new(&mut *e, None);
            match p {
                ParserEffect::Register(entry, scope, _) => {
                    match f.register(ps, &mut src, &entry, scope) {
                        Ok(added) => {
                            for (entry, scope) in added {
                                match scope {
                                    Kind::Global => parser_entries.push((None, entry)),
                                    Kind::Scoped(ns) => parser_entries.push((Some(ns), entry)),
                                    Kind::Local => {}
                                }
                            }
                        }
                        Err(x) => r.error = Some(format!("command {idx}: {x}")),
                    }
                }
                ParserEffect::PushScope(_) => f.push_scope(),
                ParserEffect::PopScope(_) => f.pop_scope(),
                ParserEffect::EndLocalScope(d, _) => f.end_local_scope(d),
                ParserEffect::Activate(ns, _) => f.activate_with(ps, &mut src, ns),
            }
        }
        // The parser state the command leaves against stock's.
        if r.incomplete.is_none()
            && let Err(d) = same_change(&e.m.st.names, &before, f.scope(), v.get("state"))
        {
            let kind = got.node_kind().map(|k| e.m.st.names.display(k)).unwrap_or_default();
            let (why, blocks) = match &res {
                Err(x) => match x.message() {
                    Some(msg) => (e.error_text(msg).to_owned(), true),
                    None => ("postponed or out of fuel".into(), true),
                },
                Ok(()) => (format!("its parser state change differs: {d}"), false),
            };
            r.incomplete = Some(format!("{m} command {idx} ({kind}): {why}"));
            r.incomplete_at = Some(idx);
            r.incomplete_blocks = blocks;
        }
        idx += 1;
        if Frontend::is_terminal(ps, &got) { break; }
    }
    // A module that stopped early leaves its importers without the rest of its entries.
    if (r.first_difference.is_some() || r.error.is_some()) && r.incomplete.is_none() {
        r.incomplete_blocks = true;
        r.incomplete = Some(format!("{m}: {}", r.first_difference.as_ref().map_or_else(|| r.error.clone().unwrap_or_default(), |d| d.1.clone())));
        r.incomplete_at = Some(idx);
    }
    let _ = e.end_file();
    let imports = fe.map(|f| f.imports.clone()).unwrap_or_default();
    export.add(m.to_string(), Module { imports, entries: parser_entries });
    r
}

/// Whether the parser state changed from `a` to `b` as stock's state changed (`ParseDump`'s delta `stock`, none
/// for no change): the parsers each category gained and lost, the categories made, and the tokens stock added and
/// removed; or the first difference.
fn same_change(names: &crate::name::Names, a: &Arc<super::engine::Scope>, b: &Arc<super::engine::Scope>, stock: Option<&serde_json::Value>) -> Result<(), String> {
    use std::collections::BTreeMap;
    use std::collections::BTreeSet;
    let name = |v: &serde_json::Value| -> String { v.as_array().map(|a| a.iter().map(|c| c.as_str().map_or_else(|| c.to_string(), str::to_string)).collect::<Vec<_>>().join(".")).unwrap_or_default() };
    type Change = BTreeMap<String, (bool, BTreeSet<String>, BTreeSet<String>)>;
    let mut theirs: Change = BTreeMap::new();
    let empty = Vec::new();
    if let Some(d) = stock {
        for c in d["cats"].as_array().unwrap_or(&empty) {
            if c.get("gone").is_some() {
                return Err(format!("stock removed category {}", name(&c["cat"])));
            }
            let add = c["add"].as_array().unwrap_or(&empty).iter().map(|x| name(&x[0])).collect();
            let del = c["del"].as_array().unwrap_or(&empty).iter().map(name).collect();
            theirs.insert(name(&c["cat"]), (c["new"].as_bool() == Some(true), add, del));
        }
        for t in d["tokAdd"].as_array().unwrap_or(&empty).iter().filter_map(|t| t.as_str()) {
            if !b.tokens.contains(t) || a.tokens.contains(t) {
                return Err(format!("token {t:?} not added"));
            }
        }
        for t in d["tokDel"].as_array().unwrap_or(&empty).iter().filter_map(|t| t.as_str()) {
            if b.tokens.contains(t) || !a.tokens.contains(t) {
                return Err(format!("token {t:?} not removed"));
            }
        }
    }
    let mut ours: Change = BTreeMap::new();
    if !Arc::ptr_eq(a, b) {
        for (c, cb) in &b.cats {
            let old = a.cats.get(c);
            let added: BTreeSet<String> = cb.decls.keys().filter(|d| old.is_none_or(|o| !o.decls.contains_key(*d))).map(|d| names.display(*d)).collect();
            let removed: BTreeSet<String> = old.map_or(BTreeSet::new(), |o| o.decls.keys().filter(|d| !cb.decls.contains_key(*d)).map(|d| names.display(*d)).collect());
            if old.is_none() || !added.is_empty() || !removed.is_empty() {
                ours.insert(names.display(*c), (old.is_none(), added, removed));
            }
        }
        if let Some(c) = a.cats.keys().find(|c| !b.cats.contains_key(*c)) {
            return Err(format!("category {} removed", names.display(*c)));
        }
    }
    if ours == theirs {
        return Ok(());
    }
    for (c, x) in &theirs {
        match ours.get(c) {
            None => return Err(format!("{c}: stock's change not made")),
            Some(y) if y != x => {
                let missing: Vec<&String> = x.1.difference(&y.1).take(3).collect();
                let extra: Vec<&String> = y.1.difference(&x.1).take(3).collect();
                return Err(format!("{c}: parsers not added {missing:?}, added beyond stock's {extra:?}"));
            }
            _ => {}
        }
    }
    let c = ours.keys().find(|c| !theirs.contains_key(*c)).cloned().unwrap_or_default();
    Err(format!("{c}: changed where stock's did not"))
}
