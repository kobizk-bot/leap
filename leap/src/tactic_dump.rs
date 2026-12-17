//! Source tactic snapshots for the divergence probe. Render at the native InfoTree recording point, while each
//! side's metavariable assignments are still those of the step, rather than at declaration reset.
use crate::{core::Core, elab::Elab, syntax::{Info, Node, Syntax}};
use std::{cell::RefCell, io::Write, path::Path};

struct Recorder {
    traces: Vec<String>,
    state: serde_json::Value,
    start: u32,
    end: u32,
    source: String,
    ranges: Option<rustc_hash::FxHashSet<(u32,u32)>>,
    file: std::fs::File,
    terms: std::fs::File,
    do_terms: std::fs::File,
}

thread_local! { static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) }; }

pub fn init(source: &Path, out: &Path, start: u32, end: u32, traces: &[String]) {
    std::fs::create_dir_all(out).expect("probe output directory");
    let state:serde_json::Value=serde_json::from_slice(&std::fs::read(out.parent().expect("probe parent").join("command.json")).expect("prefix state")).expect("prefix state JSON");
    let ranges=state.get("syntaxRanges").and_then(serde_json::Value::as_array).map(|rows|rows.iter().map(|r|(r[0].as_u64().unwrap() as u32,r[1].as_u64().unwrap() as u32)).collect());
    RECORDER.with(|r| *r.borrow_mut() = Some(Recorder {
        traces: traces.to_vec(),
        state,ranges,
        start, end, source: std::fs::read_to_string(source).expect("probe source"),
        file: std::fs::File::create(out.join("tactics.jsonl")).expect("tactic dump"),
        terms: std::fs::File::create(out.join("terms.jsonl")).expect("term dump"),
        do_terms: std::fs::File::create(out.join("do.jsonl")).expect("do dump"),
    }));
}

impl Recorder {
    fn includes(&self,pos:u32,end:u32)->bool {
        pos>=self.start && end<=self.end && pos<end && self.ranges.as_ref().is_none_or(|r|r.contains(&(pos,end)))
    }
}

pub fn enabled() -> bool { RECORDER.with(|r| r.borrow().is_some()) }

pub fn options<C: Core>(e: &mut Elab<C>) {
    RECORDER.with(|r| {
        if let Some(r) = r.borrow().as_ref() {
            if let Some(entries) = r.state.get("moduleOptions") {
                e.project_options.extend(serde_json::from_value::<Vec<(String, String)>>(entries.clone()).expect("probe module options"));
            }
            for trace in &r.traces { e.project_options.push((format!("trace.{trace}"), "true".into())); }
        }
    });
}

pub fn done(pos: u32) -> bool { RECORDER.with(|r| r.borrow().as_ref().is_some_and(|r| pos >= r.end)) }

/// Lean's source range, which parser nodes inherit from their first and last tokens.
fn span(stx: &Syntax) -> Option<(u32, u32)> {
    fn head(s: &Syntax) -> Option<Info> {
        if s.1 != Info::None { Some(s.1) } else { s.args().iter().find_map(head) }
    }
    fn tail(s: &Syntax) -> Option<Info> {
        if s.1 != Info::None { Some(s.1) } else { s.args().iter().rev().find_map(tail) }
    }
    match (head(stx)?, tail(stx)?) {
        (Info::Orig { pos, .. }, Info::Orig { end, .. }) => Some((pos, end)),
        _ => None,
    }
}

pub fn selected(stx: &Syntax) -> bool {
    if !enabled() { return false }
    if !matches!(&*stx.0, Node::Node(..)) { return false }
    let Some((pos, end)) = span(stx) else { return false };
    RECORDER.with(|r| r.borrow().as_ref().is_some_and(|r| r.includes(pos,end)))
}

/// The result of elaborating a do element, before its enclosing binders close.
pub fn do_term<C: Core>(e: &Elab<C>, stx: &Syntax, expected: crate::expr::Expr, value: crate::expr::Expr) {
    if !enabled() { return }
    let Some((pos, end)) = span(stx) else { return };
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let Some(r) = r.as_mut() else { return };
        if !r.includes(pos,end) { return }
        let raw = |x| crate::pp::pp(&e.m, x, 32);
        let shape=|x|crate::build::equiv::term_shape(e.m.st_ref(),x,12,&|id|e.m.assignment(id));
        let row = serde_json::json!({"start":pos,"end":end,"line":r.source[..pos as usize].matches('\n').count()+1,
            "kind":e.m.st_ref().names.display(stx.kind()),"depth":0,"source":&r.source[pos as usize..end as usize],
            "binder":false,"expected":raw(expected),"value":raw(value),"binderType":null,
            "valueShape":shape(value),"expectedShape":shape(expected)});
        writeln!(r.do_terms, "{row}").expect("write do checkpoint");
    });
}

/// Terms in the native InfoTree, rendered under the declaration's final assignments before reset.
pub fn terms<C: Core>(e: &Elab<C>) {
    if !enabled() { return }
    fn visit<C: Core>(e: &Elab<C>, tree: &crate::elab::info_tree::Tree, depth: usize) {
        use crate::elab::info_tree::{Info, Tree};
        match tree {
            Tree::Context(_, child) => visit(e, child, depth + 1),
            Tree::Node(info, children) => {
                for child in children { visit(e, child, depth + 1); }
                if let Info::Term { stx, expected, expr, is_binder, .. } = info {
                    term(e, stx, *expected, *expr, *is_binder, depth);
                }
            }
            Tree::Hole(id) => if let Some(child) = e.info.assignment.get(id) { visit(e, child, depth); },
            Tree::Lean(_) | Tree::Frozen(_) => {}
        }
    }
    for frame in e.info.frames.iter().chain(std::iter::once(&e.info.trees)) {
        for tree in frame { visit(e, tree, 0); }
    }
}

/// Structural term checkpoints at the native TermInfo recording point, before scoped variables disappear.
fn term<C: Core>(e: &Elab<C>, stx: &Syntax, expected: Option<crate::expr::Expr>, expr: crate::expr::Expr, binder: bool, depth: usize) {
    if !enabled() { return }
    let Some((pos, end)) = span(stx) else { return };
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let Some(r) = r.as_mut() else { return };
        if !r.includes(pos,end) { return }
        let raw = |x| crate::pp::pp(&e.m, x, 12);
        let shape=|x|crate::build::equiv::term_shape(e.m.st_ref(),x,12,&|id|e.m.assignment(id));
        let ty = if binder {
            match e.m.st_ref().get(expr) { crate::expr::E::FVar(id) => Some(raw(e.m.fdecl(id).ty)), _ => None }
        } else { None };
        let kind = if stx.is_ident() { "ident".into() } else { e.m.st_ref().names.display(stx.kind()) };
        let source=&r.source[pos as usize..end as usize];
        let source=if r.state["sourceKind"]=="corpus" {source.lines().next().unwrap_or("")}else{source};
        let row = serde_json::json!({"start":pos,"end":end,"line":r.source[..pos as usize].matches('\n').count()+1,
            "kind":kind,"depth":depth,"source":source,
            "binder":binder,"expected":expected.map(raw),"value":raw(expr),"binderType":ty,
            "valueShape":shape(expr),"expectedShape":expected.map(shape),"binderTypeShape":if binder {
                match e.m.st_ref().get(expr) {crate::expr::E::FVar(id)=>Some(shape(e.m.fdecl(id).ty)),_=>None}
            }else{None}});
        writeln!(r.terms, "{row}").expect("write term checkpoint");
    });
}

/// The file-local caches and declaration generator that `.olean` does not serialize.
pub fn enter_command<C: Core>(e: &mut Elab<C>, stx: &Syntax) {
    RECORDER.with(|r| {
        let r = r.borrow();
        let Some(r) = r.as_ref() else { return };
        if !stx.head_pos().is_some_and(|pos| pos >= r.start && pos < r.end) { return }
        e.command_aux_name_idx = r.state["commandIndex"].as_u64().expect("command name index") as usize;
        e.module_matchers.clear();
        e.module_matchers.extend(r.state["matchers"].as_array().expect("prefix matchers").iter()
            .map(|n| crate::info::name(&mut e.m.st().names, n).into()));
        e.module_aux_lemmas.clear();
        e.module_aux_lemmas.extend(r.state["auxLemmas"].as_array().expect("prefix auxiliary lemmas").iter().map(|a| {
            let name = crate::info::name(&mut e.m.st().names, &a["name"]);
            let ty = e.m.find(name).map_or(crate::expr::Expr(0), |c| c.ty);
            crate::elab::AuxLemma {
                name, ty,
                private: a["private"].as_bool().expect("private flag"), defeq: a["defeq"].as_bool().expect("defeq flag"),
            }
        }));
    });
}

pub fn goals<C: Core>(e: &mut Elab<C>, goals: &[u32]) -> String {
    if goals.is_empty() { return "no goals".into() }
    let s = e.diagnostic_goals(goals).expect("diagnostic goal pretty printing");
    s.strip_prefix("unsolved goals\n").expect("unsolved-goal message prefix").trim().to_string()
}

pub fn record<C: Core>(e: &Elab<C>, info: &crate::elab::info_tree::Info, before: String, after: String, error: Option<String>) {
    let crate::elab::info_tree::Info::Tactic { stx, before: goals_before, after: goals_after, .. } = info else { unreachable!() };
    let (pos, end) = span(stx).expect("selected source tactic range");
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let r = r.as_mut().expect("selected tactic recorder");
        let row = serde_json::json!({"start":pos,"end":end,"kind":e.m.st_ref().names.display(stx.kind()),
            "depth":e.info.frames.len(),
            "line":r.source[..pos as usize].matches('\n').count()+1,
            "tactic":&r.source[pos as usize..end as usize],"before":before,"after":after,
            "goalsBefore":goals_before.goals.len(),"goalsAfter":goals_after.goals.len(),"error":error});
        writeln!(r.file, "{row}").expect("write tactic snapshot");
        r.file.flush().expect("flush tactic snapshot");
    });
}
