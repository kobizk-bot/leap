//! Parsing a file (`Lean/Parser/Module.lean`): the header, then one command at a time from where the last one
//! stopped, recovering from errors as stock does; and the [`Frontend`] a driver runs a file with, which keeps
//! the parser state between commands.
use super::engine::{Antiquot, Arg, Ctx, Engine, Graph, Interp, Kinds, P, Pid, Scope, St, line_starts};
use super::eval::{Preds, Rt, V};
use super::tokens::TokenTable;
use super::parsers::{Parsers, Src};
use super::state::{Entry, Export, Import};
use super::stx::{Info, Stx};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use std::rc::Rc;
use std::sync::Arc;

/// A file being parsed, and where its next command starts (`ModuleParserState`).
pub struct File {
    pub src: Arc<str>,
    pub(crate) lines: Vec<u32>,
    pub pos: u32,
    pub recovering: bool,
    has_leading: bool,
    /// Unsupported parsers run, by declaration.
    pub unsupported: FxHashMap<Name, u32>,
    lean_error: Option<(Name, String)>,
    /// Parser declarations the last command named that are not read yet: read them
    /// (`Parsers::parser_of_decl`), [`File::rewind`] and parse the command again.
    pub needed: Vec<Name>,
    pub needed_scoped: Vec<Name>,
    pub needed_lean_binds: Vec<Pid>,
    /// The errors parsing the last command reported (`parseCommand`'s messages): where each is, where its range ends,
    /// and its text.
    pub errors: Vec<(u32, Option<u32>, String)>,
    /// The options `doc.verso` and `doc.verso.module` of the scope the next command is parsed in (the parser
    /// context's `options`).
    pub verso: bool,
    pub verso_module: Option<bool>,
}

/// Where a file's next command starts, to parse it again.
#[derive(Clone, Copy)]
pub struct Mark {
    pos: u32,
    recovering: bool,
    has_leading: bool,
}

impl File {
    pub fn new(src: &str) -> File {
        File { src: src.into(), lines: line_starts(src), pos: 0, recovering: false, has_leading: true, unsupported: FxHashMap::default(), lean_error: None, needed: Vec::new(), needed_scoped: Vec::new(), needed_lean_binds: Vec::new(), errors: Vec::new(), verso: false, verso_module: None }
    }

    pub fn mark(&self) -> Mark {
        Mark { pos: self.pos, recovering: self.recovering, has_leading: self.has_leading }
    }
    pub fn rewind(&mut self, m: Mark) {
        (self.pos, self.recovering, self.has_leading) = (m.pos, m.recovering, m.has_leading);
    }

    /// `parseHeader` (`Lean/Parser/Module.lean:67–115`).
    pub fn header(&mut self, ps: &Parsers, rt: &mut dyn Interp) -> Stx {
        let scope = Arc::new(Scope { tokens: ps.header_tokens.clone(), ..ps.builtin.clone() });
        let c = Parsers::ctx(scope);
        let mut e = Engine::new(&ps.g, rt, &ps.k, &self.src, &self.lines, ps.antiquot_expr);
        e.verso_k = Some(&ps.verso_k);
        let mut s = St::new(self.src.len(), 0);
        self.errors.clear();
        e.whitespace(&c, &mut s);
        if !s.has_error() {
            e.run(ps.header, &c, &mut s);
        }
        for (pos, trailing, err) in s.recovered.drain(..) {
            self.errors.push(err.report(pos, trailing));
        }
        if let Some(err) = s.err.as_ref() {
            self.errors.push(err.report(s.pos, s.last_trailing()));
        }
        let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
        collect_header_modifier_errors(e.rt.names(), &stx, &mut self.errors);
        let (stx, set) = start_of_file_leading(&stx);
        self.pos = s.pos;
        self.recovering = s.has_error();
        self.has_leading = !set;
        stx
    }

    /// `parseCommand`: the next command in `scope`.
    pub fn command(&mut self, ps: &Parsers, rt: &mut dyn Interp, scope: &Arc<Scope>) -> Stx {
        let c = Ctx { verso: self.verso, verso_module: self.verso_module, ..Parsers::ctx(scope.clone()) };
        let mut e = Engine::new(&ps.g, rt, &ps.k, &self.src, &self.lines, ps.antiquot_expr);
        e.verso_k = Some(&ps.verso_k);
        let mut stx;
        self.errors.clear();
        loop {
            if self.pos as usize >= self.src.len() {
                let p = self.pos;
                let atom = Stx::Atom(Info::Orig { lead: p, pos: p, trail: p, end: p }, "".into());
                stx = Stx::node(ps.k.eoi, vec![atom]);
                break;
            }
            let start = self.pos;
            let mut s = St::new(self.src.len(), start);
            e.whitespace(&c, &mut s);
            if !s.has_error() {
                e.run(ps.command, &c, &mut s);
            }
            for (pos, trailing, err) in s.recovered.drain(..) {
                self.errors.push(err.report(pos, trailing));
            }
            self.pos = s.pos;
            if self.recovering && s.size() > 0 && is_antiquot(&e, &s.back()) {
                continue;
            }
            if !s.has_error() {
                stx = s.back();
                self.recovering = false;
                break;
            }
            if self.pos == start {
                self.pos = e.token_end(&c, self.pos).unwrap_or(self.pos + 1);
            }
            let ignore = s.size() == 0 || s.back().head_info().and_then(Info::pos).is_none();
            if !(self.recovering && ignore) {
                let err = s.err.as_ref().expect("a parse error");
                self.errors.push(err.report(s.pos, s.last_trailing()));
            }
            self.recovering = true;
            if !ignore {
                stx = s.back();
                break;
            }
        }
        self.lean_error = e.lean_error.take();
        self.needed = std::mem::take(&mut e.needed);
        self.needed_scoped = std::mem::take(&mut e.needed_scoped);
        self.needed_lean_binds = std::mem::take(&mut e.needed_lean_binds);
        for (n, k) in e.unsupported.drain() {
            *self.unsupported.entry(n).or_default() += k;
        }
        if self.has_leading {
            stx = start_of_file_leading(&stx).0;
        }
        self.has_leading = false;
        stx
    }
}

fn is_antiquot(e: &Engine, stx: &Stx) -> bool {
    matches!(stx, Stx::Node(_, k, _) if e.rt.names().last_str(*k) == Some("antiquot"))
}

/// `setStartOfFileLeading`: the first token's leading whitespace starts at the start of the file.
fn start_of_file_leading(stx: &Stx) -> (Stx, bool) {
    match stx.head_info() {
        Some(Info::Orig { pos, trail, end, .. }) => (stx.set_head_info(Info::Orig { lead: 0, pos, trail, end }), true),
        _ => (stx.clone(), false),
    }
}

/// Whether a parsed header opens a `module` file (`Lean.Parser.Module.header` arg 0).
pub fn header_is_module(header: &Stx) -> bool {
    header.args().first().is_some_and(|p| !p.args().is_empty())
}

/// The modules a parsed header imports, `Init` first unless it says `prelude` (Lean's
/// `HeaderSyntax.imports`).
pub fn header_imports(names: &Names, header: &Stx) -> Vec<Import> {
    let a = header.args();
    let prelude = a.get(1).is_some_and(|p| !p.args().is_empty());
    let is_module = header_is_module(header);
    let mut out = Vec::new();
    if !prelude { out.push(Import { module: "Init".into(), exported: true, all: false }); }
    for i in a.get(2).map(Stx::args).unwrap_or_default() {
        if let Some(m) = i.args().iter().find_map(|a| if let Stx::Ident(_, _, m, _) = a { Some(*m) } else { None }) {
            let present = |index| i.args().get(index).is_some_and(|p: &Stx| !p.args().is_empty());
            out.push(Import { module: names.display(m), exported: !is_module || present(0), all: present(3) });
        }
    }
    out
}

/// How an entry a command adds is in force (Lean's `AttributeKind`): everywhere after it, in the
/// namespace's scope, or until the end of the current section or namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Global,
    Scoped(Name),
    Local,
}

/// A file's frontend as a driver runs it: the header, then the next command each time, with the parser
/// state the elaborated commands leave. The parser state is a stack, as Lean's `ScopedEnvExtension` keeps
/// it: [`Frontend::push_scope`] and [`Frontend::pop_scope`] at `namespace`, `section` and `end`; global
/// entries reach every level, scoped ones every level where their namespace is active, local ones the top and the
/// levels below it up to the first that delimits them.
pub struct Frontend {
    pub file: File,
    /// The parser state, innermost scope last.
    pub scopes: Vec<Arc<Scope>>,
    /// Whether each scope delimits local entries (`ScopedEnvExtension.State.delimitsLocal`), innermost last.
    pub delimits_local: Vec<bool>,
    /// The modules the header imports.
    pub imports: Vec<Import>,
    /// Whether the header declares `module` (`globalLevel != .private`).
    pub is_module: bool,
}

/// A frontend's parser state (`Frontend::save`).
pub struct Saved {
    scopes: Vec<Arc<Scope>>,
    delimits_local: Vec<bool>,
}

impl Frontend {
    /// Parse the header of `text`. [`Frontend::start`] then starts the parser state from its imports.
    pub fn new(ps: &Parsers, src: &mut Src, text: &str) -> (Frontend, Stx) {
        let mut file = File::new(text);
        let header = {
            let mut preds = Preds::new(ps.command_memo());
            let mut rt = Rt::new(src, &ps.k, file.src.clone(), &mut preds);
            file.header(ps, &mut rt)
        };
        let is_module = header_is_module(&header);
        let imports = header_imports(src.names(), &header);
        (Frontend { file, scopes: Vec::new(), delimits_local: Vec::new(), imports, is_module }, header)
    }

    /// The parser state the file starts from: what its imports declare.
    pub fn start(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Arc::new(ps.scope(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// Like [`Frontend::start`], for a single-module build that does not reuse prefix scopes.
    pub fn start_once(&mut self, ps: &mut Parsers, src: &mut Src, export: &Export) {
        self.scopes = vec![Arc::new(ps.scope_once(src, export, &self.imports, self.is_module))];
        self.delimits_local = vec![true];
    }

    /// The parser state in force.
    pub fn scope(&self) -> &Arc<Scope> {
        self.scopes.last().expect("parser state")
    }

    /// The next command (`Lean.Parser.Command.eoi` at the end of the file). Parser declarations it names
    /// that are not read yet (`parserOfStack`) are read, and the command parsed again.
    pub fn next_command(&mut self, ps: &mut Parsers, src: &mut Src) -> Stx {
        let mark = self.file.mark();
        loop {
            let stx = {
                let mut preds = Preds::new(ps.command_memo());
                let mut rt = Rt::new(src, &ps.k, self.file.src.clone(), &mut preds);
                let scope = self.scope().clone();
                self.file.command(ps, &mut rt, &scope)
            };
            if let Some(failure) = self.file.lean_error.take() { ps.failures.push(failure); }
            if self.file.needed.is_empty() && self.file.needed_scoped.is_empty() && self.file.needed_lean_binds.is_empty() {
                return stx;
            }
            for pid in std::mem::take(&mut self.file.needed_lean_binds) {
                if let Err((decl, e)) = ps.bind_lean_pid(src, pid) {
                    ps.failures.push((decl, e));
                }
            }
            for ns in std::mem::take(&mut self.file.needed_scoped) {
                self.materialize_scoped(ps, src, ns);
            }
            let cats = self.scope().cats.keys().copied().collect();
            for d in std::mem::take(&mut self.file.needed) {
                if ps.unreadable_without_lean(d) {
                    match ps.read_in_lean(src, d) {
                        Ok(upgraded) => {
                            for (pid, first, tokens) in upgraded {
                                for scope in &mut self.scopes {
                                    if scope.needs_reindex(pid, &first, &tokens) {
                                        Arc::make_mut(scope).reindex_parser(pid, &first, &tokens);
                                    }
                                }
                            }
                        }
                        Err(e) => ps.failures.push((d, e)),
                    }
                } else if let Err(e) = ps.parser_of_decl(src, &cats, d) {
                    ps.failures.push((d, e));
                    ps.mark_unsupported(d);
                }
            }
            self.file.rewind(mark);
        }
    }

    /// The end-of-input marker has no command body.
    pub fn is_eoi(ps: &Parsers, stx: &Stx) -> bool {
        stx.node_kind() == Some(ps.k.eoi)
    }

    /// Whether the frontend stops after elaborating this command (`Parser.isTerminalCommand`).
    pub fn is_terminal(ps: &Parsers, stx: &Stx) -> bool {
        stx.node_kind().is_some_and(|kind| kind == ps.k.eoi || kind == ps.k.exit || kind == ps.k.import)
    }

    /// Register an entry a command adds (`parserExtension.add`), as Lean's parser attribute does for a parser: its
    /// tokens first (`addToken`, each an entry of its own, of the attribute's kind), its node kinds (`collectKinds`,
    /// each by `addSyntaxNodeKind`, global), then the parser. A parser's declaration must be in the environment first.
    /// A command's node kind on its own is among its parser's. The entries registered, in order, with their kinds.
    pub fn register(&mut self, ps: &mut Parsers, src: &mut Src, e: &Entry, kind: Kind) -> Result<Vec<(Entry, Kind)>, String> {
        let cats = self.scope().cats.keys().copied().collect();
        let mut entries = Vec::new();
        match e {
            Entry::Parser { decl, .. } => {
                let (_, p) = ps.parser_of_decl(src, &cats, *decl)?;
                let info = ps.g.info(p);
                entries.extend(info.tokens.iter().map(|t| (Entry::Token(t.clone()), kind)));
                entries.extend(super::kind_set::order(src.names(), &info.kinds).into_iter().map(|k| (Entry::Kind(k), Kind::Global)));
            }
            _ => {}
        }
        entries.push((e.clone(), kind));
        for (en, kind) in &entries {
            let kind = *kind;
            let x = ps.read(src, &cats, en)?;
            // Lean's `stateStackModify`: the top, and each level below a top that does not delimit local entries.
            let local_from = self.delimits_local.iter().rposition(|&d| d).unwrap_or(0);
            for (i, s) in self.scopes.iter_mut().enumerate() {
                let s = Arc::make_mut(s);
                match kind {
                    Kind::Global => s.apply(&x),
                    Kind::Scoped(ns) => {
                        s.scoped.entry(ns).or_default().push_back(x.clone());
                        if s.active.contains(&ns) {
                            s.apply(&x);
                        }
                    }
                    Kind::Local => {
                        if i >= local_from {
                            s.apply(&x);
                        }
                    }
                }
            }
        }
        Ok(entries)
    }

    /// The parser state, for `Frontend::restore`.
    pub fn save(&self) -> Saved {
        Saved { scopes: self.scopes.clone(), delimits_local: self.delimits_local.clone() }
    }

    /// Go back to the parser state `save` gave.
    pub fn restore(&mut self, s: &Saved) {
        self.scopes.clone_from(&s.scopes);
        self.delimits_local.clone_from(&s.delimits_local);
    }

    /// `activateScoped`: the entries scoped to `ns` come into force in the current scope.
    fn materialize_scoped(&mut self, ps: &mut Parsers, src: &mut Src, ns: Name) {
        let Some(raw) = self.scope().deferred_scoped.get(&ns).cloned() else {
            return;
        };
        let mut cats: rustc_hash::FxHashSet<Name> = self.scope().cats.keys().copied().collect();
        let mut compiled = im::Vector::new();
        for item in raw.iter() {
            match item {
                crate::parse::engine::DeferredScoped::Flat(flat_entry) => {
                    let prev_len = compiled.len();
                    ps.decode_deferred_flat(*flat_entry, &mut compiled);
                    for entry in compiled.iter().skip(prev_len) {
                        if let crate::parse::engine::Scoped::Category(c, _) = entry {
                            cats.insert(*c);
                        }
                    }
                }
                crate::parse::engine::DeferredScoped::Decoded(entry) => {
                    if let crate::parse::engine::Scoped::Category(c, _) = entry {
                        cats.insert(*c);
                    }
                    ps.push_deferred_scoped(entry.clone(), &mut compiled);
                }
                crate::parse::engine::DeferredScoped::Raw(module, e) => match ps.read(src, &cats, e) {
                    Ok(x) => {
                        if let crate::parse::engine::Scoped::Category(c, _) = &x {
                            cats.insert(*c);
                        }
                        compiled.push_back(x);
                    }
                    Err(err) => {
                        ps.failures.push((Name::ANON, format!("{module}: {err}")));
                    }
                },
            }
        }
        for scope_rc in &mut self.scopes {
            if scope_rc.deferred_scoped.contains_key(&ns) {
                let s = Arc::make_mut(scope_rc);
                s.deferred_scoped.remove(&ns);
                if !compiled.is_empty() {
                    let mut combined = compiled.clone();
                    if let Some(existing) = s.scoped.remove(&ns) {
                        combined.append(existing);
                    }
                    s.scoped.insert(ns, combined);
                }
            }
        }
    }

    pub fn activate_with(&mut self, ps: &mut Parsers, src: &mut Src, ns: Name) {
        if self.scope().active.contains(&ns) {
            return;
        }
        self.materialize_scoped(ps, src, ns);
        Arc::make_mut(self.scopes.last_mut().expect("parser state")).activate(ns);
    }

    pub fn activate(&mut self, ns: Name) {
        if self.scope().active.contains(&ns) {
            return;
        }
        Arc::make_mut(self.scopes.last_mut().expect("parser state")).activate(ns);
    }
    pub fn push_scope(&mut self) {
        let top = self.scope().clone();
        self.scopes.push(top);
        self.delimits_local.push(true);
    }
    pub fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
            self.delimits_local.pop();
        }
    }
    /// `end_local_scope depth` (`setDelimitsLocal`): the innermost `depth` scopes no longer delimit local entries.
    pub fn end_local_scope(&mut self, depth: usize) {
        let n = self.delimits_local.len();
        for d in &mut self.delimits_local[n.saturating_sub(depth)..] {
            *d = false;
        }
    }
}

/// Exact port of `Lean.FileMap` (`Lean/Data/Position.lean:58–100`) for O(N) build + O(log L)
/// byte-offset to 1-based `(line, column)` conversion, including past-EOF offsets `(last_line, pos - eof)`.
/// Caches the last `(line_idx, byte_pos, col)` cursor so forward lookups on the same line stay O(1) amortized.
pub struct LeanFileMap<'a> {
    source: &'a str,
    positions: Vec<usize>,
    cursor: std::cell::Cell<(usize, usize, usize)>,
}

impl<'a> LeanFileMap<'a> {
    pub fn new(source: &'a str) -> Self {
        let mut positions = vec![0usize];
        for (i, b) in source.bytes().enumerate() {
            if b == b'\n' {
                positions.push(i + 1);
            }
        }
        positions.push(source.len());
        Self { source, positions, cursor: std::cell::Cell::new((0, 0, 0)) }
    }

    fn last_line(&self) -> usize {
        self.positions.len() - 1
    }

    fn get_line(&self, idx: usize) -> usize {
        (idx + 1).min(self.last_line())
    }

    pub fn to_position(&self, pos: usize) -> (usize, usize) {
        let eof = *self.positions.last().expect("non-empty positions");
        if self.positions.len() >= 2 && pos <= eof {
            let mut b = 0usize;
            let mut e = self.positions.len() - 1;
            while e != b + 1 {
                let m = (b + e) / 2;
                let pos_m = self.positions[m];
                if pos == pos_m {
                    return (self.get_line(m), 0);
                } else if pos > pos_m {
                    b = m;
                } else {
                    e = m;
                }
            }
            let pos_b = self.positions[b];
            let (cur_line, cur_byte, cur_col) = self.cursor.get();
            let (mut cur, mut col) = if cur_line == b && cur_byte >= pos_b && cur_byte <= pos {
                (cur_byte, cur_col)
            } else {
                (pos_b, 0)
            };
            for ch in self.source[cur..].chars() {
                if cur >= pos {
                    break;
                }
                cur += ch.len_utf8();
                col += 1;
            }
            self.cursor.set((b, cur, col));
            (self.get_line(b), col)
        } else {
            (self.last_line(), pos.saturating_sub(eof))
        }
    }
}

/// Exact port of `Lean.Shell`'s `#lang` prefix handling (`Lean/Shell.lean:517–528`):
/// strips `#lang lean4` up to (retaining) `\n`, or returns `Err("unknown language '...'\\n")`.
/// Uses Lean's `Char.isWhitespace` (`' ' | '\t' | '\r' | '\n'`, `Init/Data/Char/Basic.lean:97`),
/// not Rust's `trim_ascii()` (which also strips form feed `\x0c`).
pub fn strip_hash_lang(source: &str) -> Result<&str, String> {
    if let Some(rest) = source.strip_prefix("#lang") {
        let end_line = rest.find('\n').unwrap_or(rest.len());
        let lang_id = rest[..end_line].trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n'));
        if lang_id != "lean4" {
            return Err(format!("unknown language '{lang_id}'\n"));
        }
        return Ok(&rest[end_line..]);
    }
    Ok(source)
}

/// Iterative round-trippable module name spelling for `plan::Import.module`: escapes every
/// non-identifier component with `«...»` (including pseudo-syntax like `#A.B`) so `«#A.B»` and
/// `«#A».B` stay distinct without quadratic prefix copying.
fn format_plan_module_name(names: &Names, n: Name) -> String {
    let parts = names.parts(n);
    if parts.is_empty() {
        return "[anonymous]".into();
    }
    use super::chars::{is_id_first, is_id_rest};
    use std::fmt::Write;
    let mut out = String::new();
    for (i, part) in parts.into_iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match part {
            crate::name::Part::Str(sym) => {
                let s = names.sym_str(sym);
                let mut cs = s.chars();
                if cs.next().is_some_and(is_id_first) && cs.all(is_id_rest) {
                    out.push_str(s);
                } else if s.contains('»') {
                    out.push_str(s);
                } else {
                    out.push('«');
                    out.push_str(s);
                    out.push('»');
                }
            }
            crate::name::Part::Num(k) => {
                let _ = write!(out, "{k}");
            }
        }
    }
    out
}

/// Semantic import-modifier validation from `Lean.Parser.parseHeader` (`Lean/Parser/Module.lean:87–108`).
fn collect_header_modifier_errors(names: &Names, stx: &Stx, errors: &mut Vec<(u32, Option<u32>, String)>) {
    let header_args = stx.args();
    if header_args.len() < 3 {
        return;
    }
    let module_present = !header_args[0].args().is_empty();
    let tk_range = |tk: &Stx| -> (u32, Option<u32>) {
        let pos = tk.head_info().and_then(Info::pos).unwrap_or(0);
        let end = tk.tail_info().and_then(Info::end).unwrap_or(pos);
        (pos, Some(end))
    };
    fn is_mod_tk<'a>(names: &Names, opt: &'a Stx, expected: &str) -> Result<Option<&'a Stx>, ()> {
        let args = opt.args();
        if args.is_empty() {
            return Ok(None);
        }
        if args.len() != 1 {
            return Err(());
        }
        let tk = &args[0];
        if matches!(tk, Stx::Missing) {
            return Ok(None);
        }
        if tk.node_kind().is_some_and(|k| names.display(k).to_string() == expected) {
            Ok(Some(tk))
        } else {
            Err(())
        }
    }
    for imp in header_args[2].args() {
        let a = imp.args();
        // Matches `(Module.import| $[public%$pubTk?]? $[meta%$metaTk?]? import $[all%$allTk?]? $mod)`:
        // 6 children `[pub_opt, meta_opt, "import", all_opt, mod, partial_dot_opt]` with empty `partial_dot_opt`,
        // non-missing `mod`, and normal (non-splice) optional modifier nodes.
        if a.len() != 6 || matches!(a[4], Stx::Missing) || !a[5].args().is_empty() {
            continue;
        }
        let (Ok(pub_tk), Ok(meta_tk), Ok(all_tk)) = (
            is_mod_tk(names, &a[0], "Lean.Parser.Module.public"),
            is_mod_tk(names, &a[1], "Lean.Parser.Module.meta"),
            is_mod_tk(names, &a[3], "Lean.Parser.Module.all"),
        ) else {
            continue;
        };
        if !module_present {
            if let Some(tk) = pub_tk {
                let (p, e) = tk_range(tk);
                errors.push((p, e, "cannot use `public import` without `module`".into()));
            }
            if let Some(tk) = meta_tk {
                let (p, e) = tk_range(tk);
                errors.push((p, e, "cannot use `meta import` without `module`".into()));
            }
            if let Some(tk) = all_tk {
                let (p, e) = tk_range(tk);
                errors.push((p, e, "cannot use `import all` without `module`".into()));
            }
        } else if let Some(tk) = all_tk
            && pub_tk.is_some()
        {
            let mod_name = match &a[4] {
                Stx::Ident(_, _, m, _) => crate::pretty::names::to_string(names, *m),
                _ => "[anonymous]".into(),
            };
            let (p, e) = tk_range(tk);
            errors.push((
                p,
                e,
                format!(
                    "cannot use `all` with `public import`; consider using separate `public import {mod_name}` and `import all {mod_name}` directives in order to import public data into the public scope and private data into the private scope."
                ),
            ));
        }
    }
}

/// Builtin token table of `Lean.Parser.Module.updateTokens (getTokenTable (← mkEmptyEnvironment))`
/// (`Lean/Parser/Module.lean:70`), so raw CLI header parsing tokenizes keywords and symbols
/// identically to stock `lean` without loading a toolchain export.
const HEADER_BUILTIN_TOKENS: &[&str] = &[
    "_", "$", "(", ")", ":", "::", ":=", "[", "]", "?", "*", "+", ",", ",*", ";", ";*",
    "{", "}", ".", "..", ".(", ".{", "@", "@[", "@&", "-", "->", "|", "|>.", "|*",
    "=/=", "=>", "=?=", "`", "`(", "`(tactic|", "/-!", "/--", "<", "<-", "<|", "<=", "!", "&",
    "⟩", "⟨", "⋯", "⦄", "⦃", "↦", "→", "←", "∀", "▸", "·", "λ",
    "mut", "mutual", "match", "match_expr", "macro", "macro_rules", "meta", "module",
    "monotonicity_by", "end", "ensure_expected_type%", "ensure_type_of%", "example", "export",
    "extends", "elab", "elab_rules", "elabToSyntax%", "else", "continue", "contract_eposts%",
    "coinductive", "coinductive_fixpoint", "clear%", "class", "catch", "idbg", "in",
    "inductive", "inductive_fixpoint", "instance", "infix", "infixr", "infixl",
    "inferInstanceAs", "initialize", "init_grind_norm", "init_quot", "include", "if", "import",
    "try", "trailing_parser", "tactic_tag", "tactic_alt", "tactic_name", "tactic_extension",
    "termination_by", "termination_by?", "type_of%", "theorem", "then", "throwNamedError",
    "throwNamedErrorAt", "binop_lazy%", "binop%", "binrel_no_prop%", "binrel%",
    "binder_predicate", "by", "break", "builtin_initialize", "Type", "StateRefT", "Sort",
    "Prop", "suffices", "sorry", "show", "show_term_elab", "structure", "struct_inst_default%",
    "scoped", "set_option", "section", "sepBy1(", "sepBy(", "syntax", "for", "for_in'%",
    "for_in%", "forall", "from", "fun", "finally", "wait_for_expected_type%",
    "wait_if_contains_mvar%", "wait_if_type_contains_mvar%", "wait_if_type_mvar%", "with",
    "with_weak_namespace", "with_decl_name%", "where", "while", "namespace", "nofun", "nomatch",
    "no_error_if_unused%", "no_implicit_lambda%", "no_index", "nonrec", "noncomputable",
    "notation", "panic!", "partial", "partial_fixpoint", "protected", "private",
    "private_decl%", "prelude", "prefix", "public", "postfix", "logNamedWarning",
    "logNamedWarningAt", "logNamedError", "logNamedErrorAt", "local", "let", "letI", "let_λ",
    "let_fun", "let_delayed", "let_tmp", "let_mvar%", "let_expr", "leading_parser", "leftact%",
    "hiding", "have", "haveI", "dbg_trace", "def", "default_or_ofNonempty%",
    "declare_syntax_cat", "decl_name%", "decreasing_by", "debug_assert!", "deriving",
    "deprecated_module", "deprecated_syntax", "do", "docs_to_verso", "unop%", "unsafe",
    "unreachable!", "unlock_limits", "unless", "until", "unicode(", "universe", "repeat",
    "return", "recommended_spelling", "recall", "recall?", "renaming",
    "register_error_explanation", "register_tactic_tag", "rightact%", "variable", "value_of%",
    "abbrev", "assert_not_imported", "assert_not_exists", "assert!", "axiom", "attribute",
    "add_decl_doc", "all", "omit", "open", "opaque", "#import_path", "#check",
    "#check_assertions", "#check_failure", "#exit", "#eval", "#eval!",
    "#show_deprecated_modules", "#synth", "#print", "#with_exporting", "#where", "#version",
    "#dump_async_env_state", "grind_pattern", "gen_injective_theorems%",
];

struct NullInterp<'a> {
    names: &'a mut Names,
    saw_nested_antiquot: bool,
}

impl Interp for NullInterp<'_> {
    fn names(&self) -> &Names { self.names }
    fn names_mut(&mut self) -> &mut Names { self.names }
    fn pred(&mut self, _: &V, _: Arg) -> Result<bool, String> {
        self.saw_nested_antiquot = true;
        Ok(false)
    }
    fn is_parser_decl(&mut self, _: Name) -> bool { false }
    fn resolve_parser(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
    fn resolve_namespace(&mut self, _: Name, _: &[Name]) -> Vec<Name> { Vec::new() }
    fn lean_run(&mut self, _: u32, _: &str, _: &Ctx, _: &mut St, _: &mut dyn FnMut(&mut dyn Interp, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
        unreachable!("header parser has no Lean parsers")
    }
    fn runs_lean(&self) -> bool { false }
}

struct RawHeaderGrammar {
    g: Graph,
    k: Kinds,
    scope: Arc<Scope>,
    header: Pid,
    antiquot_expr: Pid,
    names: Names,
}

impl RawHeaderGrammar {
    fn new() -> Self {
        let mut names = Names::new();
        let k = Kinds::new(&mut names);
        let mut g = Graph::default();
        let sym = |g: &mut Graph, s: &str| g.add(P::SymbolNoAntiquot(s.into()));
        let seq = |g: &mut Graph, a: Pid, b: Pid| g.add(P::AndThen(a, b));

        let k_antiquot_name = names.of("antiquotName");
        let k_antiquot = names.of("antiquot");
        let k_antiquot_scope = names.of("antiquot_scope");
        let k_optional = names.of("optional");
        let k_many = names.of("many");

        let raw_ident = g.add(P::IdentNoAntiquot);
        let under = sym(&mut g, "_");
        let lparen = sym(&mut g, "(");

        // `antiquotExpr := identNoAntiquot <|> symbolNoAntiquot "_" <|> antiquotNestedExpr` (`Basic.lean:1813`).
        // Entering `antiquotNestedExpr` (`$(...`) signals `NullInterp::saw_nested_antiquot` and stops
        // immediately so `parse_raw_header_or_builtin` delegates to the full export-backed builtin `Parsers` graph
        // regardless of backtracking or leading `$` repetition.
        let nested_pred = g.add_closure(V::Erased);
        let trigger_nested = g.add(P::CheckStackTop(nested_pred, "".into()));
        let antiquot_nested = seq(&mut g, lparen, trigger_nested);
        let ae1 = g.add(P::OrElse(raw_ident, under));
        let antiquot_expr = g.add(P::OrElse(ae1, antiquot_nested));

        let mk_antiquot = |g: &mut Graph, names: &mut Names, label: &str, kind: Name, anonymous: bool| -> Pid {
            let aq_kind = names.append(kind, k_antiquot);
            let no_ws_colon = g.add(P::CheckNoWsBefore(format!("no space before ':{label}'").into()));
            let colon = sym(g, ":");
            let label_p = g.add(P::NonReservedSymbolNoAntiquot(label.into(), false));
            let np1 = seq(g, no_ws_colon, colon);
            let np2 = seq(g, np1, label_p);
            let name_node = g.add(P::Node(k_antiquot_name, np2));
            let name_p = if anonymous {
                let no_colon = g.add(P::CheckNoImmediateColon);
                let push_none = g.add(P::PushNone);
                let fallback = seq(g, no_colon, push_none);
                g.add(P::OrElse(name_node, fallback))
            } else {
                name_node
            };
            let dollar = sym(g, "$");
            let dollar_hidden = g.add(P::SetExpected(Rc::from([]), dollar));
            let no_ws_empty = g.add(P::CheckNoWsBefore("".into()));
            let extra_dollar_step = seq(g, no_ws_empty, dollar);
            let extra_dollars = g.add(P::ManyNoAntiquot(extra_dollar_step));
            let no_ws_splice = g.add(P::CheckNoWsBefore("no space before spliced term".into()));
            let p1 = seq(g, dollar_hidden, extra_dollars);
            let p2 = seq(g, p1, no_ws_splice);
            let p3 = seq(g, p2, antiquot_expr);
            let p4 = seq(g, p3, name_p);
            let atomic = g.add(P::Atomic(p4));
            g.add(P::Node(aq_kind, atomic))
        };

        // `withAntiquotSpliceAndSuffix kind p suffix` (`Basic.lean:1905–1934`, `Extra.lean:41–52`)
        let with_splice = |g: &mut Graph, names: &mut Names, kind: Name, p: Pid, suffix_tok: &str| -> Pid {
            let splice_kind = names.append(kind, k_antiquot_scope);
            let dollar = sym(g, "$");
            let dollar_hidden = g.add(P::SetExpected(Rc::from([]), dollar));
            let no_ws_empty = g.add(P::CheckNoWsBefore("".into()));
            let extra_step = seq(g, no_ws_empty, dollar);
            let extra_dollars = g.add(P::ManyNoAntiquot(extra_step));
            let no_ws_splice = g.add(P::CheckNoWsBefore("no space before spliced term".into()));
            let lbrack = sym(g, "[");
            let rbrack = sym(g, "]");
            let suf = sym(g, suffix_tok);
            let inner_null = g.add(P::Node(k.null, p));
            let s1 = seq(g, dollar_hidden, extra_dollars);
            let s2 = seq(g, s1, no_ws_splice);
            let s3 = seq(g, s2, lbrack);
            let s4 = seq(g, s3, inner_null);
            let s5 = seq(g, s4, rbrack);
            let s6 = seq(g, s5, suf);
            let atomic = g.add(P::Atomic(s6));
            let splice_node = g.add(P::Node(splice_kind, atomic));
            let suffix_splice = g.add(P::WithAntiquotSuffixSplice(kind, p, suf));
            g.add(P::WithAntiquot(splice_node, suffix_splice, Antiquot::TakeLongest))
        };
        let opt = |g: &mut Graph, names: &mut Names, p: Pid| -> Pid {
            let w = with_splice(g, names, k_optional, p, "?");
            g.add(P::OptionalNoAntiquot(w))
        };
        let many = |g: &mut Graph, names: &mut Names, p: Pid| -> Pid {
            let w = with_splice(g, names, k_many, p, "*");
            g.add(P::ManyNoAntiquot(w))
        };

        let ident_aq = mk_antiquot(&mut g, &mut names, "ident", k.ident, true);
        let ident = g.add(P::WithAntiquot(ident_aq, raw_ident, Antiquot::TakeLongest));

        let k_module_tk = names.of("Lean.Parser.Module.moduleTk");
        let k_prelude = names.of("Lean.Parser.Module.prelude");
        let k_public = names.of("Lean.Parser.Module.public");
        let k_meta = names.of("Lean.Parser.Module.meta");
        let k_all = names.of("Lean.Parser.Module.all");
        let k_import = names.of("Lean.Parser.Module.import");
        let k_header = names.of("Lean.Parser.Module.header");

        let kw = |g: &mut Graph, names: &mut Names, label: &str, kind: Name, text: &str, anon: bool| -> Pid {
            let s = sym(g, text);
            let n = g.add(P::Node(kind, s));
            let aq = mk_antiquot(g, names, label, kind, anon);
            g.add(P::WithAntiquot(aq, n, Antiquot::TakeLongest))
        };

        let module_tk = kw(&mut g, &mut names, "moduleTk", k_module_tk, "module", true);
        let prelude_p = kw(&mut g, &mut names, "prelude", k_prelude, "prelude", true);
        let public_p = kw(&mut g, &mut names, "public", k_public, "public", false);
        let meta_p = kw(&mut g, &mut names, "meta", k_meta, "meta", false);
        let all_p = kw(&mut g, &mut names, "all", k_all, "all", false);

        // `identWithPartialTrailingDot := ident >> optional (checkNoWsBefore >> "." >> checkNoWsBefore >> ident)`
        let no_ws = g.add(P::CheckNoWsBefore("no space before".into()));
        let dot = sym(&mut g, ".");
        let dot_seq = {
            let d1 = seq(&mut g, no_ws, dot);
            let d2 = seq(&mut g, d1, no_ws);
            seq(&mut g, d2, ident)
        };
        let opt_dot = opt(&mut g, &mut names, dot_seq);
        let ident_partial_dot = seq(&mut g, ident, opt_dot);

        // `import := atomic (optional public >> optional meta >> "import ") >> optional all >> identWithPartialTrailingDot`
        let opt_pub = opt(&mut g, &mut names, public_p);
        let opt_meta = opt(&mut g, &mut names, meta_p);
        let import_sym = sym(&mut g, "import");
        let import_prefix = {
            let p1 = seq(&mut g, opt_pub, opt_meta);
            let p2 = seq(&mut g, p1, import_sym);
            g.add(P::Atomic(p2))
        };
        let opt_all = opt(&mut g, &mut names, all_p);
        let import_body = {
            let b1 = seq(&mut g, import_prefix, opt_all);
            seq(&mut g, b1, ident_partial_dot)
        };
        let import_node = g.add(P::Node(k_import, import_body));
        let import_aq = mk_antiquot(&mut g, &mut names, "import", k_import, true);
        let import_p = g.add(P::WithAntiquot(import_aq, import_node, Antiquot::TakeLongest));

        // `header := optional moduleTk >> optional prelude >> many import`
        let opt_mod = opt(&mut g, &mut names, module_tk);
        let opt_pre = opt(&mut g, &mut names, prelude_p);
        let many_imp = many(&mut g, &mut names, import_p);
        let header_body = {
            let h1 = seq(&mut g, opt_mod, opt_pre);
            seq(&mut g, h1, many_imp)
        };
        let header = g.add(P::Node(k_header, header_body));

        let mut tokens = TokenTable::default();
        for &tk in HEADER_BUILTIN_TOKENS {
            tokens.insert(tk);
        }
        let scope = Arc::new(Scope {
            tokens,
            cats: Default::default(),
            scoped: Default::default(),
            deferred_scoped: Default::default(),
            active: Default::default(),
            kinds: Default::default(),
        });
        Self { g, k, scope, header, antiquot_expr, names }
    }
}

thread_local! {
    static RAW_HEADER_GRAMMAR: std::cell::RefCell<RawHeaderGrammar> =
        std::cell::RefCell::new(RawHeaderGrammar::new());
}

/// Extract `(is_module, imports)` or diagnostics from a parsed `Lean.Parser.Module.header` tree
/// (`Lean/Parser/Module.lean:67–115`, `Lean/Elab/Import.lean:29–42,162`).
fn finish_raw_header(
    names: &mut Names,
    stx: &Stx,
    mut errors: Vec<(u32, Option<u32>, String)>,
) -> Result<(bool, Vec<crate::build::plan::Import>), Vec<(usize, Option<usize>, String)>> {
    collect_header_modifier_errors(names, stx, &mut errors);
    if !errors.is_empty() {
        return Err(errors.into_iter().map(|(p, end, m)| (p as usize, end.map(|x| x as usize), m)).collect());
    }
    let k_import = names.of("Lean.Parser.Module.import");
    let k_public = names.of("Lean.Parser.Module.public");
    let k_meta = names.of("Lean.Parser.Module.meta");
    let k_all = names.of("Lean.Parser.Module.all");
    let header_start = stx.head_info().and_then(Info::pos).unwrap_or(0) as usize;
    let is_module = header_is_module(stx);
    let a = stx.args();
    let prelude = a.get(1).is_some_and(|p| !p.args().is_empty());
    let mut imports = Vec::new();
    if !prelude {
        for is_meta in [false, true] {
            imports.push(crate::build::plan::Import {
                module: "Init".into(),
                import_all: false,
                is_exported: true,
                is_meta,
            });
        }
    }
    let opt_kind_present = |node: Option<&Stx>, expected: Name| -> Result<bool, ()> {
        let Some(n) = node else { return Err(()) };
        let args = n.args();
        if args.is_empty() {
            Ok(false)
        } else if args.len() == 1 && args[0].node_kind() == Some(expected) {
            Ok(true)
        } else {
            Err(())
        }
    };
    let anon_err = || vec![(header_start, None, "import failed, trying to import module with anonymous name".into())];
    for imp in a.get(2).map(Stx::args).unwrap_or_default() {
        if imp.node_kind() != Some(k_import) {
            return Err(anon_err());
        }
        let ia = imp.args();
        let (Ok(has_pub), Ok(has_meta), Ok(has_all)) = (
            opt_kind_present(ia.first(), k_public),
            opt_kind_present(ia.get(1), k_meta),
            opt_kind_present(ia.get(3), k_all),
        ) else {
            return Err(anon_err());
        };
        let Some(Stx::Ident(_, _, m, _)) = ia.get(4) else {
            return Err(anon_err());
        };
        if m.is_anon() {
            return Err(anon_err());
        }
        imports.push(crate::build::plan::Import {
            module: format_plan_module_name(names, *m),
            import_all: has_all,
            is_exported: !is_module || has_pub,
            is_meta: has_meta,
        });
    }
    Ok((is_module, imports))
}

/// Parse a raw Lean file header using the full export-backed builtin `Parsers` graph (`ps.header`,
/// `ps.header_tokens`, `ps.builtin`, `ps.antiquot_expr`), giving exact `termParser` semantics for
/// nested antiquotations `$(...)` (`Lean/Parser/Basic.lean:1813`).
pub fn parse_raw_header_with_parsers(
    source: &str,
    ps: &Parsers,
    rt: &mut dyn Interp,
) -> Result<(bool, Vec<crate::build::plan::Import>), Vec<(usize, Option<usize>, String)>> {
    let src_rc: Arc<str> = source.into();
    let lines = line_starts(source);
    let scope = Arc::new(Scope { tokens: ps.header_tokens.clone(), ..ps.builtin.clone() });
    let c = Parsers::ctx(scope);
    let mut e = Engine::new(&ps.g, rt, &ps.k, &src_rc, &lines, ps.antiquot_expr);
    let mut s = St::new(source.len(), 0);
    let mut errors = Vec::new();
    e.whitespace(&c, &mut s);
    if !s.has_error() {
        e.run(ps.header, &c, &mut s);
    }
    for (pos, trailing, err) in s.recovered.drain(..) {
        errors.push(err.report(pos, trailing));
    }
    if let Some(err) = s.err.as_ref() {
        errors.push(err.report(s.pos, s.last_trailing()));
    }
    let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
    finish_raw_header(rt.names_mut(), &stx, errors)
}

/// Parse a Lean file header using the standalone fast grammar, delegating to `parse_with_builtin`
/// only when a nested antiquotation `$(` appears in the header region so arbitrary builtin terms
/// inside `$(...)` run against the real builtin `termParser` graph.
pub fn parse_raw_header_or_builtin(
    source: &str,
    parse_with_builtin: impl FnOnce(&str) -> Option<Result<(bool, Vec<crate::build::plan::Import>), Vec<(usize, Option<usize>, String)>>>,
) -> Result<(bool, Vec<crate::build::plan::Import>), Vec<(usize, Option<usize>, String)>> {
    let (res, saw_nested_antiquot) = RAW_HEADER_GRAMMAR.with(|cell| {
        let RawHeaderGrammar { g, k, scope, header, antiquot_expr, names } = &mut *cell.borrow_mut();
        let src_rc: Arc<str> = source.into();
        let lines = line_starts(source);
        let c = Parsers::ctx(scope.clone());
        let mut rt = NullInterp { names, saw_nested_antiquot: false };
        let mut e = Engine::new(g, &mut rt, k, &src_rc, &lines, *antiquot_expr);
        let mut s = St::new(source.len(), 0);
        let mut errors = Vec::new();
        e.whitespace(&c, &mut s);
        if !s.has_error() {
            e.run(*header, &c, &mut s);
        }
        for (pos, trailing, err) in s.recovered.drain(..) {
            errors.push(err.report(pos, trailing));
        }
        if let Some(err) = s.err.as_ref() {
            errors.push(err.report(s.pos, s.last_trailing()));
        }
        let stx = if s.size() == 0 { Stx::Missing } else { s.back() };
        let saw_nested = rt.saw_nested_antiquot;
        (finish_raw_header(rt.names, &stx, errors), saw_nested)
    });
    if saw_nested_antiquot
        && let Some(builtin_res) = parse_with_builtin(source)
    {
        return builtin_res;
    }
    res
}

/// Parse a Lean file header with Lean's full `Parser.parseHeader` grammar and error reporting
/// (`Lean/Parser/Module.lean:67–115`), returning `(is_module, imports)` on success or all
/// `(start_byte, end_byte_opt, message)` diagnostics on error. Expects LF-normalized input
/// (`crlf_to_lf`).
pub fn parse_raw_header(
    source: &str,
) -> Result<(bool, Vec<crate::build::plan::Import>), Vec<(usize, Option<usize>, String)>> {
    parse_raw_header_or_builtin(source, |_| None)
}

#[cfg(test)]
mod raw_header_tests {
    use super::{LeanFileMap, parse_raw_header, strip_hash_lang};

    type ImpRow = (String, bool, bool, bool);

    fn fmt(src: &str, include_end: bool) -> Result<(bool, Vec<ImpRow>), Vec<String>> {
        let fmap = LeanFileMap::new(src);
        match parse_raw_header(src) {
            Ok((is_mod, imps)) => Ok((
                is_mod,
                imps.into_iter().map(|i| (i.module, i.import_all, i.is_exported, i.is_meta)).collect(),
            )),
            Err(errs) => Err(errs
                .into_iter()
                .map(|(p, end, m)| {
                    let (l, c) = fmap.to_position(p);
                    let end_s = match (include_end, end) {
                        (true, Some(ep)) => {
                            let (el, ec) = fmap.to_position(ep);
                            format!("-{el}:{ec}")
                        }
                        _ => String::new(),
                    };
                    format!("{l}:{c}{end_s}: error: {m}")
                })
                .collect()),
        }
    }

    fn imp(module: &str, import_all: bool, is_exported: bool, is_meta: bool) -> ImpRow {
        (module.into(), import_all, is_exported, is_meta)
    }

    #[test]
    fn raw_header_errors_match_stock_lean() {
        assert_eq!(fmt("import 1\n", false).unwrap_err(), ["1:6: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("import 1\n", true).unwrap_err(), ["1:6-1:8: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("  import   1\n", false).unwrap_err(), ["1:8: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("public import Init\n", false).unwrap_err(), ["1:0: error: cannot use `public import` without `module`"]);
        assert_eq!(fmt("public import Init\n", true).unwrap_err(), ["1:0-1:6: error: cannot use `public import` without `module`"]);
        assert_eq!(fmt("meta import Init\n", false).unwrap_err(), ["1:0: error: cannot use `meta import` without `module`"]);
        assert_eq!(fmt("import all Init\n", false).unwrap_err(), ["1:7: error: cannot use `import all` without `module`"]);
        assert_eq!(
            fmt("public meta import all Init\n", false).unwrap_err(),
            [
                "1:0: error: cannot use `public import` without `module`",
                "1:7: error: cannot use `meta import` without `module`",
                "1:19: error: cannot use `import all` without `module`",
            ]
        );
        assert_eq!(
            fmt("module\npublic import all Init\n", false).unwrap_err(),
            ["2:14: error: cannot use `all` with `public import`; consider using separate `public import Init` and `import all Init` directives in order to import public data into the public scope and private data into the private scope."]
        );
        assert_eq!(
            fmt("module\npublic meta import all A.B\n", false).unwrap_err(),
            ["2:19: error: cannot use `all` with `public import`; consider using separate `public import A.B` and `import all A.B` directives in order to import public data into the public scope and private data into the private scope."]
        );
        assert_eq!(
            fmt("module\npublic import all «#foo»\n", false).unwrap_err(),
            ["2:14: error: cannot use `all` with `public import`; consider using separate `public import #foo` and `import all #foo` directives in order to import public data into the public scope and private data into the private scope."]
        );
        assert_eq!(fmt("import A.«β", false).unwrap_err(), ["1:10: error: unterminated identifier escape"]);
        assert_eq!(fmt("import A.«β", true).unwrap_err(), ["1:10: error: unterminated identifier escape"]);
        assert_eq!(fmt("import α.«β", false).unwrap_err(), ["1:10: error: unterminated identifier escape"]);
        assert_eq!(fmt("import", false).unwrap_err(), ["1:6: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import ", false).unwrap_err(), ["1:7: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import\n", false).unwrap_err(), ["2:0: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import A.\n", false).unwrap_err(), ["2:0: error: expected no space before"]);
        assert_eq!(fmt("import A.", false).unwrap_err(), ["1:9: error: unexpected end of input; expected identifier"]);
        assert_eq!(fmt("import A. B\n", false).unwrap_err(), ["1:10: error: expected no space before"]);
        assert_eq!(fmt("import A.1\n", false).unwrap_err(), ["1:9: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("import α.1\n", false).unwrap_err(), ["1:9: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("/- unterminated\nimport Init\n", false).unwrap_err(), ["3:0: error: unterminated comment"]);
        assert_eq!(fmt("import 'a", false).unwrap_err(), ["1:1: error: missing end of character literal"]);
        assert_eq!(fmt("/-", false).unwrap_err(), ["1:1: error: unterminated comment"]);
        assert_eq!(fmt("/- x-", false).unwrap_err(), ["1:4: error: unterminated comment"]);
        assert_eq!(fmt("/- x/", false).unwrap_err(), ["1:4: error: unterminated comment"]);
        assert_eq!(
            fmt("public import Init\nimport 1\n", false).unwrap_err(),
            [
                "2:6: error: unexpected token; expected identifier",
                "1:0: error: cannot use `public import` without `module`",
            ]
        );
        assert_eq!(
            fmt("public import 1\n", false).unwrap_err(),
            ["1:13: error: unexpected token; expected identifier"]
        );
        assert_eq!(
            fmt("public import A.\n", false).unwrap_err(),
            ["2:0: error: expected no space before"]
        );
        assert_eq!(
            fmt("module\nimport all public Init\n", true).unwrap_err(),
            ["2:10-2:17: error: unexpected token 'public'; expected identifier"]
        );
        assert_eq!(fmt("import def\n", false).unwrap_err(), ["1:6: error: unexpected token 'def'; expected identifier"]);
        assert_eq!(fmt("import #check\n", false).unwrap_err(), ["1:6: error: unexpected token '#check'; expected identifier"]);
        assert_eq!(fmt("import\tInit\n", false).unwrap_err(), ["1:6: error: tabs are not allowed; please configure your editor to expand them"]);
        assert_eq!(fmt("import\rInit\n", false).unwrap_err(), ["1:6: error: isolated carriage returns are not allowed"]);
        assert_eq!(fmt("import $x\n", false).unwrap_err(), ["1:0: error: import failed, trying to import module with anonymous name"]);
        assert_eq!(fmt("-- c\n  import $x\n", true).unwrap_err(), ["2:2: error: import failed, trying to import module with anonymous name"]);
        assert_eq!(fmt("import $_\n", false).unwrap_err(), ["1:0: error: import failed, trying to import module with anonymous name"]);
        assert_eq!(fmt("public import $x\n", false).unwrap_err(), ["1:0: error: cannot use `public import` without `module`"]);
        assert_eq!(fmt("import $[all]? Init\n", false).unwrap_err(), ["1:0: error: import failed, trying to import module with anonymous name"]);
        assert_eq!(fmt("import $[all]? 1\n", false).unwrap_err(), ["1:14: error: unexpected token; expected identifier"]);
        assert_eq!(fmt("import $\n", false).unwrap_err(), ["1:6: error: unexpected token '$'; expected identifier or no space before spliced term"]);
        assert_eq!(fmt("import $x:term\n", false).unwrap_err(), ["1:6: error: unexpected token '$'; expected 'ident' or identifier"]);
        // `#lang` prefix handling (form feed `\x0c` is NOT Lean whitespace).
        assert_eq!(strip_hash_lang("#lang lean4\nimport 1\n").unwrap(), "\nimport 1\n");
        assert_eq!(fmt(strip_hash_lang("#lang lean4\nimport 1\n").unwrap(), true).unwrap_err(), ["2:6-2:8: error: unexpected token; expected identifier"]);
        assert_eq!(strip_hash_lang("#lang foo\nimport 1\n").unwrap_err(), "unknown language 'foo'\n");
        assert_eq!(strip_hash_lang("#lang lean4\x0c\nimport 1\n").unwrap_err(), "unknown language 'lean4\x0c'\n");
        // Valid headers and all four `plan::Import` fields (including implicit non-meta + meta Init,
        // and distinct round-trippable spellings for `«#A.B»` vs `«#A».B`).
        let init_pair = vec![imp("Init", false, true, false), imp("Init", false, true, true)];
        assert_eq!(fmt("public def x := 1\n", false).unwrap(), (false, init_pair.clone()));
        assert_eq!(fmt("meta def x := 1\n", false).unwrap(), (false, init_pair.clone()));
        assert_eq!(
            fmt("import A.B..C\n", false).unwrap(),
            (false, vec![imp("Init", false, true, false), imp("Init", false, true, true), imp("A.B", false, true, false)])
        );
        assert_eq!(
            fmt("import «def»\n", false).unwrap(),
            (false, vec![imp("Init", false, true, false), imp("Init", false, true, true), imp("def", false, true, false)])
        );
        assert_eq!(
            fmt("prelude\nimport «#A.B»\nimport «#A».B\n", false).unwrap(),
            (false, vec![imp("«#A.B»", false, true, false), imp("«#A».B", false, true, false)])
        );
        assert_eq!(
            fmt("module\nprelude\npublic meta import Foo.«a.b»\nimport all Bar\n", false).unwrap(),
            (true, vec![imp("Foo.«a.b»", false, true, true), imp("Bar", true, false, false)])
        );
        assert_eq!(fmt("prelude\n", false).unwrap(), (false, vec![]));
    }

    #[test]
    fn header_builtin_tokens_match_export() {
        use std::collections::BTreeSet;
        let expected: BTreeSet<&str> = super::HEADER_BUILTIN_TOKENS.iter().copied().collect();
        assert_eq!(expected.len(), super::HEADER_BUILTIN_TOKENS.len(), "duplicate entries in HEADER_BUILTIN_TOKENS");
        for kw in ["module", "prelude", "public", "meta", "import", "all"] {
            assert!(expected.contains(kw), "missing header keyword {kw}");
        }
        let scratch = std::env::var_os("LEAP_SCRATCH")
            .map(std::path::PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| std::path::PathBuf::from(h).join("code/leap-scratch")));
        let Some(lean_dir) = scratch.map(|s| s.join("deps/lean")).filter(|d| crate::build::deps::DependencySet::is_complete(d)) else {
            return;
        };
        let set = crate::build::deps::DependencySet::load(&lean_dir);
        let snap = std::env::temp_dir().join(format!("leap-header-tokens-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&snap);
        let _lease = crate::build::driver::deps_snapshot(&set, &snap, &lean_dir).unwrap();
        let mut m = crate::load_with_artifacts(snap.to_str().unwrap(), &set.dir.join("artifacts"));
        let pexport = crate::parse::state::Export::load(
            set.dir.join(crate::build::deps::BUILTIN_PARSER).to_str().unwrap(),
            &mut m.st.names,
        );
        let mut tables = crate::parse::parsers::PlainStore {
            st: &mut m.st,
            env: &m.env,
            ns: &crate::parse::parsers::TopScope,
        };
        let mut src = crate::parse::parsers::Src::new(&mut tables, None);
        let ps = crate::parse::parsers::Parsers::new(&mut src, &pexport);
        let mut actual = BTreeSet::new();
        ps.header_tokens.for_each(|tk| {
            actual.insert(tk.to_owned());
        });
        let expected_owned: BTreeSet<String> = expected.into_iter().map(str::to_owned).collect();
        let missing: Vec<_> = actual.difference(&expected_owned).cloned().collect();
        let extra: Vec<_> = expected_owned.difference(&actual).cloned().collect();
        assert!(
            missing.is_empty() && extra.is_empty(),
            "HEADER_BUILTIN_TOKENS drifted from ps.header_tokens: missing={missing:?}, extra={extra:?}"
        );
        // Verify `parse_raw_header_or_builtin` dispatch: triggers the real builtin `termParser` graph
        // on nested antiquotations (including arbitrary leading `$` runs), and does NOT load it on
        // comments or body syntax containing `$(`.
        let mut preds = crate::parse::eval::Preds::new(Default::default());
        let mut check_dispatch = |input: &str, expect_builtin: bool, want_err: Option<&[&str]>| {
            let fmap = LeanFileMap::new(input);
            let mut called = false;
            let res = super::parse_raw_header_or_builtin(input, |text| {
                called = true;
                let mut rt = crate::parse::eval::Rt::new(&mut src, &ps.k, text.into(), &mut preds);
                Some(super::parse_raw_header_with_parsers(text, &ps, &mut rt))
            });
            assert_eq!(called, expect_builtin, "builtin dispatch mismatch for {input:?}");
            match want_err {
                Some(want) => {
                    let errs: Vec<String> = res
                        .unwrap_err()
                        .into_iter()
                        .map(|(p, _, msg)| {
                            let (l, c) = fmap.to_position(p);
                            format!("{l}:{c}: error: {msg}")
                        })
                        .collect();
                    assert_eq!(errs, want, "input: {input:?}");
                }
                None => assert!(res.is_ok(), "expected ok for {input:?}, got {res:?}"),
            }
        };
        check_dispatch("-- example $(foo)\nimport 1\n", false, Some(&["2:6: error: unexpected token; expected identifier"]));
        check_dispatch("import Init\ndef x := $(1)\n", false, None);
        check_dispatch("import $(x)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $(1)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $(f x)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $(Prop)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $(Type)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $(1.5)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $(fun x => x)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("import $((x))\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("public import $(Prop)\n", true, Some(&["1:0: error: cannot use `public import` without `module`"]));
        check_dispatch("public import $(1)\n", true, Some(&["1:0: error: cannot use `public import` without `module`"]));
        check_dispatch("import $$$$(Prop)\n", true, Some(&["1:0: error: import failed, trying to import module with anonymous name"]));
        check_dispatch("public import $$$$(fun x => x)\n", true, Some(&["1:0: error: cannot use `public import` without `module`"]));
        check_dispatch("import $(1 + 2)\n", true, Some(&["1:6: error: unexpected token '$'; expected ')' or identifier"]));
        check_dispatch("import $(\n", true, Some(&["1:6: error: unexpected token '$'; expected identifier"]));
        check_dispatch("import $(+\n", true, Some(&["1:6: error: unexpected token '$'; expected identifier or term"]));
        let _ = std::fs::remove_dir_all(&snap);
    }
}
