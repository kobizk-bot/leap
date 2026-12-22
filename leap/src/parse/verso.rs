//! Native port of Lean 4.37's Verso documentation-comment parser (`Lean.Parser.Command.versoCommentBodyFn`
//! and `Lean.Doc.Parser.documentFn` in `Lean/DocString/Parser.lean`).
//!
//! Invoked directly from [`super::engine::Engine`] for `Lean.Parser.Command.versoCommentBody`. Every
//! construct, indentation rule, source-info span, and error/recovery condition follows Lean 4.37's
//! `Lean/DocString/Parser.lean`. The single construct that delegates back to Lean's term grammar —
//! a `%%%` metadata block (`metadataBlockFn`) — signals `need_lean_fallback` so the caller runs the
//! stock Lean parser on that comment.
#![forbid(unsafe_code)]

use super::chars::{ID_BEGIN_ESCAPE, is_id_first, is_whitespace};
use super::engine::{Ctx, Engine, Kinds, St};
use super::lex::{IdentParts, Kind, Lexer};
use super::stx::{Info, Stx};
use super::tokens::TokenTable;
use crate::name::{Name, Names, Part};
use std::cell::OnceCell;
use std::rc::Rc;

/// Interned syntax node kinds produced by `Lean.Parser.Command.versoCommentBody` and `Lean.Doc.Parser`.
#[derive(Clone, Copy)]
pub struct VersoKinds {
    pub verso_comment_body: Name,
    pub parse_failure: Name,
    pub document: Name,
    pub verso_text: Name,
    pub verso_ref: Name,
    pub verso_link_url: Name,
    pub verso_link_ref_url: Name,
    pub verso_image_alt: Name,
    pub verso_code: Name,
    pub verso_code_line: Name,
    pub verso_code_block: Name,
    pub header_marker: Name,
    pub list_marker: Name,
    pub emph_delimiter: Name,
    pub bold_delimiter: Name,
    pub code_delimiter: Name,
    pub code_block_fence: Name,
    pub directive_delimiter: Name,
    pub inline_math_marker: Name,
    pub display_math_marker: Name,
    pub arg_val_str: Name,
    pub arg_val_ident: Name,
    pub arg_val_num: Name,
    pub arg_anon: Name,
    pub arg_named: Name,
    pub arg_named_no_paren: Name,
    pub arg_flag_on: Name,
    pub arg_flag_off: Name,
    pub link_target_url: Name,
    pub link_target_ref: Name,
    pub inline_text: Name,
    pub inline_emph: Name,
    pub inline_bold: Name,
    pub inline_code: Name,
    pub inline_math: Name,
    pub display_math: Name,
    pub inline_link: Name,
    pub inline_image: Name,
    pub inline_footnote: Name,
    pub inline_linebreak: Name,
    pub inline_role: Name,
    pub list_item: Name,
    pub desc_item: Name,
    pub block_para: Name,
    pub block_ul: Name,
    pub block_ol: Name,
    pub block_dl: Name,
    pub block_blockquote: Name,
    pub block_codeblock: Name,
    pub block_directive: Name,
    pub block_header: Name,
    pub block_link_ref: Name,
    pub block_footnote_ref: Name,
    pub block_command: Name,
}

impl VersoKinds {
    pub fn new(n: &mut Names) -> Self {
        let lean = n.str(Name::ANON, "Lean");
        let lparser = n.str(lean, "Parser");
        let cmd = n.str(lparser, "Command");
        let doc = n.str(lean, "Doc");
        let p = n.str(doc, "Parser");
        let arg_val = n.str(p, "ArgVal");
        let arg = n.str(p, "Arg");
        let link_target = n.str(p, "LinkTarget");
        let inline = n.str(p, "Inline");
        let list_item = n.str(p, "ListItem");
        let desc_item = n.str(p, "DescItem");
        let block = n.str(p, "Block");
        Self {
            verso_comment_body: n.str(cmd, "versoCommentBody"),
            parse_failure: n.str(p, "parseFailure"),
            document: n.str(p, "document"),
            verso_text: n.str(p, "versoText"),
            verso_ref: n.str(p, "versoRef"),
            verso_link_url: n.str(p, "versoLinkUrl"),
            verso_link_ref_url: n.str(p, "versoLinkRefUrl"),
            verso_image_alt: n.str(p, "versoImageAlt"),
            verso_code: n.str(p, "versoCode"),
            verso_code_line: n.str(p, "versoCodeLine"),
            verso_code_block: n.str(p, "versoCodeBlock"),
            header_marker: n.str(p, "headerMarker"),
            list_marker: n.str(p, "listMarker"),
            emph_delimiter: n.str(p, "emphDelimiter"),
            bold_delimiter: n.str(p, "boldDelimiter"),
            code_delimiter: n.str(p, "codeDelimiter"),
            code_block_fence: n.str(p, "codeBlockFence"),
            directive_delimiter: n.str(p, "directiveDelimiter"),
            inline_math_marker: n.str(p, "inlineMathMarker"),
            display_math_marker: n.str(p, "displayMathMarker"),
            arg_val_str: n.str(arg_val, "str"),
            arg_val_ident: n.str(arg_val, "ident"),
            arg_val_num: n.str(arg_val, "num"),
            arg_anon: n.str(arg, "anon"),
            arg_named: n.str(arg, "named"),
            arg_named_no_paren: n.str(arg, "named_no_paren"),
            arg_flag_on: n.str(arg, "flag_on"),
            arg_flag_off: n.str(arg, "flag_off"),
            link_target_url: n.str(link_target, "url"),
            link_target_ref: n.str(link_target, "ref"),
            inline_text: n.str(inline, "text"),
            inline_emph: n.str(inline, "emph"),
            inline_bold: n.str(inline, "bold"),
            inline_code: n.str(inline, "code"),
            inline_math: n.str(inline, "inline_math"),
            display_math: n.str(inline, "display_math"),
            inline_link: n.str(inline, "link"),
            inline_image: n.str(inline, "image"),
            inline_footnote: n.str(inline, "footnote"),
            inline_linebreak: n.str(inline, "linebreak"),
            inline_role: n.str(inline, "role"),
            list_item: n.str(list_item, "item"),
            desc_item: n.str(desc_item, "item"),
            block_para: n.str(block, "para"),
            block_ul: n.str(block, "ul"),
            block_ol: n.str(block, "ol"),
            block_dl: n.str(block, "dl"),
            block_blockquote: n.str(block, "blockquote"),
            block_codeblock: n.str(block, "codeblock"),
            block_directive: n.str(block, "directive"),
            block_header: n.str(block, "header"),
            block_link_ref: n.str(block, "link_ref"),
            block_footnote_ref: n.str(block, "footnote_ref"),
            block_command: n.str(block, "command"),
        }
    }
}

/// Fast check for `Lean.Parser.Command.versoCommentBody` without mutating `Names`.
pub(super) fn is_verso_comment_body(
    names: &Names,
    decl: Name,
    cache: Option<&OnceCell<VersoKinds>>,
) -> bool {
    if let Some(vk) = cache.and_then(|c| c.get()) {
        return decl == vk.verso_comment_body;
    }
    if (decl.0 as usize) >= names.len() {
        return false;
    }
    let eq_str = |n: Name, expected: &str| match names.part(n) {
        Part::Str(s) => names.sym_str(s) == expected,
        Part::Num(_) => false,
    };
    if !eq_str(decl, "versoCommentBody") {
        return false;
    }
    let p1 = names.prefix(decl);
    if !eq_str(p1, "Command") {
        return false;
    }
    let p2 = names.prefix(p1);
    if !eq_str(p2, "Parser") {
        return false;
    }
    let p3 = names.prefix(p2);
    eq_str(p3, "Lean") && names.prefix(p3).is_anon()
}

/// Entry point called by `Engine::run` for `PView::Lean(_, verso_comment_body, _)`.
///
/// Returns `true` when handled natively; returns `false` (leaving `s` untouched) when the comment
/// requires Lean's `versoCommentBodyFn` (a `%%%` metadata block or a missing opening token).
pub(super) fn run_verso_comment_body(e: &mut Engine<'_>, c: &Ctx, s: &mut St) -> bool {
    let vk = match e.verso_k {
        Some(cell) => *cell.get_or_init(|| VersoKinds::new(e.rt.names_mut())),
        None => VersoKinds::new(e.rt.names_mut()),
    };
    run_verso_comment_body_with(e.src, e.lines, e.k, vk, e.rt.names_mut(), &c.scope.tokens, s)
}

/// Core native implementation of `Lean.Parser.Command.versoCommentBodyFn`.
pub(crate) fn run_verso_comment_body_with(
    src: &str,
    lines: &[u32],
    k: &Kinds,
    vk: VersoKinds,
    names: &mut Names,
    tokens: &TokenTable,
    s: &mut St,
) -> bool {
    let open_pos = if s.size() == 0 { None } else { stx_get_pos(s.stack.last().unwrap()) };
    let Some(open_pos) = open_pos else {
        return false;
    };

    let ini_outer_sz = s.size();
    let start_pos = s.pos;
    let lx = Lexer::new(src, tokens);
    let Ok(comment_end) = lx.finish_comment_block(start_pos as usize, 1) else {
        // Defer unterminated doc comments (including trailing lone `-` or `/` at EOF) to Lean's
        // `versoCommentBodyFn` so `finishCommentBlock` produces exact error positions and messages.
        return false;
    };

    // `endPos := c.prev (c.prev commentEndPos)` (clamped to input end).
    let end_pos = prev_char(src, prev_char(src, comment_end)).min(src.len()) as u32;
    let ini_sz = s.size();
    let block_ctxt = BlockCtxt::for_doc_string(src, lines, open_pos, start_pos, end_pos);

    let (need_fallback, failed, doc_end_pos) = {
        let mut vp = VersoParser {
            src,
            lines,
            end: end_pos,
            k,
            vk,
            names,
            stack: &mut s.stack,
            drop: s.drop,
            pos: start_pos,
            has_err: false,
            saved_pos: None,
            recovered: Vec::new(),
            need_lean_fallback: false,
            tokens,
            ident_parts: IdentParts::new(),
        };
        vp.document(block_ctxt);
        let failed = vp.has_err || !vp.recovered.is_empty() || vp.pos < vp.end;
        (vp.need_lean_fallback, failed, vp.pos)
    };

    if need_fallback {
        s.stack.truncate(s.drop + ini_outer_sz);
        s.pos = start_pos;
        s.err = None;
        return false;
    }

    if failed {
        s.stack.truncate(s.drop + ini_sz);
        s.pos = end_pos;
        s.err = None;
        let info = Info::Orig { lead: start_pos, pos: start_pos, trail: end_pos, end: end_pos };
        let atom = Stx::Atom(info, src[start_pos as usize..end_pos as usize].into());
        s.stack.push(Stx::Node(Info::None, vk.parse_failure, Rc::from([atom])));
    } else {
        s.pos = doc_end_pos;
    }

    // `docCommentCloseFn`: `"-/"` atom followed by standard Lean whitespace.
    let closer_pos = s.pos as usize;
    let stop_pos = (closer_pos + 2).min(src.len());
    let Ok(after_ws) = lx.whitespace(stop_pos) else {
        // Defer trailing whitespace errors (e.g. an unclosed block comment after `-/`) to Lean.
        s.stack.truncate(s.drop + ini_outer_sz);
        s.pos = start_pos;
        s.err = None;
        return false;
    };
    let close_info = Info::Orig {
        lead: closer_pos as u32,
        pos: closer_pos as u32,
        end: stop_pos as u32,
        trail: after_ws as u32,
    };
    s.pos = after_ws as u32;
    s.stack.push(Stx::Atom(close_info, "-/".into()));

    s.mk_node(vk.verso_comment_body, ini_outer_sz);
    true
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OrderedListType {
    NumDot,
    ParenAfter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnorderedListType {
    Asterisk,
    Dash,
    Plus,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ListStyle {
    Ordered(OrderedListType),
    Unordered(UnorderedListType),
}

#[derive(Clone, Copy, Debug)]
enum TailWs {
    Skip,
    EatSpaces,
    BlockTailWs(bool),
    EatSpacesThenBlockTailWs(bool),
    EatSpacesOptNlIndent(usize),
    EatSpacesOptNlLineTail,
}

impl TailWs {
    fn with_leading_spaces(self) -> Self {
        match self {
            TailWs::Skip | TailWs::EatSpaces => TailWs::EatSpaces,
            TailWs::BlockTailWs(b) | TailWs::EatSpacesThenBlockTailWs(b) => {
                TailWs::EatSpacesThenBlockTailWs(b)
            }
            TailWs::EatSpacesOptNlIndent(col) => TailWs::EatSpacesOptNlIndent(col),
            TailWs::EatSpacesOptNlLineTail => TailWs::EatSpacesOptNlLineTail,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Closes {
    None,
    Brace,
    Paren,
    ParenOrBrace,
}

impl Closes {
    fn matches(self, ch: char) -> bool {
        match self {
            Closes::None => false,
            Closes::Brace => ch == '}',
            Closes::Paren => ch == ')',
            Closes::ParenOrBrace => ch == ')' || ch == '}',
        }
    }

    fn with_paren(self) -> Self {
        match self {
            Closes::None | Closes::Paren => Closes::Paren,
            Closes::Brace | Closes::ParenOrBrace => Closes::ParenOrBrace,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct InlineCtxt {
    allow_newlines: bool,
    bold_depth: Option<usize>,
    emph_depth: Option<usize>,
    in_link: bool,
    tail: TailWs,
    base_column: usize,
}

impl InlineCtxt {
    fn with_base(base_column: usize) -> Self {
        Self {
            allow_newlines: true,
            bold_depth: None,
            emph_depth: None,
            in_link: false,
            tail: TailWs::Skip,
            base_column,
        }
    }

    fn inner(self) -> Self {
        Self { tail: TailWs::Skip, ..self }
    }
}

#[derive(Clone, Copy, Debug)]
struct BlockCtxt {
    record_trailing: bool,
    max_directive: Option<usize>,
    /// 0-based line, 0-based Unicode column (Lean's default `⟨1, 0⟩` is `(0, 0)`).
    doc_start_pos: (usize, usize),
    base_column: usize,
}

impl BlockCtxt {
    fn for_doc_string(
        src: &str,
        lines: &[u32],
        open_pos: u32,
        start_pos: u32,
        end_pos: u32,
    ) -> Self {
        let open_col = position_of(src, lines, open_pos).1;
        let close_col = position_of(src, lines, end_pos).1;
        let delim_col = open_col.min(close_col);
        let base_column = match min_content_indent(src, start_pos, end_pos) {
            Some(content_col) => delim_col.min(content_col),
            None => delim_col,
        };
        let (_, start_col) = position_of(src, lines, start_pos);
        let doc_start_pos = if start_col <= base_column {
            (0, 0)
        } else {
            let mut pos = start_pos as usize;
            let bytes = src.as_bytes();
            while pos < bytes.len() && bytes[pos] == b' ' {
                pos += 1;
            }
            position_of(src, lines, pos as u32)
        };
        Self {
            record_trailing: false,
            max_directive: None,
            doc_start_pos,
            base_column,
        }
    }
}

/// `Lean.Doc.Parser.minContentIndent?`.
fn min_content_indent(src: &str, start_pos: u32, end_pos: u32) -> Option<usize> {
    let end = (end_pos as usize).min(src.len());
    let start = (start_pos as usize).min(src.len());
    if start >= end {
        return None;
    }
    let slice = &src[start..end];
    let mut result: Option<usize> = None;
    let mut this_line_col: usize = 0;
    let mut after_newline = false;
    for ch in slice.chars() {
        if ch == '\n' {
            after_newline = true;
            this_line_col = 0;
        } else if after_newline && ch != ' ' {
            result = Some(match result {
                Some(col) => col.min(this_line_col),
                None => this_line_col,
            });
            after_newline = false;
        } else {
            this_line_col += 1;
        }
    }
    result
}

/// 0-based line and 0-based Unicode-scalar column (matching `FileMap.toPosition` minus 1 on line).
fn position_of(src: &str, lines: &[u32], pos: u32) -> (usize, usize) {
    let i = (pos as usize).min(src.len());
    let line = lines.partition_point(|&s| (s as usize) <= i).saturating_sub(1);
    let line_start = lines[line] as usize;
    let seg = &src[line_start..i];
    let col = if seg.is_ascii() { seg.len() } else { seg.chars().count() };
    (line, col)
}

fn prev_char(src: &str, mut pos: usize) -> usize {
    if pos == 0 {
        return 0;
    }
    pos -= 1;
    while pos > 0 && !src.is_char_boundary(pos) {
        pos -= 1;
    }
    pos
}

fn stx_get_pos(stx: &Stx) -> Option<u32> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(Info::Orig { pos, .. } | Info::Synth { pos, .. }, _)
        | Stx::Ident(Info::Orig { pos, .. } | Info::Synth { pos, .. }, ..) => Some(*pos),
        Stx::Atom(Info::None, _) | Stx::Ident(Info::None, ..) => None,
        Stx::Node(Info::Orig { pos, .. } | Info::Synth { pos, .. }, _, _) => Some(*pos),
        Stx::Node(Info::None, _, args) => args.iter().find_map(stx_get_pos),
    }
}

fn stx_get_tail_info(stx: &Stx) -> Info {
    match stx {
        Stx::Missing => Info::None,
        Stx::Atom(i, _) | Stx::Ident(i, ..) => *i,
        Stx::Node(i, _, args) => {
            for a in args.iter().rev() {
                let t = stx_get_tail_info(a);
                if !matches!(t, Info::None) {
                    return t;
                }
            }
            *i
        }
    }
}

fn stx_get_head_pos(stx: &Stx) -> Option<u32> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(Info::Orig { pos, .. }, _) | Stx::Ident(Info::Orig { pos, .. }, ..) => Some(*pos),
        Stx::Atom(_, _) | Stx::Ident(_, ..) => None,
        Stx::Node(_, _, args) => args.iter().find_map(stx_get_head_pos),
    }
}

fn stx_get_tail_end(stx: &Stx) -> Option<u32> {
    match stx {
        Stx::Missing => None,
        Stx::Atom(Info::Orig { end, .. }, _) | Stx::Ident(Info::Orig { end, .. }, ..) => Some(*end),
        Stx::Atom(_, _) | Stx::Ident(_, ..) => None,
        Stx::Node(_, _, args) => args.iter().rev().find_map(stx_get_tail_end),
    }
}

/// `Lean.Doc.Parser.extendLastTrailing`: extend the trailing end offset of the last original token.
fn extend_last_trailing(stop_pos: u32, stx: &mut Stx) -> bool {
    match stx {
        Stx::Node(_, _, args) => {
            if args.is_empty() {
                return false;
            }
            let slice = Rc::make_mut(args);
            for a in slice.iter_mut().rev() {
                if extend_last_trailing(stop_pos, a) {
                    return true;
                }
            }
            false
        }
        Stx::Atom(Info::Orig { trail, .. }, _) | Stx::Ident(Info::Orig { trail, .. }, ..) => {
            *trail = stop_pos;
            true
        }
        _ => false,
    }
}

/// `Lean.Doc.Parser.setStartLeading`: set `lead = start_pos` on the first original token in `stx`.
fn set_start_leading(start_pos: u32, stx: &mut Stx) -> bool {
    match stx {
        Stx::Node(_, _, args) => {
            if args.is_empty() {
                return false;
            }
            let slice = Rc::make_mut(args);
            for a in slice.iter_mut() {
                if set_start_leading(start_pos, a) {
                    return true;
                }
            }
            false
        }
        Stx::Atom(Info::Orig { lead, .. }, _) | Stx::Ident(Info::Orig { lead, .. }, ..) => {
            *lead = start_pos;
            true
        }
        _ => false,
    }
}

fn is_ref_name_char(ch: char) -> bool {
    !matches!(ch, '[' | ']' | '^' | '\\' | '\n' | '\t')
}

fn verso_code_boundary_spaces(text: &str) -> bool {
    let b = text.as_bytes();
    b.first() == Some(&b' ') && b.last() == Some(&b' ') && b.iter().any(|&c| c != b' ')
}

struct VersoParser<'a> {
    src: &'a str,
    lines: &'a [u32],
    end: u32,
    k: &'a Kinds,
    vk: VersoKinds,
    names: &'a mut Names,
    stack: &'a mut Vec<Stx>,
    drop: usize,
    pos: u32,
    has_err: bool,
    saved_pos: Option<u32>,
    /// Error positions of recovered errors (tracks non-emptiness, count, atomic rollback, and
    /// `earlyStopErrorFn` dedup without allocating error strings).
    recovered: Vec<u32>,
    need_lean_fallback: bool,
    tokens: &'a TokenTable,
    ident_parts: IdentParts,
}

impl<'a> VersoParser<'a> {
    #[inline]
    fn at_end(&self, pos: u32) -> bool {
        pos >= self.end
    }

    #[inline]
    fn get_char(&self, pos: u32) -> char {
        let b = self.src.as_bytes()[pos as usize];
        if b < 0x80 {
            b as char
        } else {
            self.src[pos as usize..].chars().next().unwrap()
        }
    }

    #[inline]
    fn next_pos(&self, pos: u32) -> u32 {
        let b = self.src.as_bytes()[pos as usize];
        if b < 0x80 {
            pos + 1
        } else {
            pos + self.src[pos as usize..].chars().next().unwrap().len_utf8() as u32
        }
    }

    #[inline]
    fn prev_pos(&self, pos: u32) -> u32 {
        prev_char(self.src, pos as usize) as u32
    }

    #[inline]
    fn position(&self, pos: u32) -> (usize, usize) {
        position_of(self.src, self.lines, pos)
    }

    #[inline]
    fn current_column(&self) -> usize {
        self.position(self.pos).1
    }

    #[inline]
    fn stack_size(&self) -> usize {
        self.stack.len() - self.drop
    }

    #[inline]
    fn shrink_stack(&mut self, n: usize) {
        self.stack.truncate(self.drop + n);
    }

    #[inline]
    fn restore(&mut self, sz: usize, pos: u32) {
        self.shrink_stack(sz);
        self.pos = pos;
        self.has_err = false;
    }

    #[inline]
    fn push(&mut self, stx: Stx) {
        self.stack.push(stx);
    }

    #[inline]
    fn pop(&mut self) -> Option<Stx> {
        if self.stack_size() > 0 { self.stack.pop() } else { None }
    }

    #[inline]
    fn stack_get(&self, i: usize) -> &Stx {
        &self.stack[self.drop + i]
    }

    fn mk_node(&mut self, kind: Name, ini_sz: usize) {
        if self.has_err && self.stack_size() == ini_sz {
            self.push(Stx::Missing);
        } else {
            let start = self.drop + ini_sz;
            let args: Rc<[Stx]> = self.stack.drain(start..).collect();
            self.stack.push(Stx::Node(Info::None, kind, args));
        }
    }

    #[inline]
    fn node<F: FnOnce(&mut Self)>(&mut self, kind: Name, f: F) {
        let ini_sz = self.stack_size();
        f(self);
        self.mk_node(kind, ini_sz);
    }

    #[inline]
    fn atomic<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let ini_pos = self.pos;
        let ini_sz = self.stack_size();
        let ini_rec = self.recovered.len();
        f(self);
        if self.has_err {
            self.shrink_stack(ini_sz);
            self.pos = ini_pos;
            self.recovered.truncate(ini_rec);
        }
    }

    #[inline]
    fn orelse<F: FnOnce(&mut Self), G: FnOnce(&mut Self)>(&mut self, p: F, q: G) {
        let ini_sz = self.stack_size();
        let ini_pos = self.pos;
        p(self);
        if self.need_lean_fallback {
            return;
        }
        if self.has_err && self.pos == ini_pos {
            self.restore(ini_sz, ini_pos);
            q(self);
        }
    }

    #[inline]
    fn ignore<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let ini_sz = self.stack_size();
        f(self);
        self.shrink_stack(ini_sz);
    }

    #[inline]
    fn lookahead<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let ini_sz = self.stack_size();
        let ini_pos = self.pos;
        f(self);
        if !self.has_err {
            self.restore(ini_sz, ini_pos);
        }
    }

    #[inline]
    fn not_followed_by<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let ini_sz = self.stack_size();
        let ini_pos = self.pos;
        f(self);
        if self.has_err {
            self.restore(ini_sz, ini_pos);
        } else {
            self.restore(ini_sz, ini_pos);
            // `mkUnexpectedError` pushes `Syntax.missing` by default.
            self.push(Stx::Missing);
            self.has_err = true;
        }
    }

    #[inline]
    fn with_position_at<F: FnOnce(&mut Self)>(&mut self, pos: Option<u32>, f: F) {
        let prev = self.saved_pos;
        self.saved_pos = pos;
        f(self);
        self.saved_pos = prev;
    }

    fn optional<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let ini_sz = self.stack_size();
        let ini_pos = self.pos;
        f(self);
        if self.has_err && self.pos == ini_pos {
            self.restore(ini_sz, ini_pos);
        }
        self.mk_node(self.k.null, ini_sz);
    }

    fn many_aux<F: FnMut(&mut Self)>(&mut self, mut f: F) {
        loop {
            let ini_sz = self.stack_size();
            let ini_pos = self.pos;
            f(self);
            if self.need_lean_fallback {
                return;
            }
            if self.has_err {
                if self.pos == ini_pos {
                    self.restore(ini_sz, ini_pos);
                }
                return;
            }
            if self.pos == ini_pos {
                self.push(Stx::Missing);
                self.has_err = true;
                return;
            }
            if self.stack_size() > ini_sz + 1 {
                self.mk_node(self.k.null, ini_sz);
            }
        }
    }

    fn many<F: FnMut(&mut Self)>(&mut self, f: F) {
        let ini_sz = self.stack_size();
        self.many_aux(f);
        self.mk_node(self.k.null, ini_sz);
    }

    fn many1<F: FnMut(&mut Self)>(&mut self, mut f: F) {
        let ini_sz = self.stack_size();
        f(self);
        if !self.has_err && !self.need_lean_fallback {
            self.many_aux(f);
        }
        self.mk_node(self.k.null, ini_sz);
    }

    fn at_most<F: FnMut(&mut Self)>(&mut self, mut n: usize, mut f: F) {
        let ini_sz = self.stack_size();
        loop {
            let step_sz = self.stack_size();
            let step_pos = self.pos;
            if n == 0 {
                self.not_followed_by(|p| f(p));
                break;
            }
            f(self);
            if self.has_err {
                if self.pos == step_pos {
                    self.restore(step_sz, step_pos);
                }
                break;
            }
            if self.pos == step_pos {
                self.push(Stx::Missing);
                self.has_err = true;
                break;
            }
            if self.stack_size() > step_sz + 1 {
                self.mk_node(self.k.null, step_sz);
            }
            n -= 1;
        }
        self.mk_node(self.k.null, ini_sz);
    }

    fn sep_by<P: FnMut(&mut Self), S: FnMut(&mut Self)>(
        &mut self,
        allow_trailing: bool,
        mut p_opt: bool,
        mut p: P,
        mut sep: S,
    ) {
        let ini_sz = self.stack_size();
        loop {
            let sz = self.stack_size();
            let pos = self.pos;
            p(self);
            if self.need_lean_fallback {
                return;
            }
            if self.has_err {
                if self.pos > pos {
                    self.mk_node(self.k.null, ini_sz);
                    return;
                } else if p_opt {
                    self.restore(sz, pos);
                    self.mk_node(self.k.null, ini_sz);
                    return;
                } else {
                    self.push(Stx::Missing);
                    self.mk_node(self.k.null, ini_sz);
                    return;
                }
            }
            if self.stack_size() > sz + 1 {
                self.mk_node(self.k.null, sz);
            }
            let sep_sz = self.stack_size();
            let sep_pos = self.pos;
            sep(self);
            if self.has_err {
                self.restore(sep_sz, sep_pos);
                self.mk_node(self.k.null, ini_sz);
                return;
            }
            if self.stack_size() > sep_sz + 1 {
                self.mk_node(self.k.null, sep_sz);
            }
            p_opt = allow_trailing;
        }
    }

    #[inline]
    fn eat_spaces(&mut self) {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        while i < end && bytes[i] == b' ' {
            i += 1;
        }
        self.pos = i as u32;
    }

    #[inline]
    fn line_tail_ws(&mut self) {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        while i < end && matches!(bytes[i], b' ' | b'\n') {
            i += 1;
        }
        self.pos = i as u32;
    }

    #[inline]
    fn eat_indent(&mut self, col: usize) {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        let limit = (i + col).min(end);
        while i < limit && bytes[i] == b' ' {
            i += 1;
        }
        self.pos = i as u32;
    }

    #[inline]
    fn after_line_end(&self) -> bool {
        self.pos > 0 && self.src.as_bytes()[self.pos as usize - 1] == b'\n'
    }

    #[inline]
    fn code_line_tail_ws(&mut self, col: usize) {
        if self.after_line_end() {
            self.eat_indent(col);
        }
    }

    fn consumed_line_end(&self) -> bool {
        for stx in self.stack[self.drop..].iter().rev() {
            if let Info::Orig { end, trail, .. } = stx_get_tail_info(stx) {
                return trail == self.pos
                    && self.src.as_bytes()[end as usize..trail as usize].contains(&b'\n');
            }
        }
        false
    }

    #[inline]
    fn at_new_line(&self) -> bool {
        self.after_line_end() || self.consumed_line_end()
    }

    #[inline]
    fn opt_nl_ws<F: FnOnce(&mut Self)>(&mut self, blanks: F) {
        if !self.at_end(self.pos) && self.src.as_bytes()[self.pos as usize] == b'\n' {
            self.pos += 1;
            blanks(self);
        }
    }

    fn doc_end_ws(&mut self) {
        if self.pos < self.end
            && self.src[self.pos as usize..self.end as usize].chars().all(is_whitespace)
        {
            self.pos = self.end;
        }
    }

    fn extend_trailing_above(&mut self, base: usize, stop_pos: u32) -> bool {
        let abs_base = self.drop + base;
        for stx in self.stack[abs_base..].iter_mut().rev() {
            if extend_last_trailing(stop_pos, stx) {
                return true;
            }
        }
        false
    }

    fn ws_fallback<F: FnOnce(&mut Self)>(&mut self, ws: F, base: usize) {
        let start_pos = self.pos;
        ws(self);
        if !self.has_err && self.pos != start_pos {
            self.extend_trailing_above(base, self.pos);
        }
    }

    #[inline]
    fn with_trailing<F: FnOnce(&mut Self)>(&mut self, ws: F) {
        let base = self.stack_size().saturating_sub(1);
        self.ws_fallback(ws, base);
    }

    fn run_tail_ws(&mut self, tail: TailWs) {
        match tail {
            TailWs::Skip => {}
            TailWs::EatSpaces => self.eat_spaces(),
            TailWs::BlockTailWs(allow_nl) => self.block_tail_ws(allow_nl),
            TailWs::EatSpacesThenBlockTailWs(allow_nl) => {
                self.eat_spaces();
                self.block_tail_ws(allow_nl);
            }
            TailWs::EatSpacesOptNlIndent(col) => {
                self.eat_spaces();
                self.opt_nl_ws(|p| p.eat_indent(col));
            }
            TailWs::EatSpacesOptNlLineTail => {
                self.eat_spaces();
                self.opt_nl_ws(|p| p.line_tail_ws());
            }
        }
    }

    fn as_token_aux<T: FnOnce(&mut Self)>(&mut self, start_pos: u32, trailing: T) {
        let stop_pos = self.pos;
        let val: std::sync::Arc<str> = self.src[start_pos as usize..stop_pos as usize].into();
        trailing(self);
        let trail = if self.has_err { stop_pos } else { self.pos };
        self.push(Stx::Atom(Info::Orig { lead: start_pos, pos: start_pos, trail, end: stop_pos }, val));
    }

    fn as_token<P: FnOnce(&mut Self), T: FnOnce(&mut Self)>(&mut self, p: P, trailing: T) {
        let start_pos = self.pos;
        let ini_sz = self.stack_size();
        p(self);
        if !self.has_err {
            self.shrink_stack(ini_sz);
            self.as_token_aux(start_pos, trailing);
        }
    }

    fn skip_ch(&mut self, ch: char) {
        if self.at_end(self.pos) {
            self.has_err = true;
            return;
        }
        let cur = self.get_char(self.pos);
        if cur == ch {
            self.pos += cur.len_utf8() as u32;
        } else {
            self.push(Stx::Missing);
            self.has_err = true;
        }
    }

    fn expect_ch_token(&mut self, ch: char) {
        let start_pos = self.pos;
        self.skip_ch(ch);
        if !self.has_err {
            let stop_pos = self.pos;
            let val: std::sync::Arc<str> = self.src[start_pos as usize..stop_pos as usize].into();
            self.push(Stx::Atom(
                Info::Orig { lead: start_pos, pos: start_pos, trail: stop_pos, end: stop_pos },
                val,
            ));
        }
    }

    fn satisfy_ch(&mut self, pred: impl FnOnce(char) -> bool) {
        if self.at_end(self.pos) {
            self.has_err = true;
            return;
        }
        let cur = self.get_char(self.pos);
        if pred(cur) {
            self.pos += cur.len_utf8() as u32;
        } else {
            self.has_err = true;
        }
    }

    fn ch_token(&mut self, ch: char) {
        let start_pos = self.pos;
        self.satisfy_ch(|c| c == ch);
        if !self.has_err {
            let stop_pos = self.pos;
            let val: std::sync::Arc<str> = self.src[start_pos as usize..stop_pos as usize].into();
            self.push(Stx::Atom(
                Info::Orig { lead: start_pos, pos: start_pos, trail: stop_pos, end: stop_pos },
                val,
            ));
        }
    }

    fn str_token(&mut self, s: &str) {
        let start_pos = self.pos;
        let rest = &self.src[start_pos as usize..self.end as usize];
        if rest.starts_with(s) {
            let stop_pos = start_pos + s.len() as u32;
            self.pos = stop_pos;
            self.push(Stx::Atom(
                Info::Orig { lead: start_pos, pos: start_pos, trail: stop_pos, end: stop_pos },
                s.into(),
            ));
        } else {
            self.has_err = true;
        }
    }

    fn nl(&mut self) {
        self.satisfy_ch(|c| c == '\n');
    }

    fn line_end(&mut self) {
        if !self.at_end(self.pos) {
            self.skip_ch('\n');
        }
    }

    fn skip_to_newline(&mut self) {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        while i < end && bytes[i] != b'\n' {
            i += 1;
        }
        self.pos = i as u32;
    }

    fn skip_rest_of_line(&mut self) {
        self.skip_to_newline();
        if !self.at_end(self.pos) && self.src.as_bytes()[self.pos as usize] == b'\n' {
            self.pos += 1;
        }
    }

    fn skip_until_dedent(&mut self, indent: usize) {
        self.skip_rest_of_line();
        if self.has_err {
            return;
        }
        self.many(|p| {
            p.ch_token(' ');
            if p.has_err {
                return;
            }
            p.eat_spaces();
            p.check_indent(indent);
            if !p.has_err {
                p.skip_rest_of_line();
            }
        });
    }

    fn check_indent(&mut self, col: usize) {
        if self.current_column() < col {
            self.has_err = true;
        }
    }

    fn check_indent_ge(&mut self) {
        if let Some(saved) = self.saved_pos {
            let col = self.position(saved).1;
            if self.current_column() < col {
                self.has_err = true;
            }
        }
    }

    fn check_indent_eq(&mut self) {
        if let Some(saved) = self.saved_pos {
            let col = self.position(saved).1;
            if self.current_column() != col {
                self.has_err = true;
            }
        }
    }

    fn recover_pending_error<R: FnOnce(&mut Self)>(&mut self, recover: R) {
        if !self.has_err {
            return;
        }
        let err_pos = self.pos;
        let saved_stack = self.stack[self.drop..].to_vec();
        let saved_rec = self.recovered.len();
        self.has_err = false;
        recover(self);
        if self.has_err {
            self.stack.truncate(self.drop);
            self.stack.extend(saved_stack);
            self.pos = err_pos;
            self.recovered.truncate(saved_rec);
            self.has_err = true;
        } else {
            self.recovered.truncate(saved_rec);
            self.recovered.push(err_pos);
        }
    }

    fn recover_at_err_pos<P: FnOnce(&mut Self), R: FnOnce(&mut Self)>(&mut self, p: P, recover: R) {
        p(self);
        if self.need_lean_fallback {
            return;
        }
        self.recover_pending_error(recover);
    }

    fn recover_fn<P: FnOnce(&mut Self), R: FnOnce(&mut Self, u32, usize)>(&mut self, p: P, recover: R) {
        let ini_pos = self.pos;
        let ini_sz = self.stack_size();
        p(self);
        if self.need_lean_fallback || !self.has_err {
            return;
        }
        let err_pos = self.pos;
        let saved_stack = self.stack[self.drop..].to_vec();
        let saved_rec = self.recovered.len();
        self.has_err = false;
        recover(self, ini_pos, ini_sz);
        if self.has_err {
            self.stack.truncate(self.drop);
            self.stack.extend(saved_stack);
            self.pos = err_pos;
            self.recovered.truncate(saved_rec);
            self.has_err = true;
        } else {
            let new_pos = self.pos;
            self.recovered.truncate(saved_rec);
            self.recovered.push(new_pos);
        }
    }

    fn recover_ws_at_err_pos<P: FnOnce(&mut Self)>(&mut self, p: P) {
        self.recover_at_err_pos(p, |p| {
            p.ignore(|p| {
                let bytes = p.src.as_bytes();
                let end = p.end as usize;
                let mut i = p.pos as usize;
                while i < end && !matches!(bytes[i], b' ' | b'\n') {
                    i += 1;
                }
                p.pos = i as u32;
            });
        });
    }

    fn recover_non_space_at_err_pos<P: FnOnce(&mut Self)>(&mut self, p: P) {
        let ini_sz = self.stack_size();
        self.recover_at_err_pos(p, |p| {
            p.ignore(|p| p.eat_spaces());
            p.shrink_stack(ini_sz);
        });
    }

    fn recover_arg_at_err_pos<P: FnOnce(&mut Self)>(&mut self, closes: Closes, p: P) {
        self.recover_at_err_pos(p, |p| {
            p.ignore(|p| {
                while !p.at_end(p.pos) {
                    let ch = p.get_char(p.pos);
                    if ch == ' ' || ch == '\n' || closes.matches(ch) {
                        break;
                    }
                    p.pos += ch.len_utf8() as u32;
                }
            });
        });
    }

    fn recover_eol<P: FnOnce(&mut Self)>(&mut self, p: P) {
        self.recover_fn(p, |p, _, _| p.ignore(|p| p.skip_to_newline()));
    }

    fn recover_eol_at_err_pos<P: FnOnce(&mut Self)>(&mut self, p: P) {
        self.recover_at_err_pos(p, |p| p.ignore(|p| p.skip_to_newline()));
    }

    fn recover_line_at_err_pos<P: FnOnce(&mut Self)>(&mut self, p: P) {
        self.recover_at_err_pos(p, |p| p.ignore(|p| p.skip_rest_of_line()));
    }

    fn recover_skip<P: FnOnce(&mut Self)>(&mut self, p: P) {
        self.recover_fn(p, |_, _, _| {});
    }

    fn recover_here_with<P: FnOnce(&mut Self)>(&mut self, stxs: &[Stx], p: P) {
        self.recover_fn(p, |p, ini_pos, ini_sz| {
            p.restore(ini_sz, ini_pos);
            for x in stxs {
                p.push(x.clone());
            }
        });
    }

    fn recover_eol_with_at_err_pos<P: FnOnce(&mut Self)>(&mut self, stxs: &[Stx], p: P) {
        let ini_sz = self.stack_size();
        p(self);
        if !self.has_err {
            return;
        }
        let err_pos = self.pos;
        let saved_stack = self.stack[self.drop..].to_vec();
        let saved_rec = self.recovered.len();
        self.has_err = false;
        self.ignore(|p| p.skip_to_newline());
        if self.has_err {
            self.stack.truncate(self.drop);
            self.stack.extend(saved_stack);
            self.pos = err_pos;
            self.recovered.truncate(saved_rec);
            self.has_err = true;
        } else {
            self.shrink_stack(ini_sz);
            for x in stxs {
                self.push(x.clone());
            }
            self.recovered.truncate(saved_rec);
            self.recovered.push(err_pos);
        }
    }

    fn recover_unindent<P: FnOnce(&mut Self)>(&mut self, indent: usize, p: P) {
        self.recover_at_err_pos(p, |p| p.ignore(|p| p.skip_until_dedent(indent)));
    }

    fn after_marker<M: FnOnce(&mut Self), W: FnOnce(&mut Self), C: FnOnce(&mut Self)>(
        &mut self,
        marker: M,
        ws: W,
        contents: C,
    ) {
        self.atomic(marker);
        if self.has_err {
            return;
        }
        let here = self.pos;
        self.with_position_at(Some(here), |p| {
            p.with_trailing(ws);
            if !p.has_err {
                contents(p);
            }
        });
    }

    fn at_doc_start(&self, ctxt: BlockCtxt, pos: u32) -> bool {
        let (line, col) = self.position(pos);
        line == ctxt.doc_start_pos.0 && col <= ctxt.doc_start_pos.1
    }

    fn at_bol_at(&self, ctxt: BlockCtxt, pos: u32) -> bool {
        let (line, _) = self.position(pos);
        let line_start = self.lines[line] as usize;
        self.src.as_bytes()[line_start..pos as usize].iter().all(|&b| b == b' ')
            || self.at_doc_start(ctxt, pos)
    }

    fn at_bol(&self, ctxt: BlockCtxt) -> bool {
        self.at_bol_at(ctxt, self.pos)
    }

    fn at_base_column(&self, ctxt: BlockCtxt, pos: u32) -> bool {
        self.position(pos).1 <= ctxt.base_column || self.at_doc_start(ctxt, pos)
    }

    fn bol(&mut self, ctxt: BlockCtxt) {
        if !self.at_bol(ctxt) {
            self.has_err = true;
        }
    }

    fn bol_then<F: FnOnce(&mut Self)>(&mut self, ctxt: BlockCtxt, f: F) {
        if self.at_bol(ctxt) {
            f(self);
        } else {
            self.has_err = true;
        }
    }

    /// `Lean.Doc.Parser.atBlockStart`.
    fn at_block_start(&self) -> bool {
        let (line, _) = self.position(self.pos);
        let mut i = self.lines[line] as usize;
        let bytes = self.src.as_bytes();
        let pos = self.pos as usize;
        let end = self.end as usize;
        let total = bytes.len();
        while i < pos && i < total && i < end {
            let b = bytes[i];
            if b.is_ascii_digit() {
                while i < total && bytes[i].is_ascii_digit() && i < pos {
                    i += 1;
                }
                if i >= total {
                    return false;
                }
                if matches!(bytes[i], b'.' | b')') {
                    i += 1;
                }
            } else if matches!(b, b' ' | b'>' | b'*' | b'+' | b'-') {
                i += 1;
            } else {
                return false;
            }
        }
        true
    }

    fn only_block_openers(&mut self) {
        if !self.at_block_start() {
            self.has_err = true;
        }
    }

    /// Fast predicate equivalent to `!(blockOpenerFn c s).hasError` at byte offset `start`.
    fn matches_block_opener_at(&self, start: usize) -> bool {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = start;
        while i < end && bytes[i] == b' ' {
            i += 1;
        }
        if i >= end {
            return false;
        }
        match bytes[i] {
            b'*' | b'-' | b'+' => i + 1 < end && bytes[i + 1] == b' ',
            b'0'..=b'9' => {
                let mut j = i;
                while j < end && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                j + 1 < end && matches!(bytes[j], b'.' | b')') && bytes[j + 1] == b' '
            }
            b':' => {
                (i + 1 < end && bytes[i + 1] == b' ')
                    || (i + 2 < end && bytes[i + 1] == b':' && bytes[i + 2] == b':')
            }
            b'`' => i + 2 < end && bytes[i + 1] == b'`' && bytes[i + 2] == b'`',
            b'%' => i + 2 < end && bytes[i + 1] == b'%' && bytes[i + 2] == b'%',
            b'>' => true,
            _ => false,
        }
    }

    /// `Lean.Doc.Parser.lineContinues`.
    fn line_continues(&self) -> bool {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        if i >= end || bytes[i] != b'\n' {
            return false;
        }
        i += 1;
        while i < end {
            match bytes[i] {
                b' ' => i += 1,
                b'\n' => return false,
                _ => break,
            }
        }
        if i >= end {
            return true;
        }
        !self.matches_block_opener_at(i)
    }

    fn block_tail_ws(&mut self, allow_newlines: bool) {
        if self.at_end(self.pos) || self.src.as_bytes()[self.pos as usize] != b'\n' {
            return;
        }
        if allow_newlines && self.line_continues() {
            return;
        }
        self.line_tail_ws();
    }

    fn unordered_list_marker(&mut self, ty: UnorderedListType) {
        let ch = match ty {
            UnorderedListType::Asterisk => '*',
            UnorderedListType::Dash => '-',
            UnorderedListType::Plus => '+',
        };
        self.node(self.vk.list_marker, |p| p.as_token(|p| p.ch_token(ch), |_| {}));
    }

    fn ordered_list_marker(&mut self, ty: OrderedListType) {
        let ch = match ty {
            OrderedListType::NumDot => '.',
            OrderedListType::ParenAfter => ')',
        };
        self.node(self.vk.list_marker, |p| {
            p.as_token(
                |p| {
                    let start = p.pos as usize;
                    let bytes = p.src.as_bytes();
                    let end = p.end as usize;
                    let mut i = start;
                    while i < end && bytes[i].is_ascii_digit() {
                        i += 1;
                    }
                    if i == start {
                        p.has_err = true;
                        return;
                    }
                    p.pos = i as u32;
                    p.ch_token(ch);
                },
                |_| {},
            );
        });
    }

    fn raw_ident_no_ws(&mut self) {
        let start = self.pos as usize;
        if self.at_end(self.pos) {
            self.has_err = true;
            return;
        }
        let lx = Lexer::new(&self.src[..self.end as usize], self.tokens);
        match lx.ident_end(start, &mut self.ident_parts) {
            Ok(stop) => {
                let mut n = Name::ANON;
                for &(a, b) in self.ident_parts.iter() {
                    n = self.names.str(n, &self.src[a..b]);
                }
                let info = Info::Orig {
                    lead: start as u32,
                    pos: start as u32,
                    trail: stop as u32,
                    end: stop as u32,
                };
                self.pos = stop as u32;
                self.push(Stx::Ident(info, (start as u32, stop as u32), n, Vec::new()));
            }
            Err(err) => {
                self.pos = err.pos as u32;
                if err.push_missing {
                    self.push(Stx::Missing);
                }
                self.has_err = true;
            }
        }
    }

    fn val_fn(&mut self, tail: TailWs) {
        if self.at_end(self.pos) {
            self.has_err = true;
            return;
        }
        let ch = self.get_char(self.pos);
        let i = self.stack_size();
        if ch == '"' {
            let start = self.pos as usize;
            let lx = Lexer::new(&self.src[..self.end as usize], self.tokens);
            match lx.str_lit(start + 1, start) {
                Ok(stop) => {
                    let info = Info::Orig {
                        lead: start as u32,
                        pos: start as u32,
                        trail: stop as u32,
                        end: stop as u32,
                    };
                    let atom = Stx::Atom(info, self.src[start..stop].into());
                    self.push(Stx::Node(Info::None, self.k.str, Rc::from([atom])));
                    self.pos = stop as u32;
                    if self.src.as_bytes()[start..stop].contains(&b'\n') {
                        self.has_err = true;
                    } else {
                        self.with_trailing(|p| p.run_tail_ws(tail));
                    }
                }
                Err(err) => {
                    self.pos = err.pos as u32;
                    self.has_err = true;
                }
            }
            self.mk_node(self.vk.arg_val_str, i);
        } else if is_id_first(ch) || ch == ID_BEGIN_ESCAPE {
            self.raw_ident_no_ws();
            if !self.has_err {
                self.with_trailing(|p| p.run_tail_ws(tail));
            }
            self.mk_node(self.vk.arg_val_ident, i);
        } else if ch.is_ascii_digit() {
            let start = self.pos as usize;
            let lx = Lexer::new(&self.src[..self.end as usize], self.tokens);
            match lx.number_end(start) {
                Ok((kind, stop)) => {
                    let node_kind = if kind == Kind::Scientific { self.k.scientific } else { self.k.num };
                    let info = Info::Orig {
                        lead: start as u32,
                        pos: start as u32,
                        trail: stop as u32,
                        end: stop as u32,
                    };
                    let atom = Stx::Atom(info, self.src[start..stop].into());
                    self.push(Stx::Node(Info::None, node_kind, Rc::from([atom])));
                    self.pos = stop as u32;
                    self.with_trailing(|p| p.run_tail_ws(tail));
                }
                Err(err) => {
                    self.pos = err.pos as u32;
                    self.has_err = true;
                }
            }
            self.mk_node(self.vk.arg_val_num, i);
        } else {
            self.has_err = true;
        }
    }

    fn arg_fn(&mut self, tail: TailWs, closes: Closes) {
        let ini_sz = self.stack_size();
        self.orelse(
            |p| p.arg_flag(tail),
            |p| {
                p.orelse(
                    |p| p.arg_with_parens(ini_sz, tail, closes),
                    |p| {
                        p.orelse(
                            |p| p.arg_potentially_named(ini_sz, tail),
                            |p| {
                                p.val_fn(tail);
                                if !p.has_err {
                                    p.mk_node(p.vk.arg_anon, ini_sz);
                                }
                            },
                        )
                    },
                )
            },
        );
    }

    fn arg_flag(&mut self, tail: TailWs) {
        let flag_body = |p: &mut Self, sign: &str, kind: Name| {
            p.node(kind, |p| {
                p.as_token(|p| p.str_token(sign), |_| {});
                if p.has_err {
                    return;
                }
                p.recover_non_space_at_err_pos(|p| {
                    if !p.at_end(p.pos) && p.src.as_bytes()[p.pos as usize] == b' ' {
                        p.has_err = true;
                    }
                });
                if p.has_err {
                    return;
                }
                p.recover_ws_at_err_pos(|p| p.raw_ident_no_ws());
            });
        };
        self.orelse(
            |p| flag_body(p, "+", p.vk.arg_flag_on),
            |p| flag_body(p, "-", p.vk.arg_flag_off),
        );
        if !self.has_err {
            self.with_trailing(|p| p.run_tail_ws(tail));
        }
    }

    fn arg_with_parens(&mut self, ini_sz: usize, tail: TailWs, closes: Closes) {
        let in_parens = closes.with_paren();
        self.atomic(|p| p.as_token(|p| p.str_token("("), |p| p.eat_spaces()));
        if self.has_err {
            return;
        }
        let recovering = |p: &mut Self, f: &mut dyn FnMut(&mut Self)| {
            p.recover_arg_at_err_pos(in_parens, f);
            if !p.has_err {
                p.ws_fallback(|p| p.eat_spaces(), ini_sz);
            }
        };
        recovering(self, &mut |p| p.raw_ident_no_ws());
        if self.has_err {
            return;
        }
        recovering(self, &mut |p| p.as_token(|p| p.str_token(":="), |_| {}));
        if self.has_err {
            return;
        }
        recovering(self, &mut |p| p.val_fn(TailWs::Skip));
        if self.has_err {
            return;
        }
        self.recover_eol_at_err_pos(|p| p.as_token(|p| p.str_token(")"), |_| {}));
        if self.has_err {
            return;
        }
        let trailing = tail.with_leading_spaces();
        self.ws_fallback(|p| p.run_tail_ws(trailing), ini_sz);
        if !self.has_err {
            self.mk_node(self.vk.arg_named, ini_sz);
        }
    }

    fn arg_potentially_named(&mut self, ini_sz: usize, tail: TailWs) {
        self.atomic(|p| p.raw_ident_no_ws());
        if self.has_err {
            return;
        }
        self.with_trailing(|p| p.eat_spaces());
        if self.has_err {
            return;
        }
        self.orelse(
            |p| {
                p.atomic(|p| p.as_token(|p| p.str_token(":="), |p| p.eat_spaces()));
                if p.has_err {
                    return;
                }
                p.val_fn(tail.with_leading_spaces());
                if !p.has_err {
                    p.mk_node(p.vk.arg_named_no_paren, ini_sz);
                }
            },
            |p| {
                p.mk_node(p.vk.arg_val_ident, ini_sz);
                p.mk_node(p.vk.arg_anon, ini_sz);
                p.with_trailing(|p| p.run_tail_ws(tail));
            },
        );
    }

    fn guard_same_line(&mut self) {
        if self.at_new_line() {
            self.has_err = true;
        }
    }

    fn name_arg_whitespace(&mut self) {
        if !self.at_new_line() {
            self.eat_spaces();
        }
    }

    fn args_fn(&mut self, tail: TailWs, closes: Closes) {
        let base = self.stack_size();
        self.sep_by(
            true,
            true,
            |p| {
                p.guard_same_line();
                if !p.has_err {
                    p.arg_fn(tail, closes);
                }
            },
            |p| {
                p.guard_same_line();
                if !p.has_err {
                    p.ws_fallback(|p| p.eat_spaces(), base);
                }
            },
        );
    }

    fn name_and_args_fn(&mut self, tail: TailWs, closes: Closes) {
        let base = self.stack_size();
        self.name_arg_whitespace();
        if self.has_err {
            return;
        }
        self.guard_same_line();
        if self.has_err {
            return;
        }
        self.raw_ident_no_ws();
        if self.has_err {
            return;
        }
        self.with_trailing(|p| p.run_tail_ws(tail));
        if self.has_err {
            return;
        }
        self.ws_fallback(|p| p.name_arg_whitespace(), base);
        if !self.has_err {
            self.args_fn(tail, closes);
        }
    }

    fn ref_name_fn(&mut self) {
        self.many1(|p| p.satisfy_ch(is_ref_name_char));
    }

    fn close_ref_name_with(&mut self, closer: &str) {
        let cut_short = !self.at_end(self.pos) && {
            let b = self.src.as_bytes()[self.pos as usize];
            b != b']' && b != b'\n'
        };
        if cut_short {
            self.has_err = true;
        } else {
            self.str_token(closer);
        }
    }

    fn satisfy_esc(&mut self, pred: impl FnOnce(char) -> bool) {
        if self.at_end(self.pos) {
            self.has_err = true;
            return;
        }
        let ch = self.get_char(self.pos);
        if ch == '\\' {
            self.pos += 1;
            if self.at_end(self.pos) {
                self.has_err = true;
            } else {
                self.pos = self.next_pos(self.pos);
            }
        } else if pred(ch) {
            self.pos += ch.len_utf8() as u32;
        } else {
            self.push(Stx::Missing);
            self.has_err = true;
        }
    }

    fn take_until_esc(&mut self, stop: impl Fn(char) -> bool) {
        while !self.at_end(self.pos) {
            let ch = self.get_char(self.pos);
            if ch == '\\' {
                self.pos += 1;
                if self.at_end(self.pos) {
                    self.has_err = true;
                    return;
                }
                self.pos = self.next_pos(self.pos);
            } else if stop(ch) {
                return;
            } else {
                self.pos += ch.len_utf8() as u32;
            }
        }
    }

    fn newline_or_unexpected(&mut self) {
        if self.at_end(self.pos) {
            self.has_err = true;
        } else if self.src.as_bytes()[self.pos as usize] == b'\n' {
            self.pos += 1;
        } else {
            self.push(Stx::Missing);
            self.has_err = true;
        }
    }

    fn unterminated_at_end(&mut self) {
        if self.at_end(self.pos) {
            self.has_err = true;
            self.push(Stx::Missing);
        }
    }

    fn code_boundary_spaces_to_ws(&mut self) {
        let Some(top) = self.stack.last_mut() else {
            self.has_err = true;
            return;
        };
        let Stx::Node(_, kind, top_args) = top else {
            self.has_err = true;
            return;
        };
        if *kind != self.vk.verso_code || top_args.len() != 1 {
            self.has_err = true;
            return;
        }
        let Stx::Node(_, null_k, lines) = &top_args[0] else {
            self.has_err = true;
            return;
        };
        if *null_k != self.k.null {
            self.has_err = true;
            return;
        }

        // Check `versoCodeBoundarySpaces` without allocating when there's only 1 line (common case).
        let needs_strip = if lines.len() == 1 {
            match &lines[0] {
                Stx::Node(_, lk, la) if *lk == self.vk.verso_code_line && la.len() == 1 => {
                    match &la[0] {
                        Stx::Atom(_, v) => verso_code_boundary_spaces(v),
                        _ => false,
                    }
                }
                _ => false,
            }
        } else {
            let mut text = String::new();
            for l in lines.iter() {
                if let Stx::Node(_, lk, la) = l
                    && *lk == self.vk.verso_code_line
                    && la.len() == 1
                    && let Stx::Atom(_, v) = &la[0]
                {
                    text.push_str(v);
                }
            }
            verso_code_boundary_spaces(&text)
        };
        if !needs_strip {
            return;
        }

        // Verify all lines are `versoCodeLine` with original atom info.
        let mut first_start: Option<u32> = None;
        for (idx, l) in lines.iter().enumerate() {
            let Stx::Node(_, lk, la) = l else {
                self.has_err = true;
                return;
            };
            if *lk != self.vk.verso_code_line || la.len() != 1 {
                self.has_err = true;
                return;
            }
            let Stx::Atom(Info::Orig { pos, .. }, _) = &la[0] else {
                self.has_err = true;
                return;
            };
            if idx == 0 {
                first_start = Some(*pos);
            }
        }
        let Some(first_start) = first_start else {
            self.has_err = true;
            return;
        };

        // Modify first and last line atoms (same element if `lines.len() == 1`).
        let mut code_node = self.pop().unwrap();
        if let Stx::Node(_, _, ref mut top_args) = code_node {
            let top_slice = Rc::make_mut(top_args);
            if let Stx::Node(_, _, ref mut line_args) = top_slice[0] {
                let line_slice = Rc::make_mut(line_args);
                // dropFirst on index 0
                if let Stx::Node(_, _, ref mut la) = line_slice[0] {
                    let la_slice = Rc::make_mut(la);
                    if let Stx::Atom(Info::Orig { lead, pos, .. }, val) = &mut la_slice[0] {
                        let new_start = *pos + 1;
                        *lead = new_start;
                        *pos = new_start;
                        *val = val[1..].into();
                    }
                }
                // dropLast on last index
                let last_idx = line_slice.len() - 1;
                if let Stx::Node(_, _, ref mut la) = line_slice[last_idx] {
                    let la_slice = Rc::make_mut(la);
                    if let Stx::Atom(Info::Orig { end, .. }, val) = &mut la_slice[0] {
                        *end -= 1;
                        *val = val[..val.len() - 1].into();
                    }
                }
            }
        }

        let base = self.stack_size().saturating_sub(1);
        if self.extend_trailing_above(base, first_start + 1) {
            self.push(code_node);
        } else {
            self.has_err = true;
        }
    }

    // ---- Inlines ----

    fn linebreak_fn(&mut self, ctxt: InlineCtxt) {
        if !ctxt.allow_newlines {
            self.has_err = true;
            return;
        }
        self.node(self.vk.inline_linebreak, |p| {
            p.as_token(
                |p| {
                    if p.line_continues() {
                        p.skip_ch('\n');
                    } else {
                        p.has_err = true;
                    }
                },
                |p| p.eat_spaces(),
            );
        });
    }

    fn text_fn(&mut self, ctxt: InlineCtxt) {
        let start_pos = self.pos;
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = start_pos as usize;
        while i < end {
            let b = bytes[i];
            match b {
                b'\\' => {
                    i += 1;
                    if i >= end {
                        // Consumed `\` then hit EOI: `many1Fn inlineTextCharFn` reports error at `i` (> start_pos).
                        self.pos = i as u32;
                        self.has_err = true;
                        self.push(Stx::Missing);
                        return;
                    }
                    let nb = bytes[i];
                    i += if nb < 0x80 {
                        1
                    } else {
                        self.src[i..].chars().next().unwrap().len_utf8()
                    };
                }
                b'\n' | b'*' | b'_' | b'[' | b']' | b'{' | b'}' | b'`' => break,
                b'!' => {
                    if i + 1 < end && bytes[i + 1] == b'[' {
                        break;
                    }
                    i += 1;
                }
                b'$' => {
                    if i + 1 < end {
                        let b1 = bytes[i + 1];
                        if b1 == b'`' {
                            break;
                        }
                        if b1 == b'$' {
                            if i + 2 < end && bytes[i + 2] == b'`' {
                                break;
                            }
                            // Lean's `inlineTextCharFn` consumes both `$$` in one step when not followed by `` ` ``.
                            i += 2;
                            continue;
                        }
                    }
                    i += 1;
                }
                _ => {
                    i += if b < 0x80 {
                        1
                    } else {
                        self.src[i..].chars().next().unwrap().len_utf8()
                    };
                }
            }
        }
        if i == start_pos as usize {
            // `textFn` failed at `start_pos` without consuming input.
            self.has_err = true;
            return;
        }
        let stop_pos = i as u32;
        self.pos = stop_pos;
        let val: std::sync::Arc<str> = self.src[start_pos as usize..stop_pos as usize].into();
        self.run_tail_ws(ctxt.tail);
        let trail = if self.has_err { stop_pos } else { self.pos };
        let atom = Stx::Atom(Info::Orig { lead: start_pos, pos: start_pos, trail, end: stop_pos }, val);
        let verso_text = Stx::Node(Info::None, self.vk.verso_text, Rc::from([atom]));
        self.push(Stx::Node(Info::None, self.vk.inline_text, Rc::from([verso_text])));
    }

    fn emph_like(
        &mut self,
        node_kind: Name,
        delim_kind: Name,
        ch: char,
        is_bold: bool,
        ctxt: InlineCtxt,
    ) {
        let depth = if is_bold { ctxt.bold_depth } else { ctxt.emph_depth };
        self.node(node_kind, |p| {
            let open_pos = p.pos;
            p.atomic(|p| {
                p.node(delim_kind, |p| {
                    p.as_token(
                        |p| {
                            // `opener ctxt`
                            let op_start = p.pos;
                            match depth {
                                None => {
                                    let bytes = p.src.as_bytes();
                                    let end = p.end as usize;
                                    let mut i = op_start as usize;
                                    while i < end && bytes[i] == ch as u8 {
                                        i += 1;
                                    }
                                    if i == op_start as usize {
                                        if !p.at_end(p.pos) {
                                            p.push(Stx::Missing);
                                        }
                                        p.has_err = true;
                                        return;
                                    }
                                    p.pos = i as u32;
                                }
                                Some(0 | 1) => {
                                    p.push(Stx::Missing);
                                    p.has_err = true;
                                    return;
                                }
                                Some(d) => {
                                    p.skip_ch(ch);
                                    if p.has_err {
                                        return;
                                    }
                                    p.at_most(d - 2, |p| p.satisfy_ch(|c| c == ch));
                                    if p.has_err {
                                        return;
                                    }
                                }
                            }
                            // `notFollowedByFn (chFn ' ' false <|> chFn '\n' false)`
                            if !p.at_end(p.pos)
                                && matches!(p.src.as_bytes()[p.pos as usize], b' ' | b'\n')
                            {
                                p.push(Stx::Missing);
                                p.has_err = true;
                            }
                        },
                        |_| {},
                    );
                });
            });
            if p.has_err {
                return;
            }
            p.recover_skip(|p| {
                let open_stop = p.pos;
                let count = (open_stop - open_pos) as usize;
                let mut inner_ctxt = ctxt.inner();
                if is_bold {
                    inner_ctxt.bold_depth = Some(count);
                } else {
                    inner_ctxt.emph_depth = Some(count);
                }
                p.many(|p| p.inline_fn(inner_ctxt));
                if p.has_err {
                    return;
                }
                p.unterminated_at_end();
                if p.has_err {
                    return;
                }
                p.node(delim_kind, |p| {
                    p.as_token(
                        |p| {
                            p.atomic(|p| {
                                if p.pos > 0 && is_whitespace(p.get_char(p.prev_pos(p.pos))) {
                                    p.push(Stx::Missing);
                                    p.has_err = true;
                                    return;
                                }
                                for _ in 0..count {
                                    p.skip_ch(ch);
                                    if p.has_err {
                                        return;
                                    }
                                }
                            });
                        },
                        |p| p.run_tail_ws(ctxt.tail),
                    );
                });
            });
        });
    }

    fn code_fn(&mut self, ctxt: InlineCtxt) {
        self.node(self.vk.inline_code, |p| {
            let open_pos = p.pos;
            p.atomic(|p| {
                p.node(p.vk.code_delimiter, |p| {
                    p.as_token(
                        |p| {
                            let bytes = p.src.as_bytes();
                            let end = p.end as usize;
                            let mut i = p.pos as usize;
                            while i < end && bytes[i] == b'`' {
                                i += 1;
                            }
                            if i == p.pos as usize {
                                if !p.at_end(p.pos) {
                                    p.push(Stx::Missing);
                                }
                                p.has_err = true;
                            } else {
                                p.pos = i as u32;
                            }
                        },
                        |_| {},
                    );
                });
            });
            if p.has_err {
                return;
            }
            p.atomic(|p| {
                let open_stop = p.pos;
                let count = (open_stop - open_pos) as usize;
                let max_count = count - 1;
                p.recover_fn(
                    |p| {
                        p.node(p.vk.verso_code, |p| {
                            p.many1(|p| {
                                p.atomic(|p| {
                                    p.node(p.vk.verso_code_line, |p| {
                                        p.as_token(
                                            |p| {
                                                let start_pos = p.pos;
                                                let bytes = p.src.as_bytes();
                                                let end = p.end as usize;
                                                let mut i = start_pos as usize;
                                                while i < end {
                                                    let b = bytes[i];
                                                    if b == b'\n' {
                                                        break;
                                                    } else if b == b'`' {
                                                        let mut j = i;
                                                        while j < end && bytes[j] == b'`' {
                                                            j += 1;
                                                        }
                                                        if j - i <= max_count {
                                                            i = j;
                                                        } else {
                                                            break;
                                                        }
                                                    } else {
                                                        i += if b < 0x80 {
                                                            1
                                                        } else {
                                                            p.src[i..].chars().next().unwrap().len_utf8()
                                                        };
                                                    }
                                                }
                                                if i < end && bytes[i] == b'\n' {
                                                    p.pos = (i + 1) as u32;
                                                } else if i == start_pos as usize {
                                                    p.has_err = true;
                                                } else {
                                                    p.pos = i as u32;
                                                }
                                            },
                                            |p| p.code_line_tail_ws(ctxt.base_column),
                                        );
                                    });
                                });
                            });
                        });
                        if p.has_err {
                            return;
                        }
                        p.code_boundary_spaces_to_ws();
                        if p.has_err {
                            return;
                        }
                        p.node(p.vk.code_delimiter, |p| {
                            p.as_token(
                                |p| {
                                    // `closingBackticks count`: exactly `count` backticks, not followed by `` ` ``.
                                    let bytes = p.src.as_bytes();
                                    let end = p.end as usize;
                                    let start = p.pos as usize;
                                    let mut j = start;
                                    while j < end && bytes[j] == b'`' {
                                        j += 1;
                                    }
                                    if j - start == count {
                                        p.pos = j as u32;
                                    } else if j - start > count {
                                        // Matched `count` then failed `notFollowedByFn '`'` at `start + count`.
                                        p.pos = (start + count) as u32;
                                        p.push(Stx::Missing);
                                        p.has_err = true;
                                    } else {
                                        p.has_err = true;
                                    }
                                },
                                |p| p.run_tail_ws(ctxt.tail),
                            );
                        });
                    },
                    |p, ini_pos, ini_sz| {
                        // `restOfLine` recovery
                        p.restore(ini_sz, ini_pos);
                        p.node(p.vk.verso_code, |p| {
                            p.node(p.k.null, |p| {
                                p.node(p.vk.verso_code_line, |p| {
                                    p.as_token(|p| p.skip_to_newline(), |_| {});
                                });
                            });
                        });
                        if !p.has_err {
                            p.code_boundary_spaces_to_ws();
                        }
                        if !p.has_err {
                            p.push(Stx::Missing);
                        }
                    },
                );
            });
        });
    }

    fn math_fn(&mut self, ctxt: InlineCtxt) {
        self.orelse(
            |p| {
                p.atomic(|p| {
                    p.node(p.vk.display_math, |p| {
                        p.node(p.vk.display_math_marker, |p| p.str_token("$$"));
                        if !p.has_err {
                            p.code_fn(ctxt);
                        }
                    });
                });
            },
            |p| {
                p.atomic(|p| {
                    p.node(p.vk.inline_math, |p| {
                        p.node(p.vk.inline_math_marker, |p| p.str_token("$"));
                        if !p.has_err {
                            p.code_fn(ctxt);
                        }
                    });
                });
            },
        );
    }

    fn link_target_fn(&mut self, tail: TailWs) {
        self.orelse(
            |p| {
                p.node(p.vk.link_target_ref, |p| {
                    p.atomic(|p| p.str_token("["));
                    if p.has_err {
                        return;
                    }
                    p.recover_eol_at_err_pos(|p| {
                        p.node(p.vk.verso_ref, |p| p.as_token(|p| p.ref_name_fn(), |_| {}));
                        if p.has_err {
                            return;
                        }
                        p.close_ref_name_with("]");
                        if !p.has_err {
                            p.with_trailing(|p| p.run_tail_ws(tail));
                        }
                    });
                });
            },
            |p| {
                p.node(p.vk.link_target_url, |p| {
                    p.atomic(|p| p.str_token("("));
                    if p.has_err {
                        return;
                    }
                    p.recover_eol_at_err_pos(|p| {
                        p.node(p.vk.verso_link_url, |p| {
                            p.as_token(
                                |p| {
                                    p.satisfy_esc(|ch| ch != ')' && ch != '\n');
                                    if !p.has_err {
                                        p.take_until_esc(|ch| ch == ')' || ch == '\n');
                                    }
                                },
                                |_| {},
                            );
                        });
                        if p.has_err {
                            return;
                        }
                        p.str_token(")");
                        if !p.has_err {
                            p.with_trailing(|p| p.run_tail_ws(tail));
                        }
                    });
                });
            },
        );
    }

    fn link_fn(&mut self, ctxt: InlineCtxt) {
        self.node(self.vk.inline_link, |p| {
            p.atomic(|p| {
                if ctxt.in_link {
                    p.push(Stx::Missing);
                    p.has_err = true;
                    return;
                }
                p.str_token("[");
                if p.has_err {
                    return;
                }
                if !p.at_end(p.pos) && p.src.as_bytes()[p.pos as usize] == b'^' {
                    p.push(Stx::Missing);
                    p.has_err = true;
                }
            });
            if p.has_err {
                return;
            }
            p.recover_eol(|p| {
                let inner = InlineCtxt { in_link: true, ..ctxt.inner() };
                p.many1(|p| p.inline_fn(inner));
                if p.has_err {
                    return;
                }
                p.str_token("]");
                if !p.has_err {
                    p.link_target_fn(ctxt.tail);
                }
            });
        });
    }

    fn footnote_fn(&mut self, ctxt: InlineCtxt) {
        self.node(self.vk.inline_footnote, |p| {
            p.atomic(|p| {
                if ctxt.in_link {
                    p.push(Stx::Missing);
                    p.has_err = true;
                    return;
                }
                p.str_token("[^");
            });
            if p.has_err {
                return;
            }
            p.recover_line_at_err_pos(|p| {
                p.node(p.vk.verso_ref, |p| p.as_token(|p| p.ref_name_fn(), |_| {}));
                if p.has_err {
                    return;
                }
                p.close_ref_name_with("]");
                if !p.has_err {
                    p.with_trailing(|p| p.run_tail_ws(ctxt.tail));
                }
            });
        });
    }

    fn image_fn(&mut self, tail: TailWs) {
        self.node(self.vk.inline_image, |p| {
            p.atomic(|p| p.str_token("!["));
            if p.has_err {
                return;
            }
            p.recover_skip(|p| {
                p.node(p.vk.verso_image_alt, |p| {
                    p.as_token(|p| p.take_until_esc(|ch| ch == ']' || ch == '\n'), |_| {});
                });
                if p.has_err {
                    return;
                }
                p.str_token("]");
                if !p.has_err {
                    p.link_target_fn(tail);
                }
            });
        });
    }

    fn role_fn(&mut self, ctxt: InlineCtxt) {
        self.node(self.vk.inline_role, |p| {
            let base = p.stack_size();
            p.atomic(|p| p.ch_token('{'));
            if p.has_err {
                return;
            }
            p.recover_at_err_pos(
                |p| {
                    p.with_trailing(|p| p.eat_spaces());
                    if p.has_err {
                        return;
                    }
                    p.name_and_args_fn(TailWs::EatSpaces, Closes::Brace);
                    if p.has_err {
                        return;
                    }
                    p.ws_fallback(|p| p.eat_spaces(), base);
                    if p.has_err {
                        return;
                    }
                    // `rawFn` for `}`
                    let start = p.pos;
                    if p.at_end(start) {
                        p.has_err = true;
                    } else if p.src.as_bytes()[start as usize] == b'}' {
                        let stop = start + 1;
                        p.pos = stop;
                        p.push(Stx::Atom(
                            Info::Orig { lead: start, pos: start, trail: stop, end: stop },
                            "}".into(),
                        ));
                    } else {
                        p.push(Stx::Missing);
                        p.has_err = true;
                    }
                },
                |p| {
                    p.atomic(|p| {
                        p.ignore(|p| {
                            let bytes = p.src.as_bytes();
                            let end = p.end as usize;
                            let mut i = p.pos as usize;
                            while i < end && !matches!(bytes[i], b'}' | b'\n') {
                                i += 1;
                            }
                            p.pos = i as u32;
                        });
                        if !p.has_err {
                            p.ch_token('}');
                        }
                    });
                },
            );
            if p.has_err {
                p.recover_pending_error(|p| {
                    p.ignore(|p| p.skip_to_newline());
                    if !p.has_err {
                        let empty = Stx::Node(Info::None, p.k.null, Rc::from([]));
                        p.push(empty.clone());
                        p.push(empty.clone());
                        p.push(empty);
                    }
                });
                return;
            }
            p.orelse(
                |p| {
                    p.atomic(|p| p.node(p.k.null, |p| p.expect_ch_token('[')));
                    if p.has_err {
                        return;
                    }
                    p.recover_eol_at_err_pos(|p| {
                        p.many(|p| p.inline_fn(ctxt.inner()));
                        if p.has_err {
                            return;
                        }
                        p.node(p.k.null, |p| {
                            p.expect_ch_token(']');
                            if !p.has_err {
                                p.with_trailing(|p| p.run_tail_ws(ctxt.tail));
                            }
                        });
                    });
                },
                |p| {
                    p.atomic(|p| {
                        let empty = Stx::Node(Info::None, p.k.null, Rc::from([]));
                        p.push(empty.clone());
                        p.node(p.k.null, |p| p.delimited_inline_fn(ctxt));
                        if !p.has_err {
                            p.push(empty);
                        }
                    });
                },
            );
        });
    }

    fn delimited_inline_fn(&mut self, ctxt: InlineCtxt) {
        if self.at_end(self.pos) {
            self.has_err = true;
            return;
        }
        match self.src.as_bytes()[self.pos as usize] {
            b'_' => self.emph_like(self.vk.inline_emph, self.vk.emph_delimiter, '_', false, ctxt),
            b'*' => self.emph_like(self.vk.inline_bold, self.vk.bold_delimiter, '*', true, ctxt),
            b'`' => self.code_fn(ctxt),
            b'$' => self.math_fn(ctxt),
            b'{' => self.role_fn(ctxt),
            b'!' => self.image_fn(ctxt.tail),
            b'[' => self.orelse(|p| p.link_fn(ctxt), |p| p.footnote_fn(ctxt)),
            _ => {
                // Every alternative fails at `self.pos` without consuming.
                self.has_err = true;
            }
        }
    }

    fn inline_fn(&mut self, ctxt: InlineCtxt) {
        self.orelse(
            |p| p.text_fn(ctxt),
            |p| p.orelse(|p| p.linebreak_fn(ctxt), |p| p.delimited_inline_fn(ctxt)),
        );
    }

    fn text_line_fn(&mut self, ctxt: InlineCtxt, record_trailing: bool) {
        if !record_trailing {
            self.many1(|p| p.inline_fn(ctxt));
            return;
        }
        let ctxt = InlineCtxt { tail: TailWs::BlockTailWs(ctxt.allow_newlines), ..ctxt };
        let ini_sz = self.stack_size();
        let mut first = true;
        loop {
            let it_sz = self.stack_size();
            let it_pos = self.pos;
            let it_rec = self.recovered.len();
            self.inline_fn(ctxt);
            if self.has_err {
                if self.pos == it_pos && !first {
                    self.restore(it_sz, it_pos);
                }
                break;
            }
            if self.pos == it_pos {
                self.push(Stx::Missing);
                self.has_err = true;
                break;
            }
            first = false;
            if self.recovered.len() == it_rec {
                if self.at_end(self.pos) {
                    break;
                } else if self.src.as_bytes()[self.pos as usize] == b'\n' {
                    if ctxt.allow_newlines {
                        self.node(self.vk.inline_linebreak, |p| {
                            p.as_token(|p| p.skip_ch('\n'), |p| p.eat_spaces());
                        });
                    } else {
                        break;
                    }
                } else if self.consumed_line_end() {
                    break;
                }
            } else if self.consumed_line_end() {
                break;
            }
        }
        self.mk_node(self.k.null, ini_sz);
    }

    // ---- Blocks ----

    fn block_trailing_ws(&mut self, ctxt: BlockCtxt) {
        if ctxt.record_trailing {
            self.line_tail_ws();
        }
    }

    fn block_sep_fallback(&mut self, base: usize) {
        if !self.recovered.is_empty() {
            self.ws_fallback(|p| p.line_tail_ws(), base);
        }
    }

    fn list_item_fn(&mut self, ctxt: BlockCtxt, style: ListStyle) {
        self.node(self.vk.list_item, |p| {
            p.after_marker(
                |p| {
                    p.check_indent_eq();
                    if p.has_err {
                        return;
                    }
                    match style {
                        ListStyle::Ordered(ty) => p.ordered_list_marker(ty),
                        ListStyle::Unordered(ty) => p.unordered_list_marker(ty),
                    }
                    if p.has_err {
                        return;
                    }
                    if p.at_end(p.pos)
                        || !matches!(p.src.as_bytes()[p.pos as usize], b' ' | b'\n')
                    {
                        p.has_err = true;
                    }
                },
                |p| p.line_tail_ws(),
                |p| p.blocks_fn(ctxt),
            );
        });
    }

    fn desc_item_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.desc_item, |p| {
            let base = p.stack_size();
            p.after_marker(
                |p| {
                    p.check_indent_eq();
                    if p.has_err {
                        return;
                    }
                    p.as_token(|p| p.ch_token(':'), |_| {});
                    if p.has_err {
                        return;
                    }
                    if p.at_end(p.pos) || p.src.as_bytes()[p.pos as usize] != b' ' {
                        p.has_err = true;
                    }
                },
                |p| p.eat_spaces(),
                |p| {
                    p.text_line_fn(InlineCtxt::with_base(ctxt.base_column), true);
                    if p.has_err {
                        return;
                    }
                    p.ws_fallback(|p| p.line_tail_ws(), base);
                    if p.has_err {
                        return;
                    }
                    p.recover_skip(|p| {
                        p.check_indent_ge();
                        if !p.has_err {
                            p.blocks1_fn(ctxt);
                        }
                    });
                    if p.need_lean_fallback || p.has_err {
                        return;
                    }
                    p.ws_fallback(|p| p.line_tail_ws(), base);
                },
            );
        });
    }

    fn blockquote_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_blockquote, |p| {
            let base = p.stack_size();
            p.after_marker(
                |p| p.ch_token('>'),
                |p| p.eat_spaces(),
                |p| p.blocks_fn(ctxt),
            );
            if p.need_lean_fallback || p.has_err {
                return;
            }
            p.ws_fallback(
                |p| {
                    if !p.consumed_line_end() {
                        p.eat_spaces();
                        p.opt_nl_ws(|p| p.block_trailing_ws(ctxt));
                    }
                },
                base,
            );
        });
    }

    fn unordered_list_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_ul, |p| {
            let ini_pos = p.pos;
            let ini_sz = p.stack_size();
            p.only_block_openers();
            if !p.has_err {
                p.check_indent_ge();
            }
            let marker_pos = p.pos;
            if p.has_err {
                p.pos = ini_pos;
                p.shrink_stack(ini_sz);
                return;
            }
            if p.at_end(p.pos) {
                p.pos = ini_pos;
                p.shrink_stack(ini_sz);
                p.has_err = true;
                return;
            }
            let ty = match p.src.as_bytes()[p.pos as usize] {
                b'*' => UnorderedListType::Asterisk,
                b'-' => UnorderedListType::Dash,
                b'+' => UnorderedListType::Plus,
                _ => {
                    p.pos = ini_pos;
                    p.has_err = true;
                    return;
                }
            };
            p.pos += 1;
            if p.at_end(p.pos) || !matches!(p.src.as_bytes()[p.pos as usize], b' ' | b'\n') {
                p.pos = ini_pos;
                p.has_err = true;
                return;
            }
            p.shrink_stack(ini_sz);
            p.pos = marker_pos;
            p.with_position_at(Some(marker_pos), |p| {
                p.many1(|p| p.list_item_fn(ctxt, ListStyle::Unordered(ty)));
            });
        });
    }

    fn ordered_list_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_ol, |p| {
            let ini_pos = p.pos;
            let ini_sz = p.stack_size();
            p.only_block_openers();
            if !p.has_err {
                p.check_indent_ge();
            }
            if p.has_err {
                p.pos = ini_pos;
                p.shrink_stack(ini_sz);
                return;
            }
            let num_pos = p.pos;
            let bytes = p.src.as_bytes();
            let end = p.end as usize;
            let mut i = num_pos as usize;
            while i < end && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i == num_pos as usize || i >= end {
                p.pos = ini_pos;
                p.shrink_stack(ini_sz);
                p.has_err = true;
                return;
            }
            let ty = match bytes[i] {
                b'.' => OrderedListType::NumDot,
                b')' => OrderedListType::ParenAfter,
                _ => {
                    p.pos = ini_pos;
                    p.has_err = true;
                    return;
                }
            };
            i += 1;
            if i >= end || !matches!(bytes[i], b' ' | b'\n') {
                p.pos = ini_pos;
                p.has_err = true;
                return;
            }
            p.shrink_stack(ini_sz);
            p.pos = num_pos;
            p.with_position_at(Some(num_pos), |p| {
                p.many1(|p| p.list_item_fn(ctxt, ListStyle::Ordered(ty)));
            });
        });
    }

    fn definition_list_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_dl, |p| {
            p.atomic(|p| {
                p.only_block_openers();
                if p.has_err {
                    return;
                }
                let i = p.pos as usize;
                let end = p.end as usize;
                let bytes = p.src.as_bytes();
                if i + 1 >= end || bytes[i] != b':' || bytes[i + 1] != b' ' {
                    p.has_err = true;
                }
            });
            if p.has_err {
                return;
            }
            let here = p.pos;
            p.with_position_at(Some(here), |p| {
                p.many1(|p| p.desc_item_fn(ctxt));
            });
        });
    }

    fn blank_inline(&self, stx: &Stx) -> bool {
        if let (Some(a), Some(b)) = (stx_get_head_pos(stx), stx_get_tail_end(stx)) {
            a <= b && self.src[a as usize..b as usize].chars().all(is_whitespace)
        } else {
            false
        }
    }

    fn para_fn(&mut self, ctxt: BlockCtxt) {
        let base = self.stack_size();
        let start_pos = self.pos;
        let check_opener = self.at_block_start();
        self.node(self.vk.block_para, |p| {
            if check_opener && p.matches_block_opener_at(p.pos as usize) {
                p.push(Stx::Missing);
                p.has_err = true;
                return;
            }
            p.text_line_fn(InlineCtxt::with_base(ctxt.base_column), ctxt.record_trailing);
            if p.has_err {
                return;
            }
            // `guardContent`: fail if all pushed inlines are whitespace-only.
            let mut has_content = false;
            for elem in &p.stack[p.drop + base..] {
                match elem {
                    Stx::Node(_, k, args) if *k == p.k.null => {
                        if args.iter().any(|inl| !p.blank_inline(inl)) {
                            has_content = true;
                            break;
                        }
                    }
                    other => {
                        if !p.blank_inline(other) {
                            has_content = true;
                            break;
                        }
                    }
                }
            }
            if !has_content {
                p.restore(base, start_pos);
                p.has_err = true;
            }
        });
    }

    fn header_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_header, |p| {
            if let Some(saved) = p.saved_pos
                && p.position(saved).1 > ctxt.base_column
            {
                p.has_err = true;
                return;
            }
            let marker_pos = p.pos;
            p.bol(ctxt);
            if p.has_err {
                return;
            }
            p.node(p.vk.header_marker, |p| {
                p.as_token(
                    |p| {
                        let bytes = p.src.as_bytes();
                        let end = p.end as usize;
                        let mut i = p.pos as usize;
                        while i < end && bytes[i] == b'#' {
                            i += 1;
                        }
                        if i == p.pos as usize {
                            if !p.at_end(p.pos) {
                                p.push(Stx::Missing);
                            }
                            p.has_err = true;
                        } else {
                            p.pos = i as u32;
                        }
                    },
                    |p| {
                        p.skip_ch(' ');
                        if !p.has_err {
                            p.eat_spaces();
                        }
                    },
                );
            });
            if p.has_err {
                return;
            }
            if !p.at_base_column(ctxt, marker_pos) {
                p.pop();
                p.has_err = true;
                return;
            }
            // `lookaheadFn (expectFn (· != '\n') "header text")`
            if p.at_end(p.pos) {
                p.has_err = true;
                return;
            }
            if p.src.as_bytes()[p.pos as usize] == b'\n' {
                p.push(Stx::Missing);
                p.has_err = true;
                return;
            }
            p.text_line_fn(
                InlineCtxt { allow_newlines: false, ..InlineCtxt::with_base(ctxt.base_column) },
                ctxt.record_trailing,
            );
        });
    }

    fn code_block_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_codeblock, |p| {
            let base = p.stack_size();
            let col = p.current_column();
            let fence_pos = p.pos;
            p.with_position_at(Some(fence_pos), |p| {
                p.atomic(|p| {
                    p.node(p.vk.code_block_fence, |p| {
                        p.as_token(
                            |p| {
                                let bytes = p.src.as_bytes();
                                let end = p.end as usize;
                                let mut i = p.pos as usize;
                                while i < end && bytes[i] == b'`' {
                                    i += 1;
                                }
                                if i - p.pos as usize >= 3 {
                                    p.pos = i as u32;
                                } else {
                                    p.has_err = true;
                                }
                            },
                            |p| {
                                p.eat_spaces();
                                p.opt_nl_ws(|p| p.eat_indent(col));
                            },
                        );
                    });
                });
                if p.has_err {
                    return;
                }
                let fence_width = match p.stack.last() {
                    Some(Stx::Node(_, _, args)) => match args.first() {
                        Some(Stx::Atom(Info::Orig { .. }, val)) => val.len(),
                        _ => {
                            p.has_err = true;
                            return;
                        }
                    },
                    _ => {
                        p.has_err = true;
                        return;
                    }
                };
                p.recover_unindent(col, |p| {
                    p.optional(|p| {
                        p.name_and_args_fn(TailWs::EatSpacesOptNlIndent(col), Closes::None)
                    });
                    if p.has_err {
                        return;
                    }
                    if !p.consumed_line_end() {
                        p.ws_fallback(
                            |p| {
                                p.ignore(|p| p.recover_eol_at_err_pos(|p| p.newline_or_unexpected()));
                                if !p.has_err {
                                    p.eat_indent(col);
                                }
                            },
                            base,
                        );
                    }
                    if p.has_err {
                        return;
                    }
                    p.node(p.vk.verso_code_block, |p| {
                        p.many(|p| {
                            p.orelse(
                                |p| {
                                    // `blankCodeLine col`
                                    p.atomic(|p| {
                                        p.node(p.vk.verso_code_line, |p| {
                                            p.as_token(
                                                |p| {
                                                    p.eat_spaces();
                                                    p.nl();
                                                },
                                                |p| p.eat_indent(col),
                                            );
                                        });
                                    });
                                },
                                |p| {
                                    // `codeFrom col fenceWidth`
                                    p.atomic(|p| {
                                        p.bol(ctxt);
                                        if p.has_err {
                                            return;
                                        }
                                        p.lookahead(|p| {
                                            p.ignore(|p| {
                                                p.eat_spaces();
                                                p.check_indent_ge();
                                                if p.has_err {
                                                    return;
                                                }
                                                let bytes = p.src.as_bytes();
                                                let end = p.end as usize;
                                                let mut j = p.pos as usize;
                                                while j < end && bytes[j] == b'`' {
                                                    j += 1;
                                                }
                                                if j - p.pos as usize >= fence_width {
                                                    p.push(Stx::Missing);
                                                    p.has_err = true;
                                                }
                                            });
                                        });
                                    });
                                    if p.has_err {
                                        return;
                                    }
                                    p.node(p.vk.verso_code_line, |p| {
                                        p.as_token(
                                            |p| {
                                                p.skip_to_newline();
                                                p.nl();
                                            },
                                            |p| p.eat_indent(col),
                                        );
                                    });
                                },
                            );
                        });
                    });
                    if p.has_err {
                        return;
                    }
                    p.unterminated_at_end();
                    if p.has_err {
                        return;
                    }
                    // `closeFence`
                    p.bol(ctxt);
                    if p.has_err {
                        return;
                    }
                    p.eat_spaces();
                    p.check_indent_eq();
                    if p.has_err {
                        return;
                    }
                    p.atomic(|p| {
                        p.node(p.vk.code_block_fence, |p| {
                            p.as_token(
                                |p| {
                                    for _ in 0..fence_width {
                                        p.skip_ch('`');
                                        if p.has_err {
                                            return;
                                        }
                                    }
                                },
                                |_| {},
                            );
                        });
                    });
                    if p.has_err {
                        return;
                    }
                    if !p.at_end(p.pos) && p.src.as_bytes()[p.pos as usize] == b'`' {
                        p.push(Stx::Missing);
                        p.has_err = true;
                        return;
                    }
                    p.with_trailing(|p| {
                        p.eat_spaces();
                        p.ignore(|p| p.line_end());
                        if !p.has_err {
                            p.block_trailing_ws(ctxt);
                        }
                    });
                });
            });
        });
    }

    fn directive_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_directive, |p| {
            let base = p.stack_size();
            p.atomic(|p| {
                p.node(p.vk.directive_delimiter, |p| {
                    p.as_token(
                        |p| {
                            let bytes = p.src.as_bytes();
                            let end = p.end as usize;
                            let mut i = p.pos as usize;
                            while i < end && bytes[i] == b':' {
                                i += 1;
                            }
                            if i - p.pos as usize >= 3 {
                                p.pos = i as u32;
                            } else {
                                p.has_err = true;
                            }
                        },
                        |_| {},
                    );
                });
                if p.has_err {
                    return;
                }
                // `guardOpenerSize`
                let delim_len = match p.stack.last() {
                    Some(Stx::Node(_, _, args)) => match args.first() {
                        Some(Stx::Atom(_, s)) => s.len(),
                        _ => {
                            p.has_err = true;
                            return;
                        }
                    },
                    _ => {
                        p.has_err = true;
                        return;
                    }
                };
                if let Some(m) = ctxt.max_directive
                    && delim_len >= m
                {
                    p.has_err = true;
                    return;
                }
                p.with_trailing(|p| p.eat_spaces());
                if p.has_err {
                    return;
                }
                let stubs = [Stx::Missing, Stx::Node(Info::None, p.k.null, Rc::from([]))];
                p.recover_eol_with_at_err_pos(&stubs, |p| {
                    p.name_and_args_fn(TailWs::EatSpacesOptNlLineTail, Closes::None);
                    if p.has_err {
                        return;
                    }
                    if !p.consumed_line_end() {
                        p.ws_fallback(|p| p.ignore(|p| p.newline_or_unexpected()), base);
                    }
                });
            });
            if p.has_err {
                return;
            }
            p.ws_fallback(|p| p.line_tail_ws(), base);
            if p.has_err {
                return;
            }
            // `withDelimiterAt 2`
            let sz = p.stack_size();
            if sz < 3 {
                p.has_err = true;
                return;
            }
            let (delim_pos, delim_len) = match p.stack_get(sz - 3) {
                Stx::Node(_, _, args) => match args.first() {
                    Some(Stx::Atom(Info::Orig { pos, .. }, s)) if s.bytes().all(|b| b == b':') => {
                        (*pos, s.len())
                    }
                    Some(Stx::Missing) => {
                        p.push(Stx::Missing);
                        return;
                    }
                    _ => {
                        p.has_err = true;
                        return;
                    }
                },
                Stx::Missing => {
                    p.push(Stx::Missing);
                    return;
                }
                _ => {
                    p.has_err = true;
                    return;
                }
            };
            p.with_position_at(Some(delim_pos), |p| {
                p.blocks_fn(BlockCtxt { max_directive: Some(delim_len), ..ctxt });
                if p.need_lean_fallback || p.has_err {
                    return;
                }
                p.recover_here_with(&[Stx::Missing], |p| {
                    p.unterminated_at_end();
                    if p.has_err {
                        return;
                    }
                    p.bol_then(ctxt, |p| {
                        p.check_indent_eq();
                        if p.has_err {
                            return;
                        }
                        p.node(p.vk.directive_delimiter, |p| {
                            p.as_token(
                                |p| {
                                    let bytes = p.src.as_bytes();
                                    let end = p.end as usize;
                                    let start = p.pos as usize;
                                    if start + delim_len <= end
                                        && bytes[start..start + delim_len]
                                            .iter()
                                            .all(|&b| b == b':')
                                    {
                                        p.pos = (start + delim_len) as u32;
                                    } else {
                                        p.has_err = true;
                                    }
                                },
                                |_| {},
                            );
                        });
                        if p.has_err {
                            return;
                        }
                        if !p.at_end(p.pos) && p.src.as_bytes()[p.pos as usize] == b':' {
                            p.push(Stx::Missing);
                            p.has_err = true;
                            return;
                        }
                        p.with_trailing(|p| {
                            p.eat_spaces();
                            p.ignore(|p| p.line_end());
                            if !p.has_err {
                                p.block_trailing_ws(ctxt);
                            }
                        });
                    });
                });
            });
        });
    }

    fn block_command_fn(&mut self, ctxt: BlockCtxt) {
        let ini_pos = self.pos;
        let ini_sz = self.stack_size();
        let ini_rec = self.recovered.len();
        self.atomic(|p| p.ch_token('{'));
        if !self.has_err {
            self.with_trailing(|p| p.eat_spaces());
        }
        if !self.has_err {
            self.name_and_args_fn(TailWs::EatSpaces, Closes::Brace);
        }
        if !self.has_err {
            self.name_arg_whitespace();
        }
        if !self.has_err {
            self.ch_token('}');
        }
        if !self.has_err {
            self.with_trailing(|p| {
                p.eat_spaces();
                p.ignore(|p| p.line_end());
                if !p.has_err {
                    p.block_trailing_ws(ctxt);
                }
            });
        }
        if self.has_err {
            self.pos = ini_pos;
            self.recovered.truncate(ini_rec);
        } else {
            self.mk_node(self.vk.block_command, ini_sz);
        }
    }

    fn bracketed_name_at(&self, start: usize) -> bool {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = start;
        if i >= end || bytes[i] != b'[' {
            return false;
        }
        i += 1;
        if i >= end || bytes[i] == b'^' {
            return false;
        }
        while i < end {
            match bytes[i] {
                b'\n' => return false,
                b']' => return i + 1 < end && bytes[i + 1] == b':',
                _ => i += 1,
            }
        }
        false
    }

    fn link_ref_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_link_ref, |p| {
            // `atLineStart`
            if !p.at_bol(ctxt) {
                let mut i = p.pos as usize;
                let bytes = p.src.as_bytes();
                let end = p.end as usize;
                while i < end && bytes[i] == b' ' {
                    i += 1;
                }
                if !p.bracketed_name_at(i) {
                    p.has_err = true;
                    return;
                }
                p.eat_spaces();
                p.ch_token('[');
                p.has_err = true;
                return;
            }
            if !p.bracketed_name_at(p.pos as usize) {
                p.has_err = true;
                return;
            }
            p.ch_token('[');
            if p.has_err {
                return;
            }
            p.recover_line_at_err_pos(|p| {
                p.node(p.vk.verso_ref, |p| p.as_token(|p| p.ref_name_fn(), |_| {}));
                if p.has_err {
                    return;
                }
                p.close_ref_name_with("]:");
                if p.has_err {
                    return;
                }
                p.with_trailing(|p| p.eat_spaces());
                if p.has_err {
                    return;
                }
                p.node(p.vk.verso_link_ref_url, |p| {
                    p.as_token(
                        |p| {
                            let bytes = p.src.as_bytes();
                            let end = p.end as usize;
                            let mut i = p.pos as usize;
                            let mut stop = i;
                            while i < end && bytes[i] != b'\n' {
                                let b = bytes[i];
                                let next = i + if b < 0x80 {
                                    1
                                } else {
                                    p.src[i..].chars().next().unwrap().len_utf8()
                                };
                                if b != b' ' {
                                    stop = next;
                                }
                                i = next;
                            }
                            p.pos = stop as u32;
                        },
                        |p| {
                            p.eat_spaces();
                            p.ignore(|p| p.line_end());
                            if !p.has_err {
                                p.block_trailing_ws(ctxt);
                            }
                        },
                    );
                });
            });
        });
    }

    fn footnote_ref_fn(&mut self, ctxt: BlockCtxt) {
        self.node(self.vk.block_footnote_ref, |p| {
            p.atomic(|p| {
                p.bol(ctxt);
                if p.has_err {
                    return;
                }
                p.str_token("[^");
                if p.has_err {
                    return;
                }
                p.node(p.vk.verso_ref, |p| p.as_token(|p| p.ref_name_fn(), |_| {}));
                if p.has_err {
                    return;
                }
                p.str_token("]:");
            });
            if p.has_err {
                return;
            }
            p.with_trailing(|p| p.eat_spaces());
            if p.has_err {
                return;
            }
            if p.matches_block_opener_at(p.pos as usize) {
                p.push(Stx::Missing);
                p.has_err = true;
                return;
            }
            p.check_indent_ge();
            if !p.has_err {
                p.text_line_fn(InlineCtxt::with_base(ctxt.base_column), ctxt.record_trailing);
            }
        });
    }

    fn metadata_block_fn(&mut self) {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        while i < end && bytes[i] == b' ' {
            i += 1;
        }
        if i + 2 < end && bytes[i] == b'%' && bytes[i + 1] == b'%' && bytes[i + 2] == b'%' {
            self.need_lean_fallback = true;
        }
        self.has_err = true;
    }

    fn no_tabs(&mut self) {
        let bytes = self.src.as_bytes();
        let end = self.end as usize;
        let mut i = self.pos as usize;
        while i < end && bytes[i] == b' ' {
            i += 1;
        }
        if i < end && bytes[i] == b'\t' {
            let tab_pos = i as u32;
            i += 1;
            let mut keep = i;
            while i < end {
                match bytes[i] {
                    b' ' | b'\t' => i += 1,
                    b'\n' => {
                        i += 1;
                        keep = i;
                    }
                    _ => break,
                }
            }
            self.pos = keep as u32;
            self.recovered.push(tab_pos);
        }
    }

    fn block_fn(&mut self, ctxt: BlockCtxt) {
        self.no_tabs();
        self.check_indent_ge();
        if self.has_err {
            return;
        }
        let base = self.stack_size();
        self.orelse(
            |p| {
                p.orelse(
                    |p| p.block_command_fn(ctxt),
                    |p| {
                        p.orelse(
                            |p| p.unordered_list_fn(ctxt),
                            |p| {
                                p.orelse(
                                    |p| p.ordered_list_fn(ctxt),
                                    |p| {
                                        p.orelse(
                                            |p| p.definition_list_fn(ctxt),
                                            |p| {
                                                p.orelse(
                                                    |p| p.header_fn(ctxt),
                                                    |p| {
                                                        p.orelse(
                                                            |p| p.code_block_fn(ctxt),
                                                            |p| {
                                                                p.orelse(
                                                                    |p| p.directive_fn(ctxt),
                                                                    |p| {
                                                                        p.orelse(
                                                                            |p| p.blockquote_fn(ctxt),
                                                                            |p| {
                                                                                p.orelse(
                                                                                    |p| p.link_ref_fn(ctxt),
                                                                                    |p| {
                                                                                        p.orelse(
                                                                                            |p| p.footnote_ref_fn(ctxt),
                                                                                            |p| p.metadata_block_fn(),
                                                                                        )
                                                                                    },
                                                                                )
                                                                            },
                                                                        )
                                                                    },
                                                                )
                                                            },
                                                        )
                                                    },
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                        )
                    },
                )
            },
            |p| p.para_fn(ctxt),
        );
        if self.need_lean_fallback || self.has_err {
            return;
        }
        if ctxt.record_trailing {
            self.block_sep_fallback(base);
        }
    }

    fn blocks_fn(&mut self, ctxt: BlockCtxt) {
        let base = self.stack_size();
        let elem_ctxt = BlockCtxt { record_trailing: true, ..ctxt };
        self.sep_by(true, true, |p| p.block_fn(elem_ctxt), |p| p.block_sep_fallback(base));
    }

    fn blocks1_fn(&mut self, ctxt: BlockCtxt) {
        let base = self.stack_size();
        let elem_ctxt = BlockCtxt { record_trailing: true, ..ctxt };
        self.sep_by(true, false, |p| p.block_fn(elem_ctxt), |p| p.block_sep_fallback(base));
    }

    fn document(&mut self, block_ctxt: BlockCtxt) {
        let start_pos = self.pos;
        let base = self.stack_size();
        self.with_position_at(None, |p| {
            p.ignore(|p| p.line_tail_ws());
            if p.has_err {
                return;
            }
            p.blocks_fn(block_ctxt);
            if p.need_lean_fallback || p.has_err {
                return;
            }
            p.ws_fallback(|p| p.doc_end_ws(), base);
            if p.has_err {
                return;
            }
            if !p.at_end(p.pos) {
                // `earlyStopErrorFn`: since `versoCommentBodyFn` turns any unconsumed tail
                // (`!c'.atEnd s.pos`) into `parseFailureKind`, setting `has_err = true` here
                // matches its error check without re-parsing.
                p.has_err = true;
            }
        });
        if self.need_lean_fallback || self.has_err {
            return;
        }
        self.mk_node(self.vk.document, base);
        if let Some(doc) = self.stack.last_mut() {
            set_start_leading(start_pos, doc);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::engine::line_starts;

    fn doc_state(src: &str, open_pos: usize, delim: &str) -> St {
        let stop = open_pos + delim.len();
        let mut ws_end = stop;
        for ch in src[stop..].chars() {
            if is_whitespace(ch) {
                ws_end += ch.len_utf8();
            } else {
                break;
            }
        }
        let mut st = St::new(src.len(), ws_end as u32);
        st.stack.push(Stx::Atom(
            Info::Orig {
                lead: open_pos as u32,
                pos: open_pos as u32,
                end: stop as u32,
                trail: ws_end as u32,
            },
            delim.into(),
        ));
        st
    }

    #[test]
    fn native_verso_handles_valid_failure_and_defers_unterminated_and_metadata() {
        let mut names = Names::new();
        let k = Kinds::new(&mut names);
        let vk = VersoKinds::new(&mut names);
        let tokens = TokenTable::default();

        // Valid docstring produces `versoCommentBody` -> `[document, "-/"]`.
        let src = "/-- Hello `code` and _em_. -/ def x := 1";
        let lines = line_starts(src);
        let mut st = doc_state(src, 0, "/--");
        assert!(run_verso_comment_body_with(src, &lines, &k, vk, &mut names, &tokens, &mut st));
        assert!(!st.has_error());
        assert_eq!(st.pos as usize, "/-- Hello `code` and _em_. -/ ".len());
        let body = st.stack.last().unwrap();
        assert_eq!(body.node_kind(), Some(vk.verso_comment_body));
        assert_eq!(body.args()[0].node_kind(), Some(vk.document));

        // Verso syntax error produces `parseFailure` + `"-/"` without setting parser error.
        let bad = "/-- `unclosed -/ def x := 1";
        let lines = line_starts(bad);
        let mut st = doc_state(bad, 0, "/--");
        assert!(run_verso_comment_body_with(bad, &lines, &k, vk, &mut names, &tokens, &mut st));
        assert!(!st.has_error());
        let body = st.stack.last().unwrap();
        assert_eq!(body.args()[0].node_kind(), Some(vk.parse_failure));

        // Metadata blocks and unterminated comments (including trailing `-` or `/`) defer untouched.
        for src in ["/-!\n%%%\nfoo := 1\n%%%\n-/", "/-- unclosed", "/-- x-", "/-- x/", "/-- ok -/ /- x-"] {
            let delim = if src.starts_with("/--") { "/--" } else { "/-!" };
            let lines = line_starts(src);
            let mut st = doc_state(src, 0, delim);
            let init_pos = st.pos;
            let init_len = st.stack.len();
            assert!(
                !run_verso_comment_body_with(src, &lines, &k, vk, &mut names, &tokens, &mut st),
                "expected fallback for {src:?}"
            );
            assert_eq!(st.pos, init_pos);
            assert_eq!(st.stack.len(), init_len);
            assert!(!st.has_error());
        }
    }
}
