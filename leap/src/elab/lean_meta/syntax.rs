//! Syntax and names between the elaborator and Lean objects.
//!
//! Lean's `Syntax`: `missing` (the scalar 0), `node info kind args` (1), `atom info val` (2) and
//! `ident info rawVal val preresolved` (3), each with its `SourceInfo`.
#![forbid(unsafe_code)]
mod find;
#[cfg(test)]
pub(crate) use find::tests::syntax_visit_case;
mod metadata;
pub(super) use metadata::{lean_metadata_syntax, metadata_syntax};
use super::MetaHost;
use crate::core::Core;
use crate::name::{Name, Part};
use crate::syntax::{Info, Node, Pre, Syntax as Stx};
use lean_rt::name::{anonymous, cached_name_num, cached_name_str};
use lean_rt::obj::*;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::view::{Array, List, Nat, Str};
use lean_rt::views::{self as lean, PreresolvedView, SourceInfoView, SyntaxView};

const NO_INFO: usize = 2;

impl<'a> crate::pretty::format::Document<'a> for Ref<'a, lean::Format> {
    fn piece(self) -> Option<crate::pretty::format::Piece<'a, Self>> {
        use crate::pretty::format::{Flatten, Piece};
        use lean::FormatView;
        Some(match self.view() {
            FormatView::Nil => Piece::Nil,
            FormatView::Line => Piece::Line,
            FormatView::Align(a) => Piece::Align(a.force()),
            FormatView::Text(t) => Piece::Text(t.field0().as_str()),
            FormatView::Nest(n) => {
                let indent = n.indent().downcast::<lean_rt::containers::Int>().expect("Std.Format.nest indent");
                Piece::Nest(indent.small()?, n.f())
            }
            FormatView::Append(a) => Piece::Append(a.field0(), a.field1()),
            FormatView::Group(g) => Piece::Group(g.field0(), if g.behavior() == 0 { Flatten::AllOrNone } else { Flatten::Fill }),
            FormatView::Tag(t) => Piece::Tag(t.field1()),
        })
    }
}

lean_rt::prim! {
    /// `Syntax.Traverser.left` is `t.up.down (i - 1)`. The formatter and
    /// parenthesizer visit siblings right to left, leaving a hole at the focus.
    fn syntax_left[C: Core](rt: MetaHost<C>) for lean_rt::overrides::SyntaxLeft => (t) -> Obj<lean::SyntaxTraverser> {
        let Some(parent) = t.borrow().parents().as_slice().last() else { return Ok(t) };
        let Some(i) = t.borrow().idxs().as_slice().last().and_then(|n| n.small()) else {
            // An empty index stack panics in back!, and indices are unbounded Nats.
            return rt.fallback_fn((t,));
        };
        let SyntaxView::Node(node) = parent.view() else { return rt.fallback_fn((t,)) };
        // Preserve Array.markLinear diagnostics when Lean copies any of the arrays.
        if i >= node.args().len() || node.args().is_marked_linear()
            || t.borrow().parents().is_marked_linear() || t.borrow().idxs().is_marked_linear()
        {
            return rt.fallback_fn((t,));
        }
        // Nat subtraction saturates. Restoring and then taking the same
        // child leaves the traverser unchanged if that slot is already missing.
        if i == 0 && matches!(node.args().as_slice()[0].view(), SyntaxView::Missing) {
            return Ok(t);
        }
        let j = i.saturating_sub(1);
        let mut t = t.into_mut();
        let mut cur = t.replace_cur(Obj::<lean::Syntax>::missing());
        t.update_parents(|mut parents| {
            let slot = parents.make_mut().last_mut().expect("nonempty parent stack");
            let parent = std::mem::replace(slot, Obj::<lean::Syntax>::missing());
            let lean::SyntaxMut::Node(mut node) = parent.into_mut() else { unreachable!() };
            node.update_args(|mut args| {
                let children = args.make_mut();
                std::mem::swap(&mut children[i], &mut cur);
                cur = std::mem::replace(&mut children[j], Obj::<lean::Syntax>::missing());
                args
            });
            *slot = node.into_obj();
            parents
        });
        t.set_cur(cur);
        t.update_idxs(|mut idxs| {
            *idxs.make_mut().last_mut().expect("nonempty index stack") = Obj::small(j);
            idxs
        });
        Ok(t.into_obj())
    }
}

/// `Formatter.concat` folds the documents pushed after `start` in stack order,
/// prepending each to the accumulated document. Even an empty suffix produces
/// one document. A formatter can replace the stack with a shorter one.
fn concat_stack(mut stack: Obj<Array<lean::Format>>, start: usize) -> Obj<Array<lean::Format>> {
    let len = stack.borrow().len();
    if len == start + 1 && !stack.borrow().is_marked_linear() {
        return stack;
    }
    let mut doc = Obj::<lean::Format>::nil();
    for piece in stack.borrow().as_slice().iter().skip(start) {
        doc = if matches!(doc.borrow().view(), lean::FormatView::Nil) {
            (*piece).to_owned()
        } else {
            Obj::<lean::Format>::append((*piece).to_owned(), doc)
        };
    }
    for _ in start..len {
        stack = stack.pop();
    }
    stack.push(doc)
}

lean_rt::prim! {
    /// Fold directly over the formatter stack, without extracting a temporary array.
    fn formatter_concat[C: Core](rt: MetaHost<C>) for lean_rt::overrides::FormatterConcat => (x, ctx, state, core, cs, _w) -> Obj<lean::EstOut<Any, Any, Any>> {
        let start = state.with_value(rt, |s| s.stack().len());
        let out: Obj<lean::EstOut<Any, Any, Any>> = rt.apply_obj(x, [
            ctx.to_owned(), state.erase().to_owned(), core.erase().to_owned(), cs.erase().to_owned(), Obj::scalar(0),
        ])?;
        if out.borrow().error().is_some() {
            return Ok(out);
        }
        // Keep getStack and setStack separate for concurrent readers and preserve
        // Array.markLinear diagnostics when the stack has a linearity mark.
        let prepared = state.with_value(rt, |s| {
            let stack = s.stack();
            (state.erase().is_shared_cell() || stack.is_marked_linear()).then(|| concat_stack(stack.to_owned(), start))
        });
        state.modify(rt, |s| {
            let mut s = s.into_mut();
            if let Some(stack) = prepared {
                s.set_stack(stack);
            } else {
                s.update_stack(|stack| concat_stack(stack, start));
            }
            (s.into_obj(), ())
        })?;
        Ok(out)
    }
}

lean_rt::prim! {
    /// `Std.Format.pretty` borrows the document until layout is complete.
    fn format_pretty[C: Core](rt: MetaHost<C>) for lean_rt::overrides::FormatPretty => (f, width, indent, column) -> Obj<Str> {
        if let (Some(w), Some(i), Some(c)) = (width.to_machine(), indent.borrow().to_machine(), column.borrow().to_machine())
            && let Some(s) = crate::pretty::format::pretty(f.borrow(), w, i, c)
        {
            return Ok(Obj::string_of(&s));
        }
        rt.fallback_fn((f, width, indent, column))
    }
}

lean_rt::prim! {
    /// `String.Slice.trimAscii` trims the start first, so an all-whitespace slice
    /// ends up empty at its original end. All four whitespace characters are single bytes.
    fn trim_ascii[C: Core](rt: MetaHost<C>) for lean_rt::overrides::TrimAscii => (s) -> Obj<lean::StringSlice> {
        use crate::parse::chars::is_whitespace;
        let slice = s.borrow();
        rt.observe_str(slice.str().addr());
        let bytes = slice.str().bytes();
        let start = slice.start_inclusive().small().expect("slice start fits the string");
        let end = slice.end_exclusive().small().expect("slice end fits the string");
        let (mut lo, mut hi) = (start, end);
        while lo < hi && is_whitespace(char::from(bytes[lo])) {
            lo += 1;
        }
        while lo < hi && is_whitespace(char::from(bytes[hi - 1])) {
            hi -= 1;
        }
        if (lo, hi) == (start, end) {
            return Ok(s);
        }
        let mut s = s.into_mut();
        s.set_start_inclusive(Obj::small(lo));
        s.set_end_exclusive(Obj::small(hi));
        Ok(s.into_obj())
    }
}

lean_rt::prim! {
    /// `FileMap.ofString (s)`.
    fn file_map[C: Core](rt: MetaHost<C>) for lean_rt::overrides::FileMapOfString => (s) -> Obj<lean::FileMap> {
        if let Some((cached_s, cached_fm)) = &rt.host.parsing.file_map_cache
            && cached_s.borrow().addr() == s.borrow().addr()
        {
            return Ok(cached_fm.clone());
        }
        let fm = file_map_of(s.clone());
        rt.host.parsing.file_map_cache = Some((s, fm.clone()));
        Ok(fm)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(syntax_left::<C>());
    rt.over_sig(formatter_concat::<C>());
    rt.over_sig(find::has_missing::<C>());
    rt.over_sig(find::global_attribute_in::<C>());
    rt.over_sig(find::find::<C>());
    rt.over_sig(file_map::<C>());
    rt.over_sig(trim_ascii::<C>());
    rt.over_sig(format_pretty::<C>());
}

/// The `FileMap` of `source`. Lean strings contain UTF-8: every newline byte is a complete character, and its
/// successor is a raw position.
fn file_map_of(source: Obj<Str>) -> Obj<lean::FileMap> {
    let bytes = source.borrow().bytes();
    let mut positions = vec![Obj::<Nat>::small(0)];
    positions.extend(bytes.iter().enumerate().filter(|&(_, &b)| b == b'\n').map(|(i, _)| Obj::small(i + 1)));
    positions.push(Obj::small(bytes.len()));
    Obj::<lean::FileMap>::new(source, Obj::array_of(positions.into_iter()))
}

pub(super) fn is_name_path(mut cur: Ref<'_, lean::Name>, parts: &[&[u8]]) -> bool {
    for &part in parts.iter().rev() {
        match cur.view() {
            lean::NameView::Str(s) if s.str().bytes() == part => cur = s.pre(),
            _ => return false,
        }
    }
    cur.is_scalar()
}

/// The Lean name of a native name (persistent, cached).
pub(super) fn lean_name_ref<C: Core>(h: &mut MetaHost<C>, n: Name) -> Ref<'static, lean::Name> {
    if n.is_anon() {
        return anonymous();
    }
    if let Some(&o) = h.names.get(&n.0) {
        return o;
    }
    let mut chain: smallvec::SmallVec<[(Name, Part); 8]> = smallvec::SmallVec::new();
    let mut cur = n;
    let mut base = loop {
        if cur.is_anon() {
            break anonymous();
        }
        if let Some(&o) = h.names.get(&cur.0) {
            break o;
        }
        let names = &h.elab_held().m.st_ref().names;
        let pre = names.prefix(cur);
        let part = names.part(cur);
        chain.push((cur, part));
        cur = pre;
    };
    let all_stable = !h.elab_held().m.st_ref().names.is_reader();
    for &(cur_name, part) in chain.iter().rev() {
        let names = &h.elab_held().m.st_ref().names;
        let o = match part {
            Part::Str(s) => cached_name_str(base, names.sym_str(s)),
            Part::Num(k) => cached_name_num(base, k as usize),
        };
        if all_stable || names.is_stable(cur_name) {
            h.names.insert(cur_name.0, o);
        }
        base = o;
    }
    base
}

/// An owned reference to the Lean name of `n` held in the host's name cache.
pub(super) fn lean_name_owned<C: Core>(h: &mut MetaHost<C>, n: Name) -> Obj<lean::Name> {
    lean_name_ref(h, n).to_owned()
}

/// The size of `MetaHost`'s name memos, direct-mapped tables: 4096 entries each.
pub(super) const NAME_MEMO_BITS: u32 = 12;

/// Intern a borrowed Lean name in the elaborator's name store: `name` is a `Lean.Name`, at its view's type or erased.
///
/// A persistent object is never freed (a stock import's image read for the interfaces of its compiled code apart,
/// whose objects never reach here: [`super::stock_ir_heads`]), so its address names it for the run (in
/// `persistent_name_memo`, else `native_names`); any other is found by its cached hash in `name_memo` when the entry
/// there has its components.
pub(super) fn native_name_ref<C: Core, T: lean_rt::obj::Erasable>(h: &mut MetaHost<C>, name: Ref<'_, T>) -> Name {
    let o = name.erase();
    if o.is_scalar() {
        return Name::ANON;
    }
    let persistent = o.is_persistent();
    let address = o.addr();
    let persistent_slot = address.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (usize::BITS - NAME_MEMO_BITS);
    if persistent {
        let (memo_address, memo) = h.persistent_name_memo[persistent_slot];
        if memo_address == address {
            return memo;
        }
        if let Some(&n) = h.native_names.get(&address) {
            h.persistent_name_memo[persistent_slot] = (address, n);
            return n;
        }
    }
    let hash = if matches!(o.tag(), 1 | 2) { o.scalar_field::<u64>(2, 0) } else { 1723 };
    let slot = hash as usize & ((1 << NAME_MEMO_BITS) - 1);
    let (memo_hash, memo) = h.name_memo[slot];
    if memo_hash == hash && !memo.is_anon() && same_name(&h.elab_held().m.st_ref().names, memo, o) {
        return memo;
    }
    let n = match o.tag() {
        1 => {
            let pre = native_name_ref(h, o.field(0));
            h.elab_held().m.st().names.str(pre, o.field(1).str())
        }
        2 => {
            let pre = native_name_ref(h, o.field(0));
            let k = o.field(1);
            let num = if k.is_scalar() {
                k.unbox() as u64
            } else {
                k.downcast::<lean_rt::view::Nat>().expect("a Lean.Name numeric component").to_u64_wrapping()
            };
            h.elab_held().m.st().names.num(pre, num)
        }
        _ => Name::ANON,
    };
    if !h.elab_held().m.st_ref().names.is_stable(n) {
        return n;
    }
    if persistent {
        h.native_names.insert(address, n);
        h.persistent_name_memo[persistent_slot] = (address, n);
    } else {
        h.name_memo[slot] = (hash, n);
    }
    n
}

/// The native name of a Lean name `o` (borrowed) when the native name table has it, without adding it: a name the table
/// lacks names no constant.
pub fn known_native_name<C: Core, T: lean_rt::obj::Erasable>(h: &mut MetaHost<C>, o: Ref<'_, T>) -> Option<Name> {
    let o = o.erase();
    if o.is_scalar() {
        return Some(Name::ANON);
    }
    if o.is_persistent() && let Some(&n) = h.native_names.get(&o.addr()) {
        return Some(n);
    }
    let pre = known_native_name(h, o.field(0))?;
    let names = &h.elab_held().m.st_ref().names;
    let c = o.field(1);
    if o.tag() == 1 { names.find_str(pre, c.str()) } else { names.find(pre, Part::Num(c.unbox() as u64)) }
}

/// Whether native name `n` has the components of the Lean name `o` (borrowed), as `native_name_ref` makes them.
#[inline]
pub(super) fn same_name(names: &crate::name::Names, mut n: Name, mut o: Ref<'_>) -> bool {
    loop {
        if o.is_scalar() {
            return n.is_anon();
        }
        match o.tag() {
            1 => {
                if n.is_anon() { return false; }
                let Part::Str(sym) = names.part(n) else { return false };
                if names.sym_str(sym).as_bytes() != o.field(1).bytes() { return false; }
                o = o.field(0);
                n = names.prefix(n);
            }
            2 => {
                if n.is_anon() { return false; }
                let Part::Num(v) = names.part(n) else { return false };
                let k = o.field(1);
                if !k.is_scalar() || k.unbox() as u64 != v { return false; }
                o = o.field(0);
                n = names.prefix(n);
            }
            _ => return false,
        }
    }
}

/// Lean's `SourceInfo` of `i`, spanning the current module's text: `original` (with the leading and trailing
/// whitespace as `Substring.Raw`s), `synthetic` or `none`.
fn info_to_lean<C: Core>(h: &mut MetaHost<C>, i: Info) -> Obj<lean::SourceInfo> {
    match i {
        Info::None => Obj::<lean::SourceInfo>::none_(),
        Info::Orig { .. } => super::parser::encode_info(h.source.borrow(), i),
        Info::Synth { pos, end, canonical } => synthetic_info_typed(pos, end, canonical),
    }
}

/// Lean's `SourceInfo.synthetic` of native positions `pos` and `end`.
fn synthetic_info_typed(pos: u32, end: u32, canonical: bool) -> Obj<lean::SourceInfo> {
    let pos = synth_pos_to_lean(pos).downcast::<Nat>().expect("Nat position");
    let end = synth_pos_to_lean(end).downcast::<Nat>().expect("Nat position");
    Obj::<lean::SourceInfo>::synthetic(pos, end, canonical as u8)
}

/// Lean's `SourceInfo.synthetic` of native positions `pos` and `end` (erased).
pub(super) fn synthetic_info(pos: u32, end: u32, canonical: bool) -> Obj {
    synthetic_info_typed(pos, end, canonical).erase()
}

/// Synthetic positions from `LARGE_POSITIONS` on stand for Lean positions that large or larger: the delaborator's
/// `SubExpr.Pos` annotations grow without bound with a term's depth. Each is the index of the Lean number, held in
/// `LARGE` (one entry for each scalar value), so that the syntax goes back to Lean as it came.
pub(crate) const LARGE_POSITIONS: u32 = 0xF000_0000;

#[derive(Default)]
struct LargePositions {
    values: Vec<Obj>,
    scalars: rustc_hash::FxHashMap<usize, u32>,
}

thread_local! {
    static LARGE: std::cell::RefCell<LargePositions> = Default::default();
}

/// The native position of the position `p` (borrowed) of Lean's synthetic source information.
pub(super) fn synth_pos_of_lean(p: Ref<'_>) -> R<u32> {
    if p.is_scalar() && p.unbox() < LARGE_POSITIONS as usize {
        return Ok(p.unbox() as u32);
    }
    LARGE.with(|large| {
        let mut large = large.borrow_mut();
        if p.is_scalar() && let Some(&i) = large.scalars.get(&p.unbox()) {
            return Ok(LARGE_POSITIONS + i);
        }
        let i = u32::try_from(large.values.len()).ok().filter(|&i| i < u32::MAX - LARGE_POSITIONS)
            .ok_or_else(|| lean_rt::interp::Trap("syntax position table full".into()))?;
        large.values.push(p.to_owned());
        if p.is_scalar() {
            large.scalars.insert(p.unbox(), i);
        }
        Ok(LARGE_POSITIONS + i)
    })
}

/// Lean's position (owned) of the native position `p` of synthetic source information.
pub(super) fn synth_pos_to_lean(p: u32) -> Obj {
    if p < LARGE_POSITIONS {
        return Obj::scalar(p as usize);
    }
    LARGE.with(|large| large.borrow().values[(p - LARGE_POSITIONS) as usize].clone())
}

/// The source information of a Lean `SourceInfo`.
pub(super) fn info_of(i: Ref<'_, lean::SourceInfo>) -> R<Info> {
    let at = |p: Ref<'_, Nat>| p.to_machine().ok_or_else(|| Trap("syntax position out of range".into()));
    Ok(match i.view() {
        SourceInfoView::None => Info::None,
        SourceInfoView::Original(x) => Info::Orig { lead: at(x.leading().start_pos())?, pos: at(x.pos())?, trail: at(x.trailing().stop_pos())?, end: at(x.end_pos())? },
        SourceInfoView::Synthetic(x) => Info::Synth { pos: synth_pos_of_lean(x.pos().erase())?, end: synth_pos_of_lean(x.end_pos().erase())?, canonical: x.canonical() != 0 },
    })
}

/// The source information of a Lean `SourceInfo` of syntax entering the native elaborator. Native positions are the
/// module's text's: original information spanning another text (syntax a metaprogram parsed from a string) is
/// synthetic and canonical, with no text the module's source would wrongly supply.
fn info_in<C: Core>(h: &MetaHost<C>, i: Ref<'_, lean::SourceInfo>) -> R<Info> {
    if let SourceInfoView::Original(x) = i.view() {
        let text = x.leading().str();
        let source = h.source.borrow();
        if !text.same(source) && text.as_str() != source.as_str() {
            return Ok(Info::Synth { pos: synth_pos_of_lean(x.pos().erase())?, end: synth_pos_of_lean(x.end_pos().erase())?, canonical: true });
        }
    }
    info_of(i)
}

fn syntax_eq(a: &Stx, b: &Stx) -> bool {
    if a.1 != b.1 { return false; }
    if std::sync::Arc::ptr_eq(&a.0, &b.0) { return true; }
    match (&*a.0, &*b.0) {
        (Node::Missing, Node::Missing) => true,
        (Node::Atom(x), Node::Atom(y)) => x == y,
        (Node::Ident(nx, px), Node::Ident(ny, py)) => nx == ny && px == py,
        (Node::Node(kx, ax), Node::Node(ky, ay)) => kx == ky && ax.len() == ay.len() && ax.iter().zip(ay).all(|(x, y)| syntax_eq(x, y)),
        _ => false,
    }
}

/// Convert `s` to Lean syntax, reusing the last cached top-level command conversion when `s` is the same tree.
pub(super) fn to_lean_cached<C: Core>(h: &mut MetaHost<C>, s: &Stx) -> Obj<lean::Syntax> {
    if let Some((cached_stx, lean_stx)) = &h.last_cmd_stx && syntax_eq(cached_stx, s) {
        return lean_stx.clone();
    }
    let lean_stx = to_lean_owned(h, s);
    h.last_cmd_stx = Some((s.clone(), lean_stx.clone()));
    lean_stx
}

/// A native syntax tree owned by the Lean caller.
pub(super) fn to_lean_owned<C: Core>(h: &mut MetaHost<C>, s: &Stx) -> Obj<lean::Syntax> {
    match &*s.0 {
        Node::Missing => Obj::<lean::Syntax>::missing(),
        Node::Atom(a) => Obj::<lean::Syntax>::atom(info_to_lean(h, s.1), Obj::string_of(a)),
        Node::Ident(n, pre) => {
            let val = lean_name_owned(h, *n);
            let raw = match s.1 {
                Info::Orig { pos, end, .. } => super::parser::substring(h.source.borrow(), pos, end),
                _ => ident_raw(h, *n),
            };
            let pres: Vec<Obj<lean::Preresolved>> = pre
                .iter()
                .map(|p| match p {
                    Pre::Namespace(ns) => Obj::<lean::Preresolved>::namespace(lean_name_owned(h, *ns)),
                    Pre::Decl(d, fields) => {
                        let fs = Obj::<List<Str>>::list_of(fields.iter().map(|f| Obj::string_of(f)));
                        Obj::<lean::Preresolved>::decl(lean_name_owned(h, *d), fs)
                    }
                })
                .collect();
            Obj::<lean::Syntax>::ident(info_to_lean(h, s.1), raw, val, Obj::<List<lean::Preresolved>>::list_of(pres.into_iter()))
        }
        Node::Node(k, args) => {
            let kind = lean_name_owned(h, *k);
            let a: Vec<Obj<lean::Syntax>> = args.iter().map(|x| to_lean_owned(h, x)).collect();
            let info = info_to_lean(h, s.1);
            Obj::<lean::Syntax>::node(info, kind, Obj::<Array<lean::Syntax>>::array_of(a.into_iter()))
        }
    }
}

/// The `rawVal` of an identifier of name `n` without source text (the name's text as a substring), memoized by name
/// in a direct-mapped table: the identifiers Lean code receives repeat a few names many times.
fn ident_raw<C: Core>(h: &mut MetaHost<C>, n: Name) -> Obj<lean::SubstringRaw> {
    let slot = (n.0.wrapping_mul(0x9E37_79B9) >> (u32::BITS - NAME_MEMO_BITS)) as usize;
    if let (memo, Some(raw)) = &h.ident_raws[slot] && *memo == n.0 {
        return raw.clone();
    }
    let text = h.elab_held().m.st_ref().names.display(n);
    let len = text.len();
    let raw = super::handles::uncounted(|| Obj::<lean::SubstringRaw>::new(Obj::string_of(&text), Obj::small(0), Obj::small(len)));
    if h.elab_held().m.st_ref().names.is_stable(n) {
        h.ident_raws[slot] = (n.0, Some(raw.clone()));
    }
    raw
}

/// A Lean `Syntax` (borrowed) as a native syntax tree.
pub fn of_lean<C: Core>(h: &mut MetaHost<C>, o: Ref<'_>) -> R<Stx> {
    of(h, o.downcast::<lean::Syntax>().map_err(Trap)?)
}

fn of<C: Core>(h: &mut MetaHost<C>, s: Ref<'_, lean::Syntax>) -> R<Stx> {
    Ok(match s.view() {
        SyntaxView::Missing => Stx::missing(),
        SyntaxView::Node(x) => {
            let k = native_name_ref(h, x.kind());
            let v = x.args().iter().map(|a| of(h, a)).collect::<R<_>>()?;
            Stx::with_info(Node::Node(k, v), info_in(h, x.info())?)
        }
        SyntaxView::Atom(x) => Stx::with_info(Node::Atom(x.val().as_str().into()), info_in(h, x.info())?),
        SyntaxView::Ident(x) => {
            let n = native_name_ref(h, x.val());
            let pre = x.preresolved().iter().map(|p| match p.view() {
                PreresolvedView::Namespace(ns) => Pre::Namespace(native_name_ref(h, ns.ns())),
                PreresolvedView::Decl(d) => Pre::Decl(native_name_ref(h, d.n()), d.fields().iter().map(|f| f.as_str().into()).collect()),
            }).collect();
            Stx::with_info(Node::Ident(n, pre), info_in(h, x.info())?)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn format_layout_matches_lean() {
        use lean_rt::containers::Int;
        type F = Obj<lean::Format>;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let rt = &mut layer.rt;
            let ir = rt.ir_fn::<lean_rt::overrides::FormatPretty>().unwrap();
            let id = super::super::fun(rt, "Std.Format.pretty");
            let text = |s: &str| F::text(Obj::string_of(s));
            let nest = |n, f| F::nest(Obj::<Int>::of_i64(n).erase(), f);
            let join = |fs: Vec<F>| fs.into_iter().fold(F::nil(), F::append);
            let token = F::tag_(Obj::small(11), text("αβ🙂"));
            let inner = join(vec![F::align(false), token.clone(), F::line(), text("ab"), F::align(true)]);
            let mut docs = vec![
                F::nil(), F::line(), F::align(false), F::align(true), F::tag_(Obj::small(0), F::nil()),
                text("x\n\nβ\n"), text("α\0β"), nest(-7, inner.clone()), inner.clone(),
                nest(i64::MIN, inner.clone()), nest(1 << 40, nest(-(1 << 40), inner.clone())),
            ];
            for behavior in [0, 1] {
                let body = F::group(nest(2, inner.clone()), behavior);
                docs.push(body.clone());
                docs.push(F::append(body.clone(), text(" tail\n")));
                docs.push(F::group(join(vec![
                    text("λ"), F::line(), body.clone(), F::line(), nest(-1, body),
                    text("\nδ\n "), F::line(), token.clone(), F::line(), text("x"),
                ]), 1 - behavior));
                let parts = (0..12).flat_map(|_| [F::line(), token.clone()]);
                docs.push(F::group(parts.fold(text("("), F::append), behavior));
            }
            for w in [0, 1, 3, 5, 6, 8, 11, 120].map(Obj::<Nat>::small).into_iter()
                .chain([Obj::of_big(num_bigint::BigInt::from(1u8) << 80usize)])
            {
                let pretty: lean_rt::typed::Fun<(F, Ref<Nat>, Obj<Nat>, Obj<Nat>), Obj<Str>> = rt.typed_fn(id);
                for (i, c) in [(0, 0), (2, 0), (3, 3), (2, 7)] {
                    for (n, f) in docs.iter().enumerate() {
                        let args = || (f.clone(), w.borrow(), Obj::small(i), Obj::small(c));
                        let expected = rt.call_ir_sig(ir, args()).unwrap();
                        let actual = rt.call_fn(pretty, args()).unwrap();
                        assert_eq!(actual.borrow().as_str(), expected.borrow().as_str(), "doc {n}, width {}, indent {i}, column {c}", w.borrow().big());
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn file_maps_match_lean_for_unicode_and_line_endings() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.FileMap.ofString");
            let f: lean_rt::typed::Fun<(Obj<Str>,), Obj<lean::FileMap>> = rt.typed_fn(f);
            for text in ["", "abc", "\n", "\r\n", "α🙂\nβ\n", "\0\n", "\n\n\n", "αβγ"] {
                let expected = rt.call_fn_ir(f, (Obj::string_of(text),)).unwrap();
                let actual = file_map_of(Obj::string_of(text));
                assert_eq!(actual.borrow().source().bytes(), expected.borrow().source().bytes());
                let positions = |map: &Obj<lean::FileMap>| map.borrow().positions().iter().map(|p| p.small()).collect::<Vec<_>>();
                assert_eq!(positions(&actual), positions(&expected), "{text:?}");
            }
        }).unwrap().join().unwrap();
    }
}
