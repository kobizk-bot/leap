//! Syntax-valued expression annotations keep the substrings which Lean code can inspect after the source file changes.
#![forbid(unsafe_code)]
use super::*;
use std::sync::Arc;
use crate::expr::syntax_value::{
    Resolved, Source, Substring, SyntaxName, SyntaxValue, Tree, intern_source,
};
use rustc_hash::FxHashMap;

/// The module's text as the parser view holds it, when it is the module's Lean source text (`MetaHost::source`):
/// compared once per pair, then the pair is kept (`MetaHost::source_text`).
fn module_text<C: Core>(h: &mut MetaHost<C>) -> Option<Arc<str>> {
    let view = h.elab_held().parser_view.as_ref().map(|v| v.src.clone())?;
    if let Some((text, source)) = &h.source_text
        && Arc::ptr_eq(text, &view)
        && source.borrow().addr() == h.source.borrow().addr()
    {
        return Some(view);
    }
    if h.source.borrow().erase().str() != &*view {
        return None;
    }
    h.source_text = Some((view.clone(), h.source.clone()));
    Some(view)
}

pub(in crate::elab::lean_meta) fn metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: Ref<'_>,
) -> R<SyntaxValue> {
    type Current = Option<(usize, Arc<str>)>;
    fn name<C: Core>(h: &mut MetaHost<C>, n: Ref<'_, lean::Name>) -> SyntaxName {
        let n = native_name_ref(h, n);
        SyntaxName::capture(&h.elab_held().m.st_ref().names, n)
    }
    fn at<T: TryFrom<u64>>(n: Ref<'_>) -> R<T> {
        let n = n.downcast::<Nat>().map_err(Trap)?;
        n.to_machine().ok_or_else(|| Trap("syntax position out of range".into()))
    }
    /// `Substring { str, startPos, stopPos }` `o`.
    fn span(o: Ref<'_>, indexes: &mut FxHashMap<usize, usize>, sources: &mut Vec<Arc<str>>, current: &Current) -> R<Substring> {
        let text = o.field(0);
        let source = *indexes.entry(text.addr()).or_insert_with(|| {
            let string = match current {
                Some((p, shared)) if *p == text.addr() => shared.clone(),
                _ => text.str().into(),
            };
            intern_source(sources, &string)
        });
        Ok(Substring { source, start: at(o.field(1))?, end: at(o.field(2))? })
    }
    fn info(i: Ref<'_, lean::SourceInfo>, indexes: &mut FxHashMap<usize, usize>, sources: &mut Vec<Arc<str>>, current: &Current) -> R<Source> {
        Ok(match i.view() {
            SourceInfoView::None => Source::None,
            SourceInfoView::Original(x) => Source::Original(
                span(x.leading().erase(), indexes, sources, current)?,
                at(x.pos().erase())?,
                span(x.trailing().erase(), indexes, sources, current)?,
                at(x.end_pos().erase())?,
            ),
            SourceInfoView::Synthetic(x) => Source::Synthetic(
                super::synth_pos_of_lean(x.pos().erase())? as usize,
                super::synth_pos_of_lean(x.end_pos().erase())? as usize,
                x.canonical() != 0,
            ),
        })
    }
    fn tree<C: Core>(
        h: &mut MetaHost<C>,
        s: Ref<'_, lean::Syntax>,
        indexes: &mut FxHashMap<usize, usize>,
        sources: &mut Vec<Arc<str>>,
        current: &Current,
    ) -> R<Tree> {
        Ok(match s.view() {
            SyntaxView::Missing => Tree::Missing,
            SyntaxView::Node(n) => {
                let i = info(n.info(), indexes, sources, current)?;
                let kind = name(h, n.kind());
                let args = n.args().iter().map(|x| tree(h, x, indexes, sources, current)).collect::<R<_>>()?;
                Tree::Node(i, kind, args)
            }
            SyntaxView::Atom(a) => Tree::Atom(info(a.info(), indexes, sources, current)?, a.val().as_str().into()),
            SyntaxView::Ident(x) => {
                let i = info(x.info(), indexes, sources, current)?;
                let ps = x.preresolved().iter().map(|p| match p.view() {
                    PreresolvedView::Namespace(ns) => Resolved::Namespace(name(h, ns.ns())),
                    PreresolvedView::Decl(d) => {
                        let n = name(h, d.n());
                        Resolved::Decl(n, d.fields().iter().map(|f| f.as_str().into()).collect())
                    }
                }).collect();
                let raw = span(x.raw_val().erase(), indexes, sources, current)?;
                Tree::Ident(i, raw, name(h, x.val()), ps)
            }
        })
    }
    let stx = stx.downcast::<lean::Syntax>().map_err(Trap)?;
    let mut indexes = FxHashMap::default();
    let mut sources = Vec::new();
    let current = module_text(h).map(|text| (h.source.borrow().addr(), text));
    let tree = tree(h, stx, &mut indexes, &mut sources, &current)?;
    Ok(SyntaxValue { sources, tree })
}

pub(in crate::elab::lean_meta) fn lean_metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: &SyntaxValue,
) -> Obj {
    fn name<C: Core>(h: &mut MetaHost<C>, n: &SyntaxName) -> Obj {
        let n = n.intern(&mut h.elab_held().m.st().names);
        lean_name_owned(h, n).erase()
    }
    fn span(s: &Substring, strings: &[Obj]) -> Obj {
        Obj::ctor(0, [strings[s.source].clone(), Obj::scalar(s.start), Obj::scalar(s.end)], 0)
    }
    fn info(i: &Source, strings: &[Obj]) -> Obj {
        match i {
            Source::None => Obj::scalar(NO_INFO),
            Source::Original(lead, pos, trail, end) => {
                Obj::ctor(0, [span(lead, strings), Obj::scalar(*pos), span(trail, strings), Obj::scalar(*end)], 0)
            }
            Source::Synthetic(pos, end, canonical) => super::synthetic_info(*pos as u32, *end as u32, *canonical),
        }
    }
    fn list(xs: Vec<Obj>) -> Obj {
        xs.into_iter().rev().fold(Obj::scalar(0), |l, x| Obj::ctor(1, [x, l], 0))
    }
    fn tree<C: Core>(h: &mut MetaHost<C>, s: &Tree, strings: &[Obj]) -> Obj {
        match s {
            Tree::Missing => Obj::scalar(0),
            Tree::Atom(i, a) => Obj::ctor(2, [info(i, strings), Obj::string(a)], 0),
            Tree::Node(i, k, args) => {
                let args: Vec<Obj> = args.iter().map(|s| tree(h, s, strings)).collect();
                Obj::ctor(1, [info(i, strings), name(h, k), Obj::array(args.into_iter())], 0)
            }
            Tree::Ident(i, raw, n, ps) => {
                let ps = ps
                    .iter()
                    .map(|p| match p {
                        Resolved::Namespace(n) => Obj::ctor(0, [name(h, n)], 0),
                        Resolved::Decl(n, fs) => Obj::ctor(1, [name(h, n), list(fs.iter().map(|s| Obj::string(s)).collect())], 0),
                    })
                    .collect();
                Obj::ctor(3, [info(i, strings), span(raw, strings), name(h, n), list(ps)], 0)
            }
        }
    }
    // The module's text is its Lean source text, shared; another text is copied.
    let module = module_text(h);
    let strings: Vec<Obj> = stx
        .sources
        .iter()
        .map(|s| match &module {
            Some(text) if Arc::ptr_eq(text, s) => h.source.clone().erase(),
            _ => Obj::string(s),
        })
        .collect();
    tree(h, &stx.tree, &strings)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::Elab;
    use crate::elab::syntax_cmds::elab_host::ParserView;
    use crate::env::{Env, Store};
    use crate::syntax::{Info, Node, Syntax};

    /// Syntax over the current module's text shares its Lean source text both ways; after another file of the same
    /// length becomes current, syntax over the earlier text still has that text, its own substrings and positions.
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn metadata_syntax_shares_the_current_text_and_keeps_an_earlier_one() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            let first: Arc<str> = "def f := g".into();
            let second: Arc<str> = "abc d := e".into();
            let scope = std::sync::Arc::new(crate::parse::engine::Scope {
                tokens: Default::default(), cats: Default::default(), scoped: Default::default(), deferred_scoped: Default::default(), active: Default::default(), kinds: Default::default(),
            });
            let current = |el: &mut Elab<Native>, file: &str, text: &Arc<str>| {
                el.set_parser_view(ParserView { scope: scope.clone(), aliases: Default::default(), src: text.clone() });
                super::super::super::diagnostic_file(el, file, text).unwrap();
            };
            current(&mut el, "A.lean", &first);
            let g = el.m.n("g");
            let ident = Syntax::with_info(Node::Ident(g, Vec::new()), Info::Orig { lead: 9, pos: 9, trail: 10, end: 10 });
            let value = SyntaxValue::capture(&ident, &el.m.st_ref().names, &first);
            // The identifier's `rawVal`: its substring's text and positions.
            let raw = |o: &Obj| {
                let s = o.borrow().field(1);
                (s.field(0).addr(), s.field(0).str().to_owned(), s.field(1).unbox(), s.field(2).unbox())
            };
            {
                let mut meta = super::super::super::Meta::enter(&mut el).unwrap();
                let h = &mut meta.rt.host;
                let lean = lean_metadata_syntax(h, &value);
                assert_eq!(raw(&lean), (h.source.borrow().addr(), first.to_string(), 9, 10));
                let back = metadata_syntax(h, lean.borrow()).unwrap();
                assert!(Arc::ptr_eq(&back.sources[0], &first));
                assert!(back.equiv(&value));
            }
            current(&mut el, "B.lean", &second);
            let mut meta = super::super::super::Meta::enter(&mut el).unwrap();
            let h = &mut meta.rt.host;
            let lean = lean_metadata_syntax(h, &value);
            let (addr, text, start, stop) = raw(&lean);
            assert_ne!(addr, h.source.borrow().addr());
            assert_eq!((text.as_str(), start, stop), (&*first, 9, 10));
            let back = metadata_syntax(h, lean.borrow()).unwrap();
            assert_eq!(&*back.sources[0], &*first);
            assert!(back.equiv(&value));
            // Syntax over the new current text shares it.
            let ident = Syntax::with_info(Node::Ident(g, Vec::new()), Info::Orig { lead: 9, pos: 9, trail: 10, end: 10 });
            let now = SyntaxValue::capture(&ident, &meta.rt.host.elab_held().m.st_ref().names, &second);
            let h = &mut meta.rt.host;
            let lean = lean_metadata_syntax(h, &now);
            assert_eq!(raw(&lean), (h.source.borrow().addr(), second.to_string(), 9, 10));
        }).unwrap().join().unwrap();
    }
}
