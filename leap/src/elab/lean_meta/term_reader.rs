//! The lexical part of a term reader across postponement and native/interpreted calls.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, frame, options, syntax};
use crate::core::Core;
use crate::elab::{OpenDecl, SavedTermContext};
use crate::name::Name;
use crate::syntax::Syntax;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{Array, List, Opt, Prod};
use lean_rt::views as lean;
use std::rc::Rc;

type ReaderFields = Prod<Opt<lean::Name>, Prod<List<lean::OpenDecl>, Prod<List<lean::ElabMacroStackElem>, Prod<Array<Any>, Any>>>>;


/// Interpreted fixed elaborators carry Lean closures. Native expansions extend the caller's macro stack.
#[derive(Clone, Default)]
pub(in crate::elab) struct TermReader {
    macros: Option<Rc<Obj<List<lean::ElabMacroStackElem>>>>,
    pub(in crate::elab) fixed: crate::elab::do_elab::FixedScope,
    pub(in crate::elab) expansions: im::Vector<(Syntax, Syntax)>,
}

impl std::fmt::Debug for TermReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TermReader").field("expansions", &self.expansions.len()).finish_non_exhaustive()
    }
}

impl TermReader {
    fn from_lean(macros: Ref<'_, List<lean::ElabMacroStackElem>>, fixed: Ref<'_, Array<Any>>) -> Self {
        let macros = (!macros.is_scalar()).then(|| Rc::new(macros.to_owned()));
        let fixed = crate::elab::do_elab::FixedScope::from_lean(fixed.erase());
        Self { macros, fixed, expansions: Default::default() }
    }
}

fn decl_name<C: Core>(host: &mut MetaHost<C>, name: Ref<'_, Opt<lean::Name>>) -> Name {
    name.get().map_or(Name::ANON, |name| syntax::native_name_ref(host, name))
}

fn open_decls<C: Core>(host: &mut MetaHost<C>, list: Ref<'_, List<lean::OpenDecl>>) -> Vec<OpenDecl> {
    let mut result = list.iter().map(|d| match d.view() {
        lean::OpenDeclView::Simple(simple) => OpenDecl::Simple(
            syntax::native_name_ref(host, simple.ns()),
            simple.except().iter().map(|n| syntax::native_name_ref(host, n)).collect(),
        ),
        lean::OpenDeclView::Explicit(explicit) => OpenDecl::Explicit(
            syntax::native_name_ref(host, explicit.id_()),
            syntax::native_name_ref(host, explicit.decl_name()),
        ),
    }).collect::<Vec<_>>();
    result.reverse();
    result
}

/// Take the fields from the synthetic metavariable's own `Term.SavedContext`.
pub(super) fn saved<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: Ref<'_, lean::TermSavedContext>) -> R<Rc<SavedTermContext>> {
    let mut result = options::with_native(rt, ctx.options().to_owned(), |rt| rt.elab().save_term_context())?;
    result.decl_name = decl_name(&mut rt.host, ctx.decl_name());
    result.opens = std::sync::Arc::new(open_decls(&mut rt.host, ctx.open_decls()));
    result.reader = TermReader::from_lean(ctx.macro_stack(), ctx.fixed_term_elabs());
    result.level_names = frame::decode_levels(rt, ctx.level_names());
    result.err_to_sorry = ctx.err_to_sorry();
    Ok(Rc::new(result))
}

/// Install an interpreted caller's term reader around native `elabTerm`.
pub(super) fn with_caller<C: Core, T>(rt: &mut Rt<MetaHost<C>>, term: Ref<'_, lean::TermContext>, core: Ref<'_, lean::CoreContext>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let fields = lean_rt::calls::term_reader_fields(rt, term, core)?;
    let pair = fields.borrow().snd();
    let rest = pair.snd();
    let fixed_and_flags = rest.snd();
    let name = decl_name(&mut rt.host, fields.borrow().fst());
    let opens = open_decls(&mut rt.host, pair.fst());
    let reader = TermReader::from_lean(rest.fst(), fixed_and_flags.fst());
    let flags = fixed_and_flags.snd().downcast::<lean_rt::view::Nat>().map_err(lean_rt::interp::Trap)?.to_machine::<u8>()
        .ok_or_else(|| lean_rt::interp::Trap("term reader flags out of range".into()))?;
    let check = lean_rt::calls::term_checks_deprecation(rt, term)?;
    // `Core.Context.currNamespace`: the caller's names resolve in its namespace, as its `openDecls` do.
    let ns = lean_rt::calls::core_namespace(rt, core)?;
    let ns = syntax::native_name_ref(&mut rt.host, ns.borrow());
    // `Term.Context.sectionFVars`: a quotation's identifier pre-resolved to a section variable's unique name captures
    // the caller's local for it (`resolveName`).
    let section = lean_rt::calls::term_section_fvars(rt, term)?;
    let section = section.borrow().iter().map(|pair| {
        let uid = syntax::native_name_ref(&mut rt.host, pair.fst());
        Ok((uid, super::handles::to_expr(&mut rt.host, pair.snd().erase())?))
    }).collect::<R<Vec<_>>>()?;
    let e = rt.elab();
    let section = std::mem::replace(&mut e.section_fvars, section);
    let check = std::mem::replace(&mut e.check_deprecated, check);
    let name = std::mem::replace(&mut e.decl_name, name);
    let opens = std::mem::replace(&mut e.command.scope.opens, std::sync::Arc::new(opens));
    let ns = std::mem::replace(&mut e.command.scope.ns, ns);
    let reader = std::mem::replace(&mut e.term_reader, reader);
    let save_rec_app_syntax = std::mem::replace(&mut e.save_rec_app_syntax, flags & 1 != 0);
    let noncomputable = std::mem::replace(&mut e.command.scope.noncomputable, flags & 2 != 0);
    let result = f(rt);
    let e = rt.elab();
    e.section_fvars = section;
    e.save_rec_app_syntax = save_rec_app_syntax;
    e.command.scope.noncomputable = noncomputable;
    e.term_reader = reader;
    e.command.scope.opens = opens;
    e.command.scope.ns = ns;
    e.decl_name = name;
    e.check_deprecated = check;
    Ok(result)
}

/// The Lean macro stacks of the last frame: the stack of each prefix of the native expansions over the base, one
/// reference held each. A frame's stack shares the nodes of the expansions it has in common with the last one, by
/// identity: the same syntax over the same base and source.
#[derive(Default)]
pub(super) struct MacroStacks {
    base: Option<Rc<Obj<List<lean::ElabMacroStackElem>>>>,
    source: usize,
    nodes: Vec<((Syntax, Syntax), Obj<List<lean::ElabMacroStackElem>>)>,
}

impl MacroStacks {
    pub(super) fn clear(&mut self) {
        self.nodes.clear();
        self.base = None;
    }
}

impl<C: Core> crate::elab::Elab<C> {
    /// The syntax before each of the `n` latest expansions of the macro stack (`MacroStackElem.before`), the latest
    /// first: the native expansions, then those of the interpreted caller's stack.
    pub(in crate::elab) fn latest_macro_befores(&mut self, n: usize) -> crate::meta::R<Vec<Syntax>> {
        let mut out: Vec<Syntax> = self.term_reader.expansions.iter().rev().take(n).map(|(before, _)| before.clone()).collect();
        if out.len() < n && let Some(base) = self.term_reader.macros.clone() && let Some(mut meta) = super::Meta::enter(self) {
            for entry in base.borrow().iter().take(n - out.len()) {
                out.push(syntax::of_lean(&mut meta.rt.host, entry.before().erase())
                    .map_err(|lean_rt::interp::Trap(t)| crate::meta::Ex::error(format!("meta layer: {t}")))?);
            }
        }
        Ok(out)
    }
}

fn same_syntax(a: &Syntax, b: &Syntax) -> bool {
    std::sync::Arc::ptr_eq(&a.0, &b.0) && a.1 == b.1
}

/// The macro stack of a new interpreted frame, owned by the caller.
pub(super) fn macro_stack<C: Core>(rt: &mut Rt<MetaHost<C>>) -> Obj<List<lean::ElabMacroStackElem>> {
    let reader = rt.elab().term_reader.clone();
    let source = rt.host.source.borrow().addr();
    let memo = &mut rt.host.macro_stacks;
    let same_base = match (&memo.base, &reader.macros) {
        (Some(a), Some(b)) => Rc::ptr_eq(a, b),
        (None, None) => true,
        _ => false,
    };
    if !same_base || memo.source != source {
        memo.clear();
        memo.base = reader.macros.clone();
        memo.source = source;
    }
    let kept = memo.nodes.iter().zip(reader.expansions.iter())
        .take_while(|(((b, a), _), (before, after))| same_syntax(b, before) && same_syntax(a, after)).count();
    memo.nodes.truncate(kept);
    let mut stack = match memo.nodes.last() {
        Some((_, o)) => o.clone(),
        None => reader.macros.as_ref().map_or_else(|| Obj::<List<lean::ElabMacroStackElem>>::list_of(std::iter::empty()), |base| base.as_ref().clone()),
    };
    for (before, after) in reader.expansions.iter().skip(kept) {
        let before_obj = syntax::to_lean_owned(&mut rt.host, before);
        let after_obj = syntax::to_lean_owned(&mut rt.host, after);
        let entry = Obj::<lean::ElabMacroStackElem>::new(before_obj, after_obj);
        stack = Obj::<List<lean::ElabMacroStackElem>>::cons(entry, stack);
        rt.host.macro_stacks.nodes.push(((before.clone(), after.clone()), stack.clone()));
    }
    stack
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::Elab;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn frames_share_the_macro_stack_of_their_common_expansions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let (a, b, c) = (Syntax::atom("a"), Syntax::atom("b"), Syntax::atom("c"));
                rt.elab().term_reader.expansions.push_back((a.clone(), b.clone()));
                let one = macro_stack(rt);
                let again = macro_stack(rt);
                assert!(one.borrow().same(again.borrow()));
                rt.elab().term_reader.expansions.push_back((b.clone(), c.clone()));
                let two = macro_stack(rt);
                assert!(two.borrow().uncons().expect("a macro stack entry").1.same(one.borrow()));
                // Equal syntax that is another object converts again.
                rt.elab().term_reader.expansions.pop_back();
                rt.elab().term_reader.expansions.pop_back();
                rt.elab().term_reader.expansions.push_back((Syntax::atom("a"), b));
                let other = macro_stack(rt);
                assert!(!other.borrow().same(one.borrow()));
                assert_eq!(rt.host.macro_stacks.nodes.len(), 1);
                rt.host.macro_stacks.clear();
            });
        }).unwrap().join().unwrap();
    }
}
