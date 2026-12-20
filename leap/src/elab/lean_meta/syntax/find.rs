//! Search a syntax tree by kind without rebuilding a name or calling Lean for each node.
#![forbid(unsafe_code)]

use super::{Core, MetaHost, Rt, is_name_path};
use lean_rt::interp::{Host, Kind, R};
use lean_rt::ir::{Head, Ty};
use lean_rt::obj::{Obj, Ref};
use lean_rt::view::Opt;
use lean_rt::views::{self as lean, IrArgView, IrExprView, IrFnBodyView, IrTypeView, NameView, SyntaxView};

/// `Syntax.findAux` tests the node itself before its children, left to right. Keep just the
/// remaining siblings at each branch, borrowing the original tree until we have the result.
fn find_kind<'a>(stx: Ref<'a, lean::Syntax>, kind: Ref<'_, lean::Name>) -> Option<Ref<'a, lean::Syntax>> {
    let simple = match kind.view() {
        NameView::Str(s) if s.pre().is_scalar() => Some(s.str().bytes()),
        _ => None,
    };
    let mut pending = smallvec::SmallVec::<[&[Ref<'a, lean::Syntax>]; 16]>::new();
    let mut nodes = std::slice::from_ref(&stx);
    loop {
        let (&item, rest) = nodes.split_first()?;
        crate::units::unit(crate::units::Path::SyntaxVisit);
        let children = match item.view() {
            SyntaxView::Node(n) if !n.kind().eq(kind) => n.args().as_slice(),
            // `Syntax.getKind` gives an atom a single name component, even for a dotted token.
            SyntaxView::Atom(a) if simple != Some(a.val().bytes()) => &[],
            SyntaxView::Ident(_) if simple != Some(b"ident") => &[],
            SyntaxView::Missing if simple != Some(b"missing") => &[],
            _ => return Some(item),
        };
        nodes = if !children.is_empty() {
            if !rest.is_empty() {
                pending.push(rest);
            }
            children
        } else if !rest.is_empty() {
            rest
        } else {
            pending.pop()?
        };
    }
}

fn ir<C: Core>(rt: &Rt<MetaHost<C>>, id: u32) -> Option<&Head> {
    if id as usize >= rt.fns.len() {
        return None;
    }
    let f = &rt.fns[id as usize];
    if f.host || !matches!(f.kind, Kind::Ir) {
        return None;
    }
    f.head.as_ref().filter(|h| !h.is_extern())
}

fn var(arg: Ref<'_, lean::IrArg>) -> Option<usize> {
    let IrArgView::Var(v) = arg.view() else { return None };
    v.id_().small()
}

/// A unary syntax function with exactly two bindings, returning the second.
fn bindings(head: &Head, result: Ty) -> Option<(usize, lean::IrFnBodyVdecl<'_>, lean::IrFnBodyVdecl<'_>)> {
    if head.params_len() != 1 || head.return_type() != result {
        return None;
    }
    let (x, Ty::TObject, false) = head.param_info(0)? else { return None };
    let IrFnBodyView::Vdecl(a) = head.fdecl_body_no_learn()?.view() else { return None };
    let IrFnBodyView::Vdecl(b) = a.b().view() else { return None };
    let IrFnBodyView::Ret(ret) = b.b().view() else { return None };
    if var(ret.x())? != b.x().small()? || a.x().small()? == x as usize {
        return None;
    }
    Some((x as usize, a, b))
}

/// The closure must only call a unary test with the original argument and box its result.
fn boxed_test<C: Core>(rt: &Rt<MetaHost<C>>, p: Ref<'_>) -> Option<Obj<lean::Name>> {
    let c = p.closure()?;
    if c.fixed() != 0 || c.arity() != 1 {
        return None;
    }
    let (x, test, boxed) = bindings(ir(rt, c.fun_id())?, Ty::Tagged)?;
    let IrExprView::Fap(call) = test.e().view() else { return None };
    let IrExprView::Box(b) = boxed.e().view() else { return None };
    if call.ys().len() != 1 || var(call.ys().get(0)?)? != x
        || !matches!(test.ty().view(), IrTypeView::Uint8) || !matches!(boxed.ty().view(), IrTypeView::Tagged)
        || !matches!(b.ty().view(), IrTypeView::Uint8) || b.x().small()? != test.x().small()?
    {
        return None;
    }
    Some(call.c().to_owned())
}

/// The test must pass its argument and a nullary declaration to `Syntax.isOfKind`.
fn kind_source<C: Core>(rt: &Rt<MetaHost<C>>, test: u32) -> Option<Obj<lean::Name>> {
    let (stx, kind, check) = bindings(ir(rt, test)?, Ty::U8)?;
    let IrExprView::Fap(k) = kind.e().view() else { return None };
    let IrExprView::Fap(pred) = check.e().view() else { return None };
    if !k.ys().is_empty() || !matches!(kind.ty().view(), IrTypeView::Tobject)
        || !matches!(check.ty().view(), IrTypeView::Uint8)
        || !is_name_path(pred.c(), &[b"Lean", b"Syntax", b"isOfKind"])
        || pred.ys().len() != 2 || var(pred.ys().get(0)?)? != stx || var(pred.ys().get(1)?)? != kind.x().small()?
    {
        return None;
    }
    ir(rt, rt.find_name(pred.c())?)?;
    Some(k.c().to_owned())
}

/// The root is always tested. Resolve each unconditional call as the interpreter would,
/// so recognizing a predicate from a build module is independent of which code has run.
fn resolve<C: Core>(rt: &mut Rt<MetaHost<C>>, name: Obj<lean::Name>) -> R<u32> {
    let id = rt.fun_id_of(name.borrow());
    let f = &rt.fns[id as usize];
    if f.head.is_none() && matches!(f.kind, Kind::Missing)
        && !rt.inits.contains_key(&id) && !rt.uninitialized.contains_key(&id)
    {
        MetaHost::<C>::resolve(rt, id)?;
    }
    Ok(id)
}

fn kind_constant<C: Core>(rt: &mut Rt<MetaHost<C>>, p: Ref<'_>) -> R<Option<u32>> {
    let Some(test) = boxed_test(rt, p) else { return Ok(None) };
    let test = resolve(rt, test)?;
    let Some(kind) = kind_source(rt, test) else { return Ok(None) };
    let id = resolve(rt, kind)?;
    Ok(ir(rt, id).filter(|h| h.params_is_empty() && h.return_type() == Ty::TObject).map(|_| id))
}

lean_rt::prim! {
    pub(super) fn find[C: Core](rt: MetaHost<C>) for lean_rt::overrides::SyntaxFind => (stx, p) -> Obj<Opt<lean::Syntax>> {
        let Some(f) = kind_constant(rt, p.borrow())? else {
            return rt.fallback_fn((stx, p));
        };
        // The root always receives the first test, which reads this constant.
        let kind = rt.call_fn(rt.typed_fn::<(), Obj<lean::Name>>(f), ())?;
        Ok(match find_kind(stx.borrow(), kind.borrow()) {
            Some(found) => Obj::some(found.to_owned()),
            None => Obj::none(),
        })
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use lean_rt::view::{Array, List};
    use lean::{Name, SourceInfo, Syntax};

    fn node(kind: &str, args: Vec<Obj<Syntax>>) -> Obj<Syntax> {
        Obj::<Syntax>::node(Obj::<SourceInfo>::none_(), Obj::<Name>::of_str(kind), Obj::<Array<Syntax>>::array_of(args.into_iter()))
    }

    fn atom(text: &str) -> Obj<Syntax> {
        Obj::<Syntax>::atom(Obj::<SourceInfo>::none_(), Obj::string_of(text))
    }

    /// A miss in a mix of nodes, atoms and identifiers. Keep setup and destruction outside the walk.
    pub(crate) fn syntax_visit_case(n: u32) -> Box<dyn FnOnce()> {
        use std::hint::black_box;

        let raw = Obj::<lean::SubstringRaw>::new(Obj::string_of("x"), Obj::small(0), Obj::small(1));
        let id = Obj::<Syntax>::ident(Obj::<SourceInfo>::none_(), raw, Obj::<Name>::of_str("x"), Obj::<List<_>>::list_of(std::iter::empty()));
        let paren = node("Lean.Parser.Term.paren", vec![atom("("), id.clone(), atom(")")]);
        let decl = node("Lean.Parser.Command.definition", vec![atom("def"), id, atom(":="), paren]);
        let tree = node("root", vec![decl; n as usize]);
        let name = Obj::<Name>::of_str("Lean.guardMsgsCmd");
        Box::new(move || {
            for _ in 0..128 {
                let _ = black_box(find_kind(black_box(tree.borrow()), black_box(name.borrow())));
            }
        })
    }

    fn visits() -> u64 {
        crate::units::by_path()[crate::units::Path::SyntaxVisit as usize]
    }

    #[test]
    fn syntax_search_counts_only_the_nodes_tested() {
        for n in [0, 1, 32, 1024] {
            let mut args = vec![atom("a"); n];
            args.push(node("target", vec![atom("child")]));
            args.push(atom("suffix"));
            let tree = node("root", args);
            for (kind, expected) in [("root", 1), ("target", n + 2), ("suffix", n + 4), ("absent", n + 4)] {
                let name = Obj::<Name>::of_str(kind);
                let before = visits();
                let result = find_kind(tree.borrow(), name.borrow());
                assert_eq!(visits() - before, expected as u64);
                assert_eq!(result.is_some(), kind != "absent");
            }
        }
    }

    #[test]
    fn search_matches_pseudo_kinds_and_preserves_preorder() {
        let token = atom("a.b");
        let raw = Obj::<lean::SubstringRaw>::new(Obj::string_of("x"), Obj::small(0), Obj::small(1));
        let id = Obj::<Syntax>::ident(Obj::<SourceInfo>::none_(), raw, Obj::<Name>::of_str("x"), Obj::<List<_>>::list_of(std::iter::empty()));
        let first = node("hit", vec![node("hit", vec![])]);
        let mut branch = first.clone();
        for _ in 0..128 {
            branch = node("branch", vec![node("empty", vec![]), branch, node("hit", vec![])]);
        }
        let root = node("top", vec![branch, token.clone(), id.clone(), Obj::<Syntax>::missing(), node("hit", vec![])]);
        let lookup = |s| find_kind(root.borrow(), Obj::<Name>::of_str(s).borrow());
        assert!(lookup("top").unwrap().same(root.borrow()));
        assert!(lookup("hit").unwrap().same(first.borrow()));
        assert!(lookup("ident").unwrap().same(id.borrow()));
        assert!(matches!(lookup("missing").unwrap().view(), SyntaxView::Missing));
        assert!(lookup("x").is_none());
        assert!(lookup("a.b").is_none());
        let dot = lean_rt::name::mk_str(lean_rt::name::anonymous().to_owned(), "a.b");
        assert!(find_kind(root.borrow(), dot.borrow()).unwrap().same(token.borrow()));
        assert!(find_kind(atom("ident").borrow(), Obj::<Name>::of_str("ident").borrow()).is_some());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn syntax_search_resolves_the_unboxed_test_and_kind_on_first_use() {
        use super::super::super as meta;
        use crate::elab::Elab;
        use crate::elab::lean_meta::lend::Lend as _;
        use crate::env::{Env, Store};
        use crate::info::Info;
        use crate::meta::Meta;

        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            meta::set_imports(&["Lean".into()]);
            let mut layer = meta::Meta::<Meta>::load().expect("meta image");
            let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            elab.module = elab.m.n("Consumer");
            layer.rt.with_test_elab(&mut elab, |rt| {
                let p = Obj::closure(meta::fun(rt, "Lean.Linter.omit._lam_0._boxed"), 1);
                let test = rt.find_name(boxed_test(rt, p.borrow()).unwrap().borrow()).unwrap();
                let kind = rt.find_name(kind_source(rt, test).unwrap().borrow()).unwrap();
                // Index the owners of the compiler-generated names while their image addresses
                // are available. Leave both callees to be loaded from the environment on demand.
                let module = rt.elab().module;
                let env = meta::env::environment(rt, module).unwrap();
                for id in [test, kind] {
                    let name = rt.fns[id as usize].name().to_owned();
                    let decl = lean_rt::calls::find_ir_decl(rt, env.ref_handle().to_owned(), name).unwrap();
                    assert!(decl.borrow().get().is_some());
                    let f = &mut rt.fns[id as usize];
                    assert!(matches!(f.kind, Kind::Ir) && !f.host);
                    f.head = None;
                    f.kind = Kind::Missing;
                    f.code = None;
                    f.native = None;
                }
                let tree = node("root", vec![atom("a"), node("Lean.Parser.Command.omit", vec![])]);
                let id = meta::fun(rt, "Lean.Syntax.find?");
                let find = rt.typed_fn::<(Obj<Syntax>, Obj), Obj<Opt<Syntax>>>(id);
                for _ in 0..2 {
                    let before = visits();
                    let found = rt.call_fn(find, (tree.clone(), p.clone())).unwrap();
                    assert!(found.borrow().get().is_some());
                    assert_eq!(visits() - before, 3);
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn syntax_search_matches_lean_for_constant_kinds_and_other_predicates() {
        use super::super::super as meta;
        use lean_rt::overrides::SyntaxFind;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            meta::set_imports(&["Lean".into()]);
            let mut layer = meta::Meta::<crate::meta::Meta>::load().expect("meta image");
            let rt = &mut layer.rt;
            let ir = rt.ir_fn::<SyntaxFind>().unwrap();
            let id = meta::fun(rt, "Lean.Syntax.find?");
            let find = rt.typed_fn::<(Obj<Syntax>, Obj), Obj<Opt<Syntax>>>(id);
            for (name, target) in [
                ("Lean.Elab.Command.elabCommandTopLevel._lam_0._boxed", Some("Lean.guardMsgsCmd")),
                ("Lean.Linter.omit._lam_0._boxed", Some("Lean.Parser.Command.omit")),
                ("Lean.Syntax.isMissing._boxed", None),
                ("Lean.Syntax.isAtom._boxed", None),
            ] {
                let pred = Obj::closure(meta::fun(rt, name), 1);
                assert_eq!(kind_constant(rt, pred.borrow()).unwrap().is_some(), target.is_some(), "{name}");
                for k in ["Lean.guardMsgsCmd", "Lean.Parser.Command.omit", "absent"] {
                    let hit = node(k, vec![atom("a.b")]);
                    let tree = node("top", vec![node("nested", vec![hit.clone()]), node(k, vec![]), Obj::<Syntax>::missing()]);
                    let leaf = atom("absent");
                    for (root, matched, missed) in [(&hit, 1, 2), (&tree, 3, 6), (&leaf, 1, 1)] {
                        let expect = rt.call_ir_sig(ir, (root.clone(), pred.clone())).unwrap();
                        let before = visits();
                        let result = rt.call_fn(find, (root.clone(), pred.clone())).unwrap();
                        let count = match target {
                            Some(t) if t == k => matched,
                            Some(_) => missed,
                            None => 0,
                        };
                        assert_eq!(visits() - before, count, "{name} with kind {k}");
                        match (expect.borrow().get(), result.borrow().get()) {
                            (None, None) => {}
                            (Some(x), Some(y)) if x.same(y) => {}
                            _ => panic!("different results for {name} with kind {k}"),
                        }
                        if target == Some(k) && !root.borrow().same(leaf.borrow()) {
                            assert!(result.borrow().get().unwrap().same(hit.borrow()));
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
