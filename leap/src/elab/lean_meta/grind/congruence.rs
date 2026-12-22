//! Hashing and equality for the congruence table, in the E-graph named by its key type.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::name::mix_hash;
use lean_rt::views::NameView;

type Term<'a> = Ref<'a, lean::Expr>;

enum Pattern<'a> {
    Forall(Term<'a>, Term<'a>),
    Proof(Term<'a>),
    Decidable(Term<'a>),
    Eq(Term<'a>, Term<'a>),
    Other,
}

/// Components in innermost-first order, as stored in Lean names.
pub(super) fn named(mut name: Ref<lean::Name>, parts: &[&[u8]]) -> bool {
    for part in parts {
        let NameView::Str(component) = name.view() else { return false; };
        if component.str().bytes() != *part { return false; }
        name = component.pre();
    }
    matches!(name.view(), NameView::Anonymous)
}

/// `e` with its annotations removed (`cleanupAnnotations`), borrowed from `e`.
fn cleanup<'a, C: Core>(rt: &mut Rt<H<C>>, e: Term<'a>) -> R<Term<'a>> {
    e.cleanup_annotations(rt)
}

fn pattern<'a, C: Core>(rt: &mut Rt<H<C>>, expr: Term<'a>) -> R<Pattern<'a>> {
    if let ExprView::ForallE(v) = expr.view(rt)? {
        return Ok(Pattern::Forall(v.binder_type(rt)?, v.body(rt)?));
    }
    let mut cursor = cleanup(rt, expr)?;
    let mut args = smallvec::SmallVec::<[Term<'_>; 3]>::new();
    while let ExprView::App(app) = cursor.view(rt)? {
        if args.len() == 3 { return Ok(Pattern::Other); }
        args.push(app.arg(rt)?);
        let f = app.fn_(rt)?;
        cursor = cleanup(rt, f)?;
    }
    let ExprView::Const(v) = cursor.view(rt)? else { return Ok(Pattern::Other); };
    let name = v.decl_name(rt)?;
    match args.as_slice() {
        &[rhs, lhs, _] if named(name, &[b"Eq"]) => Ok(Pattern::Eq(lhs, rhs)),
        &[_, ty] if named(name, &[b"nestedProof", b"Grind", b"Lean"]) => Ok(Pattern::Proof(ty)),
        &[_, ty] if named(name, &[b"nestedDecidable", b"Grind", b"Lean"]) => Ok(Pattern::Decidable(ty)),
        _ => Ok(Pattern::Other),
    }
}

fn fun_cc(map: Ref<nodes::NodeMap>, expr: Term) -> bool {
    nodes::entry(map, expr).is_some_and(|node| node.fun_c_c())
}

lean_rt::prim! {
    fn congr_hash[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindTypesGrindCongrHash => (map, expr) -> u64 {
        congr_hash_of(rt, map, expr)
    }
}

fn congr_hash_of<C: Core>(rt: &mut Rt<H<C>>, map: Ref<nodes::NodeMap>, expr: Term) -> R<u64> {
    let hash = |e: Term| nodes::root_hash(map, e);
    Ok(match pattern(rt, expr)? {
        Pattern::Forall(domain, body) => mix_hash(hash(domain), hash(body)),
        Pattern::Proof(p) => hash(p),
        Pattern::Decidable(p) => mix_hash(13, hash(p)),
        Pattern::Eq(lhs, rhs) => {
            let (l, r) = (hash(lhs), hash(rhs));
            mix_hash(l.min(r), l.max(r))
        }
        Pattern::Other => {
            let ExprView::App(app) = expr.view(rt)? else { return Ok(hash(expr)); };
            let mut f = app.fn_(rt)?;
            let mut h = hash(app.arg(rt)?);
            if fun_cc(map, expr) { return Ok(mix_hash(hash(f), h)); }
            while let ExprView::App(app) = f.view(rt)? {
                h = mix_hash(h, hash(app.arg(rt)?));
                f = app.fn_(rt)?;
            }
            mix_hash(h, hash(f))
        }
    })
}

lean_rt::prim! {
    fn congr_eq[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindTypesGrindIsCongruent => (map, lhs, rhs) -> bool {
        congr_eq_of(rt, map, lhs.borrow(), rhs.borrow())
    }
}

fn congr_eq_of<C: Core>(rt: &mut Rt<H<C>>, map: Ref<nodes::NodeMap>, lhs: Term, rhs: Term) -> R<bool> {
    let same = |l: Term, r: Term| nodes::equal_roots(map, l, r);
    let equal = match pattern(rt, lhs)? {
        Pattern::Forall(d, b) => match rhs.view(rt)? {
            ExprView::ForallE(v) => same(d, v.binder_type(rt)?) && same(b, v.body(rt)?),
            _ => false,
        },
        Pattern::Eq(l, r) => matches!(pattern(rt, rhs)?, Pattern::Eq(a, b) if same(l, a) && same(r, b) || same(l, b) && same(r, a)),
        Pattern::Proof(p) => matches!(pattern(rt, rhs)?, Pattern::Proof(q) if same(p, q)),
        Pattern::Decidable(p) => matches!(pattern(rt, rhs)?, Pattern::Decidable(q) if same(p, q)),
        Pattern::Other => {
            let (ExprView::App(mut l), ExprView::App(mut r)) = (lhs.view(rt)?, rhs.view(rt)?) else { return Ok(false); };
            let higher_order = fun_cc(map, lhs);
            if higher_order != fun_cc(map, rhs) { return Ok(false); }
            loop {
                if !same(l.arg(rt)?, r.arg(rt)?) { break false; }
                let (lf, rf) = (l.fn_(rt)?, r.fn_(rt)?);
                if higher_order { break same(lf, rf); }
                match (lf.view(rt)?, rf.view(rt)?) {
                    (ExprView::App(x), ExprView::App(y)) => { l = x; r = y; }
                    (ExprView::App(_), _) | (_, ExprView::App(_)) => break false,
                    _ => break same(lf, rf),
                }
            }
        }
    };
    Ok(equal)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(congr_hash::<C>());
    rt.over_sig(congr_eq::<C>());
}

#[cfg(test)]
mod tests;
