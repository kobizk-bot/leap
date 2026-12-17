//! Project a native match problem for Lean's `Problem.toMessageData`.
#![forbid(unsafe_code)]
use super::*;
use crate::elab::matcher::{Alt, Example, Pattern, Problem};
use crate::expr::Expr;
use lean_rt::interp::R as RuntimeResult;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, List, Nat, Prod};
use lean_rt::views::{self as lean, MatchAlt, MatchExample, MatchPattern, MatchProblem};

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn throw_stuck_match(&mut self, problem: &Problem) -> R<()> {
        let reference = self.get_ref().clone();
        let lctx = self.m.mdecl(problem.g).lctx;
        let mut roots = vec![self.m.st().mvar(problem.g)];
        roots.extend_from_slice(&problem.vars);
        for alt in &problem.alts {
            roots.push(alt.rhs);
            for &x in &alt.fvar_decls {
                roots.push(self.m.st().fvar(x));
            }
            for &(lhs, rhs) in &alt.cnstrs {
                roots.extend([lhs, rhs]);
            }
            for pattern in &alt.patterns {
                pattern_roots(&mut self.m, &mut roots, pattern);
            }
        }
        for example in &problem.examples {
            example_roots(&mut roots, example);
        }
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("match problem rendering requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &roots, |rt, spec| {
            let problem = lean_problem(rt, problem)?;
            lean_rt::calls::throw_stuck_match(rt, spec, problem, Erased)
        });
        result.map(|_| ())
    }
}

fn pattern_roots<C: Core>(m: &mut C, roots: &mut Vec<Expr>, pattern: &Pattern) {
    match pattern {
        Pattern::Inaccessible(e) | Pattern::Val(e) => roots.push(*e),
        Pattern::Var(x) => roots.push(m.st().fvar(*x)),
        Pattern::As(x, pattern, h) => {
            roots.extend([m.st().fvar(*x), m.st().fvar(*h)]);
            pattern_roots(m, roots, pattern);
        }
        Pattern::Ctor(_, levels, params, fields) => {
            roots.extend(levels.iter().map(|&u| m.st().sort(u)));
            roots.extend_from_slice(params);
            for field in fields { pattern_roots(m, roots, field); }
        }
        Pattern::ArrayLit(ty, elements) => {
            roots.push(*ty);
            for p in elements { pattern_roots(m, roots, p); }
        }
    }
}

fn example_roots(roots: &mut Vec<Expr>, example: &Example) {
    match example {
        Example::Val(e) => roots.push(*e),
        Example::Ctor(_, examples) | Example::ArrayLit(examples) => {
            for e in examples { example_roots(roots, e); }
        }
        Example::Var(_) | Example::Underscore => {}
    }
}

fn lean_problem<C: Core>(rt: &mut Rt<MetaHost<C>>, p: &Problem) -> RuntimeResult<Obj<MatchProblem>> {
    let alts: RuntimeResult<Vec<_>> = p.alts.iter().map(|alt| lean_alt(rt, alt)).collect();
    let alts = Obj::<List<MatchAlt>>::list_of(alts?.into_iter());
    let goal = handles::mvar_name(&mut rt.host, p.g);
    let vars = Obj::<List<lean::Expr>>::list_of(p.vars.iter().map(|&e| handles::term(&mut rt.host, e)));
    let examples = Obj::<List<MatchExample>>::list_of(p.examples.iter().map(|e| lean_example(&mut rt.host, e)));
    Ok(Obj::<MatchProblem>::new(goal, vars, alts, examples))
}

fn lean_alt<C: Core>(rt: &mut Rt<MetaHost<C>>, alt: &Alt) -> RuntimeResult<Obj<MatchAlt>> {
    let decls: RuntimeResult<Vec<_>> = alt.fvar_decls.iter().map(|&x| {
        let ctx = rt.elab().m.fdecl(x).home;
        let lctx = state::lean_lctx(rt, ctx)?;
        let id = handles::fvar_name(&mut rt.host, x);
        lean_rt::calls::local_context_get(rt, lctx, id)
    }).collect();
    let decls = Obj::<List<lean::LocalDecl>>::list_of(decls?.into_iter());
    let host = &mut rt.host;
    let reference = Obj::<lean::Syntax>::missing();
    let idx = Obj::<Nat>::small(alt.idx);
    let rhs = handles::term(host, alt.rhs);
    let patterns = Obj::<List<MatchPattern>>::list_of(alt.patterns.iter().map(|p| lean_pattern(host, p)));
    let constraints = Obj::<List<Prod<lean::Expr, lean::Expr>>>::list_of(alt.cnstrs.iter().map(|&(lhs, rhs)| {
        Obj::pair(handles::term(host, lhs), handles::term(host, rhs))
    }));
    let overlaps = Obj::<Array<Nat>>::array_of(alt.not_alt_idxs.iter().copied().map(Obj::<Nat>::small));
    Ok(Obj::<MatchAlt>::new(reference, idx, rhs, decls, patterns, constraints, overlaps))
}

fn lean_pattern<C: Core>(host: &mut MetaHost<C>, pattern: &Pattern) -> Obj<MatchPattern> {
    match pattern {
        Pattern::Inaccessible(e) => Obj::<MatchPattern>::inaccessible(handles::term(host, *e)),
        Pattern::Var(x) => Obj::<MatchPattern>::var(handles::fvar_name(host, *x)),
        Pattern::Ctor(name, levels, params, fields) => {
            let name = syntax::lean_name_owned(host, *name);
            let levels = Obj::<List<lean::Level>>::list_of(levels.iter().map(|&u| handles::level(host, u)));
            let params = Obj::<List<lean::Expr>>::list_of(params.iter().map(|&e| handles::term(host, e)));
            let fields = Obj::<List<MatchPattern>>::list_of(fields.iter().map(|p| lean_pattern(host, p)));
            Obj::<MatchPattern>::ctor_(name, levels, params, fields)
        }
        Pattern::Val(e) => Obj::<MatchPattern>::val(handles::term(host, *e)),
        Pattern::ArrayLit(ty, elements) => {
            let ty = handles::term(host, *ty);
            let elements = Obj::<List<MatchPattern>>::list_of(elements.iter().map(|p| lean_pattern(host, p)));
            Obj::<MatchPattern>::array_lit(ty, elements)
        }
        Pattern::As(x, pattern, h) => {
            let x = handles::fvar_name(host, *x);
            let pattern = lean_pattern(host, pattern);
            let h = handles::fvar_name(host, *h);
            Obj::<MatchPattern>::as_(x, pattern, h)
        }
    }
}

fn lean_example<C: Core>(host: &mut MetaHost<C>, e: &Example) -> Obj<MatchExample> {
    match e {
        Example::Var(x) => Obj::<MatchExample>::var(handles::fvar_name(host, *x)),
        Example::Underscore => Obj::<MatchExample>::underscore(),
        Example::Ctor(name, fields) => {
            let name = syntax::lean_name_owned(host, *name);
            let fields = Obj::<List<MatchExample>>::list_of(fields.iter().map(|e| lean_example(host, e)));
            Obj::<MatchExample>::ctor_(name, fields)
        }
        Example::Val(e) => Obj::<MatchExample>::val(handles::term(host, *e)),
        Example::ArrayLit(es) => Obj::<MatchExample>::array_lit(Obj::<List<MatchExample>>::list_of(es.iter().map(|e| lean_example(host, e)))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::typed::Fun;
    use lean_rt::views::FrameSpec;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn match_callbacks_have_their_typed_signatures() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = Meta::<crate::meta::Meta>::load().expect("meta image");
            let rt = &mut layer.rt;
            let render = fun(rt, "Leap.throwStuckMatch");
            let _: Fun<(Obj<FrameSpec>, Obj<MatchProblem>, Erased), Obj> = rt.typed_fn(render);
            let get = fun(rt, "Lean.LocalContext.get!");
            let _: Fun<(Obj, Obj<lean::FVarId>), Obj> = rt.typed_fn(get);
        }).unwrap().join().unwrap();
    }
}
