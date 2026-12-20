//! Lean's `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check`: reduction, conversion and type inference of terms in a
//! local context, outside any declaration. A query term carries its local context as its first `n` λ/let binders;
//! let values stay definitions of their locals. The context is not type checked, as in Lean; inference checks the
//! term itself, and a refusal is the kernel's structured exception.
use super::Input;
use crate::check::{Checker, Result};
use crate::nbe::Store;
use crate::term::{Expr, Name};
use rustc_hash::FxHashSet;

/// A query: Lean's `Kernel.whnf`, `Kernel.check` or `Kernel.isDefEq`.
#[derive(Clone, Copy)]
enum Query {
    Whnf(Expr),
    Infer(Expr),
    DefEq(Expr, Expr),
}

/// A query's answer: a term, or whether two terms are definitionally equal.
enum Answer {
    Term(Expr),
    DefEq(bool),
}

impl Input {
    /// The weak head normal form of `e` under its first `n` binders, closed over them again as λs, with universe
    /// parameters `params`. Queued checks are finished first.
    pub fn whnf_under(&mut self, params: Vec<Name>, e: Expr, n: usize) -> Result<Expr> {
        match self.query(params, Query::Whnf(e), n)? {
            Answer::Term(w) => Ok(w),
            Answer::DefEq(_) => unreachable!("a reduction answers a term"),
        }
    }
    /// The type of `e` under its first `n` binders, inferred with full checking and closed over them again as Πs,
    /// with universe parameters `params`. Queued checks are finished first; a refusal carries the kernel's
    /// structured exception.
    pub fn infer_under(&mut self, params: Vec<Name>, e: Expr, n: usize) -> Result<Expr> {
        match self.query(params, Query::Infer(e), n)? {
            Answer::Term(ty) => Ok(ty),
            Answer::DefEq(_) => unreachable!("an inference answers a term"),
        }
    }
    /// Whether `a` and `b` are definitionally equal under their first `n` binders, which must be the same local
    /// context, with universe parameters `params`. Queued checks are finished first.
    pub fn is_def_eq_under(&mut self, params: Vec<Name>, a: Expr, b: Expr, n: usize) -> Result<bool> {
        match self.query(params, Query::DefEq(a, b), n)? {
            Answer::DefEq(equal) => Ok(equal),
            Answer::Term(_) => unreachable!("a conversion answers whether it holds"),
        }
    }
    /// `query` under the first `n` binders of its terms, from the native verdicts the input knows. A query that
    /// reaches a binary Nat operation without a native verdict stops; the operation's verdict is recorded and the
    /// query asked again.
    fn query(&mut self, params: Vec<Name>, query: Query, n: usize) -> Result<Answer> {
        // Every handle is one of this input's, as a declaration's are (`Signature::into_decl`).
        for &param in &params {
            self.valid_name(param)?;
        }
        match query {
            Query::Whnf(e) | Query::Infer(e) => self.valid_expr(e)?,
            Query::DefEq(a, b) => {
                self.valid_expr(a)?;
                self.valid_expr(b)?;
            }
        }
        self.flush()?;
        if params.len() > 1 && super::has_duplicates(&params) {
            return Err(crate::error::duplicate_universe(&self.env, &params));
        }
        match query {
            Query::Whnf(e) | Query::Infer(e) => {
                if self.t.has_free_at(e) {
                    return Err("query term contains free locals".into());
                }
                self.check_string_literals(e)?;
            }
            Query::DefEq(a, b) => {
                if self.t.has_free_at(a) || self.t.has_free_at(b) {
                    return Err("query term contains free locals".into());
                }
                self.check_string_literals(a)?;
                self.check_string_literals(b)?;
            }
        }
        let known = self.live_known();
        let mut store = Store::with_verdicts(known, self.pooled_verdicts(known));
        let config = crate::limits::Limits::declaring().config;
        let live = self.live_context();
        loop {
            let mut ck = Checker::new(config, std::mem::take(&mut self.t), &self.env, &live, store, params.clone());
            ck.en.native_on_demand();
            let r = answer(&mut ck, query, n);
            let wanted = ck.en.wanted();
            (self.t, store) = ck.into_parts();
            match wanted {
                Some(op) => {
                    crate::native::authorized(&mut self.t, &self.env, &crate::synthetic::Context::LIVE, store.verdicts(), op);
                }
                None => return r,
            }
        }
    }
}

/// The answer to `query` under the first `n` binders of its terms.
fn answer(ck: &mut Checker<'_>, query: Query, n: usize) -> Result<Answer> {
    match query {
        Query::Whnf(e) => {
            let (locals, bodies) = open(ck, &[e], n)?;
            let w = ck.reduce(bodies[0])?;
            check_levels(ck, w)?;
            Ok(Answer::Term(if locals.is_empty() { w } else { ck.bind(&locals, w, true) }))
        }
        Query::Infer(e) => {
            let (locals, bodies) = open(ck, &[e], n)?;
            let ty = ck.infer(bodies[0], true)?;
            check_levels(ck, ty)?;
            Ok(Answer::Term(if locals.is_empty() { ty } else { ck.bind(&locals, ty, false) }))
        }
        Query::DefEq(a, b) => {
            let (_, bodies) = open(ck, &[a, b], n)?;
            Ok(Answer::DefEq(ck.defeq(bodies[0], bodies[1])?))
        }
    }
}

/// Open the first `n` binders of each term in `es` as the same locals, taken from the first term's binders.
fn open(ck: &mut Checker<'_>, es: &[Expr], n: usize) -> Result<(Vec<Expr>, Vec<Expr>)> {
    let mut locals: Vec<Expr> = Vec::new();
    let mut bodies = Vec::new();
    for (q, &e) in es.iter().enumerate() {
        let mut body = e;
        let mut i = 0;
        while i < n {
            body = match ck.en.t.view_node(body) {
                crate::term::NodeView::Lam(ty, b) => {
                    if q == 0 {
                        let ty = ck.en.t.subst_many(ty, &locals);
                        locals.push(ck.local(ty, None, None));
                    }
                    b
                }
                crate::term::NodeView::Let(ty, v, b) => {
                    if q == 0 {
                        let ty = ck.en.t.subst_many(ty, &locals);
                        let v = ck.en.t.subst_many(v, &locals);
                        locals.push(ck.local(ty, Some(v), None));
                    }
                    b
                }
                _ => return Err(format!("query term {q} has fewer than {n} local binders").into()),
            };
            i += 1;
        }
        bodies.push(ck.en.t.subst_many(body, &locals));
    }
    Ok((locals, bodies))
}

/// Check that every universe level occurring in `root` is allowed under `ck`'s universe parameters.
fn check_levels(ck: &Checker<'_>, root: Expr) -> Result<()> {
    let t = &ck.en.t;
    let params = &ck.en.params;
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(expr) = todo.pop() {
        if !seen.insert(expr) {
            continue;
        }
        match t.view_node(expr) {
            crate::term::NodeView::Sort(level) => {
                if !t.u.level_allowed(level, params) {
                    return Err(crate::error::undefined_universe(ck.en.env, &t.u.levels, level, params));
                }
            }
            crate::term::NodeView::Const(_, empty) => {
                if !empty {
                    let ls = t.const_universe_args(expr);
                    let mut i = 0;
                    while i < ls.len() {
                        let level = ls[i];
                        if !t.u.level_allowed(level, params) {
                            return Err(crate::error::undefined_universe(ck.en.env, &t.u.levels, level, params));
                        }
                        i += 1;
                    }
                }
            }
            crate::term::NodeView::Pi(a, b)
            | crate::term::NodeView::Lam(a, b)
            | crate::term::NodeView::App(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            crate::term::NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            crate::term::NodeView::Proj(_, _, s) => {
                todo.push(s);
            }
            crate::term::NodeView::Bound(_)
            | crate::term::NodeView::Free(_)
            | crate::term::NodeView::Nat
            | crate::term::NodeView::Str => {}
        }
    }
    Ok(())
}

#[cfg(test)]
include!("../../tests/unit/parse/query.rs");
