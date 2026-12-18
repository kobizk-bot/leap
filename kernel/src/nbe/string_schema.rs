use super::Known;
use crate::{
    env::{Decl, Environment, Kind},
    term::*,
};
use std::sync::Arc;

const BINDINGS: usize = 10;
/// The nodes and levels a `String.ofList` body may span. Lean's spans a few
/// dozen; the bound keeps a shared body from being walked as a large tree.
const SHAPE_BUDGET: u32 = 4096;

pub(super) fn supported(t: &Terms, env: &Environment, known: Known) -> bool {
    let bindings = [
        known.string,
        known.string_of_list,
        known.char_,
        known.char_of_nat,
        known.list,
        known.list_nil,
        known.list_cons,
        known.nat,
        known.nat_zero,
        known.nat_succ,
    ]
    .map(|name| name.and_then(|n| env.decls().get(&n)));
    let decls = bindings.map(|d| d.map(Arc::as_ref));
    if !matches_schema(t, decls) {
        return false;
    }
    let of_list = decls[1];
    match of_list {
        Some(of_list) => of_list_shape(t, env, of_list),
        None => false,
    }
}

/// `String.ofList` is `fun data => C a₁ … aₖ` for a constructor `C`, its body
/// built only from `data`, constants at levels without parameters and
/// applications: one unfolding of an application stops at `C`.
fn of_list_shape(t: &Terms, env: &Environment, of_list: &Decl) -> bool {
    let Kind::Definition { value, .. } = of_list.kind else {
        return false;
    };
    let crate::term::NodeView::Lam(_, body) = t.view_node(value) else {
        return false;
    };
    let mut head = body;
    while let crate::term::NodeView::App(f, _) = t.view_node(head) {
        head = f;
    }
    let crate::term::NodeView::Const(c, _) = t.view_node(head) else {
        return false;
    };
    let Some(constructor) = env.decls().get(&c) else {
        return false;
    };
    if !matches!(constructor.kind, Kind::Constructor { .. }) {
        return false;
    }
    let mut budget = SHAPE_BUDGET;
    ground(t, body, &mut budget)
}

/// Built only from bound variable 0, constants at levels without parameters
/// and applications, within `budget` nodes and levels.
fn ground(t: &Terms, e: Expr, budget: &mut u32) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match t.view_node(e) {
        crate::term::NodeView::Bound(i) => i == 0,
        crate::term::NodeView::Const(_, empty) => {
            if empty {
                return true;
            }
            let ls = t.const_universe_args(e);
            let mut i = 0;
            while i < ls.len() {
                if !closed_level(t, ls[i], budget) {
                    return false;
                }
                i += 1;
            }
            true
        }
        crate::term::NodeView::App(f, a) => ground(t, f, budget) && ground(t, a, budget),
        _ => false,
    }
}

/// A level without universe parameters, within `budget` nodes and levels.
fn closed_level(t: &Terms, l: Level, budget: &mut u32) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match t.u.levels[l as usize] {
        Univ::Zero => true,
        Univ::Param(_) => false,
        Univ::Succ(a) => closed_level(t, a, budget),
        Univ::Max(a, b) => closed_level(t, a, budget) && closed_level(t, b, budget),
        Univ::IMax(a, b) => closed_level(t, a, budget) && closed_level(t, b, budget),
    }
}

fn matches_schema(t: &Terms, bindings: [Option<&Decl>; BINDINGS]) -> bool {
    let [string, of_list, char_, of_nat, list, nil, cons, nat, zero, succ] = bindings;
    let Some(string) = string else {
        return false;
    };
    let Some(of_list) = of_list else {
        return false;
    };
    let Some(char_) = char_ else {
        return false;
    };
    let Some(of_nat) = of_nat else {
        return false;
    };
    let Some(list) = list else {
        return false;
    };
    let Some(nil) = nil else {
        return false;
    };
    let Some(cons) = cons else {
        return false;
    };
    let Some(nat) = nat else {
        return false;
    };
    let Some(zero) = zero else {
        return false;
    };
    let Some(succ) = succ else {
        return false;
    };
    // A safe declaration's literal depends on these through its expansion.
    let safe = [string, of_list, char_, of_nat, list, nil, cons, nat, zero, succ]
        .into_iter()
        .all(|d| !d.unsafe_ && !d.partial);
    if !safe {
        return false;
    }
    let syntax = Syntax(t);
    let mono = |d: &Decl| d.params.is_empty();
    let type_one = |d: &Decl| mono(d) && syntax.sort(d.ty, |l| syntax.succ(l, |l| syntax.zero(l)));
    let list_type = |e, u, i| {
        syntax.app(
            e,
            |f| {
                syntax.constant(f, list.name, |ls| {
                    ls.len() == 1 && matches!(t.u.levels[ls[0] as usize], Univ::Param(p) if p == u)
                })
            },
            |a| syntax.bound(a, i),
        )
    };
    let poly = |d: &Decl| d.params.first().copied().filter(|_| d.params.len() == 1);
    let domain = |e, u| {
        syntax.sort(e, |l| {
            syntax.succ(
                l,
                |l| matches!(t.u.levels[l as usize], Univ::Param(p) if p == u),
            )
        })
    };
    [
        type_one(string),
        mono(of_list)
            && syntax.pi(
                of_list.ty,
                |a| {
                    syntax.app(
                        a,
                        |f| syntax.constant(f, list.name, |ls| ls.len() == 1 && syntax.zero(ls[0])),
                        |a| syntax.constant(a, char_.name, |ls| ls.is_empty()),
                    )
                },
                |b| syntax.constant(b, string.name, |ls| ls.is_empty()),
            ),
        type_one(char_),
        mono(of_nat)
            && syntax.pi(
                of_nat.ty,
                |a| syntax.constant(a, nat.name, |ls| ls.is_empty()),
                |b| syntax.constant(b, char_.name, |ls| ls.is_empty()),
            ),
        poly(list).is_some_and(|u| syntax.pi(list.ty, |a| domain(a, u), |b| domain(b, u))),
        poly(nil).is_some_and(|u| syntax.pi(nil.ty, |a| domain(a, u), |b| list_type(b, u, 0))),
        poly(cons).is_some_and(|u| {
            syntax.pi(
                cons.ty,
                |a| domain(a, u),
                |b| {
                    syntax.pi(
                        b,
                        |a| syntax.bound(a, 0),
                        |b| syntax.pi(b, |a| list_type(a, u, 1), |b| list_type(b, u, 2)),
                    )
                },
            )
        }),
    ]
    .into_iter()
    .all(|ok| ok)
}

struct Syntax<'a>(&'a Terms);
impl Syntax<'_> {
    fn zero(&self, l: Level) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Zero)
    }
    fn succ(&self, l: Level, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Succ(a) if f(a))
    }
    fn sort(&self, e: Expr, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::Sort(l) if f(l))
    }
    fn bound(&self, e: Expr, i: u32) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::Bound(j) if i == j)
    }
    fn constant(&self, e: Expr, n: Name, f: impl FnOnce(&[Level]) -> bool) -> bool {
        match self.0.view_node(e) {
            crate::term::NodeView::Const(m, true) if m == n => f(&[]),
            crate::term::NodeView::Const(m, false) if m == n => f(&self.0.const_universe_args(e)),
            _ => false,
        }
    }
    fn pi(&self, e: Expr, a: impl FnOnce(Expr) -> bool, b: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::Pi(x, y) if a(x) && b(y))
    }
    fn app(&self, e: Expr, f: impl FnOnce(Expr) -> bool, a: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.view_node(e), crate::term::NodeView::App(x, y) if f(x) && a(y))
    }
}

#[cfg(test)]
include!("../../tests/unit/nbe/string_schema.rs");
