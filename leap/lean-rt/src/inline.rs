//! Inlining of small functions into their callers' decoded bodies, before flattening: a call `let x := g ys; rest`
//! becomes `g`'s body with its parameters replaced by `ys`, its other variables and join points renumbered after the
//! caller's, and its returns jumps to a new join point `(x) := rest` (a call in tail position keeps them returns).
use crate::ir::*;
use crate::obj::*;
use crate::views::{IrAltView, IrFnBodyView};
use crate::views as lean;
use std::rc::Rc;

/// The largest body (instructions and terminators) that calls run inline.
pub const MAX_OPS: usize = 64;

/// Whether a Lean IR body fits the inlining budget, without decoding types or resolving its callees.
pub fn within_budget(mut body: Ref<'_, lean::IrFnBody>, mut budget: usize) -> bool {
    let mut pending = Vec::new();
    loop {
        if let IrFnBodyView::Jdecl(j) = body.view() {
            pending.push(j.b());
            body = j.v();
            continue;
        }
        if budget == 0 {
            return false;
        }
        budget -= 1;
        let next = match body.view() {
            IrFnBodyView::Jdecl(_) => unreachable!(),
            IrFnBodyView::Vdecl(x) => Some(x.b()),
            IrFnBodyView::Set(x) => Some(x.b()),
            IrFnBodyView::SetTag(x) => Some(x.b()),
            IrFnBodyView::Uset(x) => Some(x.b()),
            IrFnBodyView::Sset(x) => Some(x.b()),
            IrFnBodyView::Inc(x) => Some(x.b()),
            IrFnBodyView::Dec(x) => Some(x.b()),
            IrFnBodyView::Del(x) => Some(x.b()),
            IrFnBodyView::Case(x) => {
                for a in x.cs().iter() {
                    pending.push(match a.view() {
                        IrAltView::Ctor(c) => c.b(),
                        IrAltView::Default(d) => d.b(),
                    });
                }
                None
            }
            IrFnBodyView::Ret(_) | IrFnBodyView::Jmp(_) | IrFnBodyView::Unreachable => None,
        };
        if let Some(next) = next {
            body = next;
            continue;
        }
        match pending.pop() {
            Some(next) => body = next,
            None => return true,
        }
    }
}

/// The number of instructions and terminators of `code`.
pub fn size(code: &Code) -> usize {
    fn block(b: &Block) -> usize {
        b.instrs.len()
            + 1
            + match &*b.term {
                Term::Case(_, _, _, alts) => alts.iter().map(|(_, _, b)| block(b)).sum(),
                _ => 0,
            }
    }
    block(&code.body) + code.jps.iter().map(|j| block(&j.body)).sum::<usize>()
}

/// Inline into `code` the calls `callee` gives a body for (one level: inlined bodies are not inlined into).
pub fn inline(code: &mut Code, callee: &mut dyn FnMut(u32) -> Option<Rc<Code>>) {
    let mut cx = Cx { jps: std::mem::take(&mut code.jps), nvars: code.nvars, callee };
    let body = std::mem::replace(&mut code.body, empty());
    code.body = cx.block(body);
    // Join points pushed while inlining are inlined into already.
    let n = cx.jps.len();
    for j in 0..n {
        let b = std::mem::replace(&mut cx.jps[j].body, empty());
        cx.jps[j].body = cx.block(b);
    }
    code.jps = cx.jps;
    code.nvars = cx.nvars;
}

fn empty() -> Block {
    Block { instrs: Vec::new(), term: Box::new(Term::Unreachable) }
}

struct Cx<'a> {
    jps: Vec<JoinPoint>,
    nvars: u32,
    callee: &'a mut dyn FnMut(u32) -> Option<Rc<Code>>,
}

impl Cx<'_> {
    fn block(&mut self, b: Block) -> Block {
        let Block { instrs: ins, term } = b;
        let mut instrs = Vec::with_capacity(ins.len());
        let mut it = ins.into_iter();
        while let Some(i) = it.next() {
            if let Instr::VDecl(x, ty, Expr::Fap(g, ys)) = &i
                && let Some(c) = (self.callee)(*g)
            {
                let rest = Block { instrs: it.collect(), term };
                let tail = rest.instrs.is_empty() && matches!(&*rest.term, Term::Ret(Arg::Var(r)) if r == x);
                // The rest is inlined into first: its join points precede the callee's.
                let rest = if tail { rest } else { self.block(rest) };
                let off = self.jps.len() as u32;
                let k = off + c.jps.len() as u32;
                let Some((body, jps, n)) = instantiate(&c, ys, self.nvars, off, (!tail).then_some(k)) else {
                    // An erased argument cannot replace a variable operand. Keep the call and the
                    // continuation whose calls have already been inlined.
                    instrs.push(i);
                    instrs.extend(rest.instrs);
                    return Block { instrs, term: rest.term };
                };
                self.nvars += n;
                self.jps.extend(jps);
                if !tail {
                    self.jps.push(JoinPoint { params: vec![Param { x: *x, borrow: false, ty: ty.clone() }], body: rest });
                }
                instrs.extend(body.instrs);
                return Block { instrs, term: body.term };
            }
            instrs.push(i);
        }
        let term = match *term {
            Term::Case(t, x, ty, alts) => Term::Case(t, x, ty, alts.into_iter().map(|(c, s, b)| (c, s, self.block(b))).collect()),
            t => t,
        };
        Block { instrs, term: Box::new(term) }
    }
}

/// `c`'s body and join points with its parameters replaced by `ys`, its other variables `v` renamed `base + v`, its
/// join points numbered from `off`, and its returns jumps to join point `ret` when given; and the variables it adds.
/// `None` when an erased argument would stand where a variable must.
fn instantiate(c: &Code, ys: &[Arg], base: u32, off: u32, ret: Option<u32>) -> Option<(Block, Vec<JoinPoint>, u32)> {
    let mut map: Vec<Arg> = (0..c.nvars).map(|v| Arg::Var(base + v)).collect();
    for (&p, y) in c.params.iter().zip(ys) {
        map[p as usize] = y.clone();
    }
    let r = Rn { map, off, ret };
    let body = r.block(&c.body)?;
    let mut jps = Vec::with_capacity(c.jps.len());
    for j in &c.jps {
        let params = j.params.iter().map(|p| Some(Param { x: r.var(p.x)?, borrow: p.borrow, ty: p.ty.clone() })).collect::<Option<Vec<_>>>()?;
        jps.push(JoinPoint { params, body: r.block(&j.body)? });
    }
    Some((body, jps, c.nvars))
}

struct Rn {
    map: Vec<Arg>,
    off: u32,
    ret: Option<u32>,
}

impl Rn {
    fn arg(&self, a: &Arg) -> Arg {
        match a {
            Arg::Var(v) => self.map[*v as usize].clone(),
            Arg::Erased => Arg::Erased,
        }
    }
    fn args(&self, ys: &[Arg]) -> Vec<Arg> {
        ys.iter().map(|a| self.arg(a)).collect()
    }
    fn var(&self, v: u32) -> Option<u32> {
        match self.map[v as usize] {
            Arg::Var(w) => Some(w),
            Arg::Erased => None,
        }
    }
    fn block(&self, b: &Block) -> Option<Block> {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for i in &b.instrs {
            instrs.push(match i {
                Instr::VDecl(x, ty, e) => Instr::VDecl(self.var(*x)?, ty.clone(), self.expr(e)?),
                Instr::Set(x, i, y) => Instr::Set(self.var(*x)?, *i, self.arg(y)),
                Instr::SetTag(x, c) => Instr::SetTag(self.var(*x)?, *c),
                Instr::USet(x, i, y) => Instr::USet(self.var(*x)?, *i, self.var(*y)?),
                Instr::SSet(x, n, o, y, t) => Instr::SSet(self.var(*x)?, *n, *o, self.var(*y)?, t.clone()),
                Instr::Inc(x, n, p) => Instr::Inc(self.var(*x)?, *n, *p),
                Instr::Dec(x, n, p) => Instr::Dec(self.var(*x)?, *n, *p),
                Instr::Del(x) => Instr::Del(self.var(*x)?),
            });
        }
        let term = match &*b.term {
            Term::Case(t, x, ty, alts) => Term::Case(t.clone(), self.var(*x)?, ty.clone(), alts.iter().map(|(c, s, b)| Some((*c, *s, self.block(b)?))).collect::<Option<Vec<_>>>()?),
            Term::Ret(a) => match self.ret {
                Some(k) => Term::Jmp(k, vec![self.arg(a)]),
                None => Term::Ret(self.arg(a)),
            },
            Term::Jmp(j, ys) => Term::Jmp(j + self.off, self.args(ys)),
            Term::Unreachable => Term::Unreachable,
        };
        Some(Block { instrs, term: Box::new(term) })
    }
    fn expr(&self, e: &Expr) -> Option<Expr> {
        Some(match e {
            Expr::Ctor(i, ys) => Expr::Ctor(i.clone(), self.args(ys)),
            Expr::Reset(n, y) => Expr::Reset(*n, self.var(*y)?),
            Expr::Reuse(y, i, u, ys) => Expr::Reuse(self.var(*y)?, i.clone(), *u, self.args(ys)),
            Expr::Proj(i, y) => Expr::Proj(*i, self.var(*y)?),
            Expr::UProj(i, y) => Expr::UProj(*i, self.var(*y)?),
            Expr::SProj(n, o, y) => Expr::SProj(*n, *o, self.var(*y)?),
            Expr::Fap(g, ys) => Expr::Fap(*g, self.args(ys)),
            Expr::Pap(g, ys) => Expr::Pap(*g, self.args(ys)),
            Expr::Ap(y, ys) => Expr::Ap(self.var(*y)?, self.args(ys)),
            Expr::Box(t, y) => Expr::Box(t.clone(), self.var(*y)?),
            Expr::Unbox(y) => Expr::Unbox(self.var(*y)?),
            Expr::Lit(l) => Expr::Lit(l.clone()),
            Expr::IsShared(y) => Expr::IsShared(self.var(*y)?),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn erased_variable_operands_keep_the_call_and_inline_its_continuation() {
        let needs_variable = Rc::new(Code { params: vec![0], nvars: 2, jps: vec![], body: Block {
            instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Proj(0, 0))],
            term: Box::new(Term::Ret(Arg::Var(1))),
        }});
        let identity = Rc::new(Code { params: vec![0], nvars: 1, jps: vec![], body: Block {
            instrs: vec![], term: Box::new(Term::Ret(Arg::Var(0))),
        }});
        for tail in [false, true] {
            let mut caller = Code { params: vec![0], nvars: 4, jps: vec![], body: Block {
                instrs: vec![
                    Instr::VDecl(1, Ty::Object, Expr::Fap(0, vec![Arg::Erased])),
                    Instr::VDecl(2, Ty::Object, Expr::Fap(1, vec![Arg::Var(0)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(if tail { 2 } else { 1 }))),
            }};
            inline(&mut caller, &mut |f| Some(if f == 0 { needs_variable.clone() } else { identity.clone() }));
            assert!(matches!(&caller.body.instrs[..], [Instr::VDecl(1, _, Expr::Fap(0, ys))] if matches!(&ys[..], [Arg::Erased])));
            if tail {
                assert!(matches!(&*caller.body.term, Term::Ret(Arg::Var(0))));
                assert!(caller.jps.is_empty());
            } else {
                assert!(matches!(&*caller.body.term, Term::Jmp(0, ys) if matches!(&ys[..], [Arg::Var(0)])));
                assert_eq!(caller.jps.len(), 1);
                assert_eq!(caller.jps[0].params[0].x, 2);
                assert!(matches!(&*caller.jps[0].body.term, Term::Ret(Arg::Var(1))));
            }
        }
    }
}
