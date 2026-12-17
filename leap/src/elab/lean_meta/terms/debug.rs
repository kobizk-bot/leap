//! Lean's expression debug printer (library/print.cpp). Free variables and metavariables print
//! with the names in the input term. Printing needs neither declarations nor assignments.
#![forbid(unsafe_code)]
use super::*;

use lean_rt::view::Str;
use lean_rt::views::NameView;
use std::fmt::Write;

pub(in crate::elab::lean_meta) fn to_string<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<Obj<Str>> {
    let mut p = Printer { rt, out: String::new(), bound: Vec::new() };
    p.expr(e)?;
    Ok(Obj::<Str>::string_of(&p.out))
}

struct Printer<'a, C: Core> {
    rt: &'a mut Rt<H<C>>,
    out: String,
    /// Named replacements for bound variables, outermost first. An arrow discards its unused binder.
    bound: Vec<Option<Obj<lean::Name>>>,
}

/// Names print as their unescaped components. Expression metavariables with numerical roots
/// get the root M (fix_name). Universe metavariables and ordinary names keep their roots.
fn name(out: &mut String, mut n: Ref<lean::Name>, fix_numerical_root: bool) {
    enum Part<'a> { Str(&'a str), Num(Ref<'a, Nat>) }
    let mut parts = Vec::new();
    loop {
        match n.view() {
            NameView::Anonymous => break,
            NameView::Str(s) => { parts.push(Part::Str(s.str().as_str())); n = s.pre(); }
            NameView::Num(m) => { parts.push(Part::Num(m.i())); n = m.pre(); }
        }
    }
    if parts.is_empty() { out.push_str("[anonymous]"); }
    for (i, part) in parts.into_iter().rev().enumerate() {
        if i != 0 { out.push('.'); }
        match part {
            Part::Str(s) => out.push_str(if s.is_empty() { "«»" } else { s }),
            Part::Num(_) if i == 0 && fix_numerical_root => out.push('M'),
            Part::Num(k) => write!(out, "{}", k.big()).unwrap(),
        }
    }
}

/// The root component of `n`: the name of one component it extends.
fn root(mut n: Ref<lean::Name>) -> Ref<lean::Name> {
    loop {
        let pre = match n.view() {
            NameView::Anonymous => return n,
            NameView::Str(s) => s.pre(),
            NameView::Num(m) => m.pre(),
        };
        if matches!(pre.view(), NameView::Anonymous) { return n; }
        n = pre;
    }
}

fn escaped(out: &mut String, s: &str) {
    for c in s.chars().take_while(|&c| c != '\0') {
        if c == '"' { out.push('\\'); }
        out.push(c);
    }
}

/// A level's constructor index.
fn level_kind(v: LevelView) -> usize {
    match v {
        LevelView::Zero => 0,
        LevelView::Succ(_) => 1,
        LevelView::Max(_) => 2,
        LevelView::Imax(_) => 3,
        LevelView::Param(_) => 4,
        LevelView::Mvar(_) => 5,
    }
}

impl<C: Core> Printer<'_, C> {
    /// The children of `max` or `imax`.
    fn max_args<'l>(&mut self, v: LevelView<'l>) -> R<(Ref<'l, lean::Level>, Ref<'l, lean::Level>)> {
        Ok(match v {
            LevelView::Max(m) => (m.field0(self.rt)?, m.field1(self.rt)?),
            LevelView::Imax(m) => (m.field0(self.rt)?, m.field1(self.rt)?),
            _ => unreachable!("max or imax"),
        })
    }

    fn level(&mut self, mut l: Ref<lean::Level>, child: bool) -> R<()> {
        let v = l.view(self.rt)?;
        let kind = level_kind(v);
        let mut base = v;
        let mut offsets = 0;
        while let LevelView::Succ(s) = base {
            offsets += 1;
            base = s.field0(self.rt)?.view(self.rt)?;
        }
        if let LevelView::Zero = base { write!(self.out, "{offsets}").unwrap(); return Ok(()); }
        let parens = child && matches!(kind, 1..=3);
        if parens { self.out.push('('); }
        match v {
            LevelView::Succ(s) => { self.out.push_str("succ "); let x = s.field0(self.rt)?; self.level(x, true)?; }
            LevelView::Max(_) | LevelView::Imax(_) => {
                self.out.push_str(if kind == 2 { "max" } else { "imax" });
                loop {
                    let w = l.view(self.rt)?;
                    if level_kind(w) != kind { break; }
                    let (a, b) = self.max_args(w)?;
                    self.out.push(' ');
                    self.level(a, true)?;
                    l = b;
                }
                self.out.push(' ');
                self.level(l, true)?;
            }
            LevelView::Param(p) => { let n = p.field0(self.rt)?; name(&mut self.out, n, false); }
            LevelView::Mvar(m) => { self.out.push('?'); let n = m.field0(self.rt)?; name(&mut self.out, n, false); }
            LevelView::Zero => unreachable!("zero prints as its offset"),
        }
        if parens { self.out.push(')'); }
        Ok(())
    }

    fn child(&mut self, e: E) -> R<()> {
        let mut inner = e;
        while let ExprView::Proj(p) = inner.view(self.rt)? { inner = p.struct_(self.rt)?; }
        let parens = matches!(inner.view(self.rt)?, ExprView::App(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::LetE(_) | ExprView::Mdata(_));
        if parens { self.out.push('('); }
        self.expr(e)?;
        if parens { self.out.push(')'); }
        Ok(())
    }

    /// Whether `e` is a non-dependent default-binder `forall`, which prints as an arrow.
    fn arrow(&mut self, e: E) -> R<bool> {
        let ExprView::ForallE(f) = e.view(self.rt)? else { return Ok(false) };
        if f.binder_info(self.rt)? != 0 { return Ok(false); }
        let body = f.body(self.rt)?;
        Ok(!has_loose_bvar(self.rt, body, 0)?)
    }

    fn bound_name(bound: &[Option<Obj<lean::Name>>], idx: usize) -> Option<Ref<'_, lean::Name>> {
        bound.iter().rev().nth(idx).and_then(|n| n.as_ref()).map(Obj::borrow)
    }

    /// pick_unused_name on the body as it would look after opening the surrounding binders.
    fn fresh(&mut self, base: Ref<lean::Name>, body: E) -> R<Obj<lean::Name>> {
        let mut used = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut todo = vec![(body, 1usize)];
        while let Some((e, depth)) = todo.pop() {
            if !seen.insert((e.addr(), depth)) { continue; }
            let rt = &mut *self.rt;
            match e.view(rt)? {
                ExprView::Const(c) => { used.insert(NameKey(root(c.decl_name(rt)?))); }
                ExprView::Fvar(v) => { used.insert(NameKey(v.fvar_id(rt)?)); }
                ExprView::Bvar(b) => {
                    if let Some(i) = b.de_bruijn_index(rt)?.small() && i >= depth {
                        used.extend(Self::bound_name(&self.bound, i - depth).map(NameKey));
                    }
                }
                ExprView::App(a) => todo.extend([(a.fn_(rt)?, depth), (a.arg(rt)?, depth)]),
                ExprView::Lam(b) => todo.extend([(b.binder_type(rt)?, depth), (b.body(rt)?, depth + 1)]),
                ExprView::ForallE(b) => todo.extend([(b.binder_type(rt)?, depth), (b.body(rt)?, depth + 1)]),
                ExprView::LetE(l) => todo.extend([(l.type_(rt)?, depth), (l.value(rt)?, depth), (l.body(rt)?, depth + 1)]),
                ExprView::Mdata(m) => todo.push((m.expr(rt)?, depth)),
                ExprView::Proj(p) => todo.push((p.struct_(rt)?, depth)),
                _ => {}
            }
        }
        let base = if matches!(root(base).view(), NameView::Num(_)) { Obj::<lean::Name>::of_str("x") } else { base.to_owned() };
        let mut chosen = base.clone();
        for i in 1.. {
            if !used.contains(&NameKey(chosen.borrow())) { break; }
            chosen = lean_rt::calls::append_index_after(self.rt, base.clone(), Obj::small(i))?;
        }
        Ok(chosen)
    }

    /// A run of `fun` (`lam` true) or `forall` binders, then the body.
    fn binding(&mut self, mut e: E, lam: bool) -> R<()> {
        let outer = self.bound.len();
        self.out.push_str(if lam { "fun" } else { "forall" });
        loop {
            let (n0, ty, b, bi) = match e.view(self.rt)? {
                ExprView::Lam(v) if lam => (v.binder_name(self.rt)?, v.binder_type(self.rt)?, v.body(self.rt)?, v.binder_info(self.rt)?),
                ExprView::ForallE(v) if !lam && !self.arrow(e)? => (v.binder_name(self.rt)?, v.binder_type(self.rt)?, v.body(self.rt)?, v.binder_info(self.rt)?),
                _ => break,
            };
            let (open, close) = match bi { 0 => (" (", ")"), 1 => (" {", "}"), 2 => (" {{", "}}"), _ => (" [", "]") };
            let n = self.fresh(n0, b)?;
            self.out.push_str(open);
            name(&mut self.out, n.borrow(), false);
            self.out.push_str(" : ");
            self.expr(ty)?;
            self.out.push_str(close);
            self.bound.push(Some(n));
            e = b;
        }
        self.out.push_str(if lam { " => " } else { ", " });
        self.expr(e)?;
        self.bound.truncate(outer);
        Ok(())
    }

    fn expr(&mut self, e: E) -> R<()> {
        match e.view(self.rt)? {
            ExprView::Bvar(v) => {
                let i = v.de_bruijn_index(self.rt)?;
                let bound = i.small().and_then(|i| self.bound.iter().rev().nth(i)).and_then(|n| n.as_ref());
                if let Some(n) = bound { name(&mut self.out, n.borrow(), false); }
                else { write!(self.out, "#{}", i.big() - self.bound.len()).unwrap(); }
            }
            ExprView::Fvar(v) => { let n = v.fvar_id(self.rt)?; name(&mut self.out, n, false); }
            ExprView::Mvar(v) => { let n = v.mvar_id(self.rt)?; self.out.push('?'); name(&mut self.out, n, true); }
            ExprView::Sort(s) => {
                let l = s.u(self.rt)?;
                match l.view(self.rt)? {
                    LevelView::Zero => self.out.push_str("Prop"),
                    LevelView::Succ(t) => {
                        let t = t.field0(self.rt)?;
                        if matches!(t.view(self.rt)?, LevelView::Zero) { self.out.push_str("Type"); }
                        else { self.out.push_str("Type.{"); self.level(t, false)?; self.out.push('}'); }
                    }
                    _ => { self.out.push_str("Sort.{"); self.level(l, false)?; self.out.push('}'); }
                }
            }
            ExprView::Const(c) => {
                let n = c.decl_name(self.rt)?;
                name(&mut self.out, n, false);
                let mut us = c.us(self.rt)?.iter().peekable();
                if us.peek().is_some() {
                    self.out.push_str(".{");
                    while let Some(u) = us.next() {
                        self.level(u, false)?;
                        if us.peek().is_some() { self.out.push_str(", "); }
                    }
                    self.out.push('}');
                }
            }
            ExprView::App(_) => {
                let (f, xs) = spine(self.rt, e)?;
                self.child(f)?;
                for x in xs { self.out.push(' '); self.child(x)?; }
            }
            ExprView::ForallE(v) if self.arrow(e)? => {
                let t = v.binder_type(self.rt)?;
                self.child(t)?;
                self.out.push_str(" -> ");
                self.bound.push(None);
                let b = v.body(self.rt)?;
                if self.arrow(b)? { self.expr(b)?; } else { self.child(b)?; }
                self.bound.pop();
            }
            ExprView::ForallE(_) => self.binding(e, false)?,
            ExprView::Lam(_) => self.binding(e, true)?,
            ExprView::LetE(l) => {
                let b = l.body(self.rt)?;
                let binder = l.decl_name(self.rt)?;
                let n = self.fresh(binder, b)?;
                self.out.push_str(if l.nondep(self.rt)? { "have " } else { "let " });
                name(&mut self.out, n.borrow(), false);
                self.out.push_str(" : ");
                let t = l.type_(self.rt)?;
                self.expr(t)?;
                self.out.push_str(" := ");
                let v = l.value(self.rt)?;
                self.expr(v)?;
                self.out.push_str("; ");
                self.bound.push(Some(n));
                self.expr(b)?;
                self.bound.pop();
            }
            ExprView::Proj(p) => {
                let x = p.struct_(self.rt)?;
                self.child(x)?;
                let i = p.idx(self.rt)?;
                write!(self.out, ".{}", i.big() + 1u8).unwrap();
            }
            ExprView::Mdata(m) => {
                self.out.push_str("[mdata ");
                for entry in m.data(self.rt)?.iter() {
                    name(&mut self.out, entry.fst(), false);
                    self.out.push(':');
                    match entry.snd().view() {
                        DataValueView::OfString(v) => escaped(&mut self.out, v.v().as_str()),
                        DataValueView::OfBool(v) => self.out.push(if v.v() { '1' } else { '0' }),
                        DataValueView::OfName(v) => name(&mut self.out, v.v(), false),
                        DataValueView::OfNat(v) => write!(self.out, "{}", v.v().big()).unwrap(),
                        _ => {}
                    }
                    self.out.push(' ');
                }
                let x = m.expr(self.rt)?;
                self.expr(x)?;
                self.out.push(']');
            }
            ExprView::Lit(l) => match l.field0(self.rt)?.view() {
                LiteralView::NatVal(n) => write!(self.out, "{}", n.val().big()).unwrap(),
                LiteralView::StrVal(s) => { self.out.push('"'); escaped(&mut self.out, s.val().as_str()); self.out.push('"'); }
            },
        }
        Ok(())
    }
}
