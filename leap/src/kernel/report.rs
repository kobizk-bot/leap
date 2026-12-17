//! A kernel exception as data that outlives the kernel input it came from: Lean 4.35's `Kernel.Exception` with
//! its terms, names and levels in tables of their own and its local context in order. The kernel's terms keep no
//! binder names or kinds; those of a binder the elaborator gave the kernel are the elaborator's, read back through
//! the translation memo, and a local the kernel opened itself is anonymous.
use leap_kernel::error::KernelException;
use leap_kernel::parse::Input;
use leap_kernel::term::{self as kt, Node, Univ};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Part {
    Str(String),
    Num(u64),
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Binder {
    /// An index into `names`, `None` for a binder the kernel made.
    pub name: Option<u32>,
    /// `BinderInfo`: default, implicit, strict implicit, instance implicit.
    pub info: u8,
    /// For a binder of a constructor's type the elaborator gave the kernel in an earlier declaration, that
    /// constructor (an index into `names`) and the binder's position in its type.
    pub origin: Option<(u32, u32)>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Level {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// A term node; children are indices into `nodes`, names into `names`, levels into `levels`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Term {
    Bound(u32),
    /// The local of that position in `locals`.
    Free(u32),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(Binder, u32, u32),
    Pi(Binder, u32, u32),
    Let(Binder, u32, u32, u32),
    Proj(u32, u32, u32),
    Nat(String),
    Str(String),
}

/// A local of the exception's context: its binder, type and value, over the locals before it.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Local {
    pub binder: Binder,
    pub ty: u32,
    pub value: Option<u32>,
}

/// `Kernel.Exception`'s constructors, their names, terms and messages as indices into the tables.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Exception {
    UnknownConstant { name: u32 },
    AlreadyDeclared { name: u32 },
    DeclTypeMismatch { name: u32, expected_type: u32, given_type: u32 },
    DeclHasMVars { name: u32, expr: u32 },
    DeclHasFVars { name: u32, expr: u32 },
    FunExpected { expr: u32 },
    TypeExpected { expr: u32 },
    LetTypeMismatch { name: u32, given_type: u32, expected_type: u32 },
    ExprTypeMismatch { expr: u32, expected_type: u32 },
    AppTypeMismatch { app: u32, fn_type: u32, arg_type: u32 },
    InvalidProj { proj: u32 },
    ThmTypeIsNotProp { name: u32, ty: u32 },
    Other(String),
    DeterministicTimeout,
    ExcessiveMemory,
    DeepRecursion,
    Interrupted,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Report {
    pub names: Vec<Vec<Part>>,
    pub levels: Vec<Level>,
    pub terms: Vec<Term>,
    /// The local context: the kernel's locals by index, then its bound context outermost first, whose terms refer
    /// to the bound locals before them by de Bruijn index.
    pub locals: Vec<Local>,
    /// How many of `locals` are the bound context.
    pub bound: u32,
    /// The constants the kernel installed provisionally for the failing declaration, in installation order: name,
    /// universe parameters and type, the environment of the exception's terms.
    pub provisional: Vec<(u32, Vec<u32>, u32)>,
    pub exception: Exception,
}

impl Report {
    pub(crate) fn exhausted(&self) -> bool {
        matches!(self.exception, Exception::DeterministicTimeout)
    }

    pub fn without_terms(exception: Exception) -> Self {
        Self { names: Vec::new(), levels: Vec::new(), terms: Vec::new(), locals: Vec::new(), bound: 0, provisional: Vec::new(), exception }
    }

    pub fn already_declared(names: &crate::name::Names, name: crate::name::Name) -> Self {
        let mut report = Self::without_terms(Exception::AlreadyDeclared { name: 0 });
        report.names.push(names.parts(name).into_iter().map(|part| match part {
            crate::name::Part::Str(s) => Part::Str(names.sym_str(s).into()),
            crate::name::Part::Num(i) => Part::Num(i),
        }).collect());
        report
    }
}

/// The elaborator's binder name and `BinderInfo` of a kernel binder node, read back through the translation memo.
pub type Binders<'a> = &'a dyn Fn(kt::Expr) -> Option<(Vec<Part>, u8)>;

struct Builder<'a> {
    k: &'a Input,
    binders: Binders<'a>,
    names: FxHashMap<kt::Name, u32>,
    levels: FxHashMap<kt::Level, u32>,
    terms: FxHashMap<kt::Expr, u32>,
    out: Report,
}

impl Builder<'_> {
    fn binder(&mut self, x: kt::Expr) -> Binder {
        match (self.binders)(x) {
            Some((parts, info)) => {
                let i = self.out.names.len() as u32;
                self.out.names.push(parts);
                Binder { name: Some(i), info, origin: None }
            }
            None => Binder { name: None, info: 0, origin: None },
        }
    }

    fn name(&mut self, n: kt::Name) -> u32 {
        if let Some(&i) = self.names.get(&n) {
            return i;
        }
        let mut parts = Vec::new();
        let mut x = n;
        loop {
            match self.k.name_key(x).clone() {
                leap_kernel::env::NameKey::Root => break,
                leap_kernel::env::NameKey::Str(p, s) => {
                    parts.push(Part::Str(s.to_string()));
                    x = p;
                }
                leap_kernel::env::NameKey::Num(p, i) => {
                    parts.push(Part::Num(num_traits::ToPrimitive::to_u64(&i).expect("a name component within u64")));
                    x = p;
                }
            }
        }
        parts.reverse();
        let i = self.out.names.len() as u32;
        self.out.names.push(parts);
        self.names.insert(n, i);
        i
    }

    fn level(&mut self, l: kt::Level) -> u32 {
        if let Some(&i) = self.levels.get(&l) {
            return i;
        }
        let x = match self.k.get_level(l) {
            Univ::Zero => Level::Zero,
            Univ::Succ(a) => Level::Succ(self.level(a)),
            Univ::Max(a, b) => Level::Max(self.level(a), self.level(b)),
            Univ::IMax(a, b) => Level::IMax(self.level(a), self.level(b)),
            Univ::Param(n) => Level::Param(self.name(n)),
        };
        let i = self.out.levels.len() as u32;
        self.out.levels.push(x);
        self.levels.insert(l, i);
        i
    }

    fn term(&mut self, e: kt::Expr) -> u32 {
        // Children first, iteratively, to bound the native stack.
        let mut stack = vec![(e, false)];
        while let Some((x, done)) = stack.pop() {
            if self.terms.contains_key(&x) {
                continue;
            }
            let node = self.k.get_node(x);
            let kids: Vec<kt::Expr> = match &node {
                Node::App(f, a) | Node::Lam(f, a) | Node::Pi(f, a) => vec![*f, *a],
                Node::Let(t, v, b) => vec![*t, *v, *b],
                Node::Proj(_, _, y) => vec![*y],
                _ => vec![],
            };
            if !done && kids.iter().any(|c| !self.terms.contains_key(c)) {
                stack.push((x, true));
                stack.extend(kids.iter().filter(|c| !self.terms.contains_key(c)).map(|&c| (c, false)));
                continue;
            }
            let at = |me: &Self, c: kt::Expr| me.terms[&c];
            let t = match node {
                Node::Bound(i) => Term::Bound(i),
                Node::Free(i) => Term::Free(i),
                Node::Sort(l) => Term::Sort(self.level(l)),
                Node::Const(n, us) => {
                    let n = self.name(n);
                    let us = us.as_slice().iter().map(|&l| self.level(l)).collect();
                    Term::Const(n, us)
                }
                Node::App(f, a) => Term::App(at(self, f), at(self, a)),
                Node::Lam(t, b) => Term::Lam(self.binder(x), at(self, t), at(self, b)),
                Node::Pi(t, b) => Term::Pi(self.binder(x), at(self, t), at(self, b)),
                Node::Let(t, v, b) => Term::Let(self.binder(x), at(self, t), at(self, v), at(self, b)),
                Node::Proj(s, i, y) => Term::Proj(self.name(s), i, at(self, y)),
                Node::Nat(n) => Term::Nat(n.to_string()),
                Node::Str(s) => Term::Str(s.as_str().to_string()),
            };
            let i = self.out.terms.len() as u32;
            self.out.terms.push(t);
            self.terms.insert(x, i);
        }
        self.terms[&e]
    }

    fn local(&mut self, d: &leap_kernel::error::LocalDeclaration) -> Local {
        let mut binder = match d.binder {
            Some(b) => self.binder(b),
            None => Binder { name: None, info: 0, origin: None },
        };
        // A field of an earlier declaration's constructor (the nested-inductive translation's): that constructor and
        // the binder's position.
        if binder.name.is_none() {
            binder.origin = d.binder_origin.map(|(c, i)| (self.name(c), i));
        }
        Local { binder, ty: self.term(d.ty), value: d.value.map(|v| self.term(v)) }
    }
}

/// The report of the refusal `e`, whose handles are `k`'s, the elaborator's binders read back by `binders`.
pub fn of_error(k: &Input, e: &leap_kernel::error::Error, binders: Binders<'_>) -> Report {
    let out = Report::without_terms(Exception::Interrupted);
    let mut b = Builder { k, binders, names: FxHashMap::default(), levels: FxHashMap::default(), terms: FxHashMap::default(), out };
    for s in e.provisional_constants() {
        let c = (b.name(s.name), s.params.iter().map(|&p| b.name(p)).collect(), b.term(s.ty));
        b.out.provisional.push(c);
    }
    let ex = e.exception();
    let lctx = match ex {
        KernelException::FunExpected { lctx, .. }
        | KernelException::TypeExpected { lctx, .. }
        | KernelException::LetTypeMismatch { lctx, .. }
        | KernelException::ExprTypeMismatch { lctx, .. }
        | KernelException::AppTypeMismatch { lctx, .. }
        | KernelException::InvalidProj { lctx, .. } => Some(lctx),
        _ => None,
    };
    if let Some(lctx) = lctx {
        let mut locals: Vec<_> = lctx.locals.iter().collect();
        locals.sort_by_key(|d| d.index);
        for (i, d) in locals.iter().enumerate() {
            assert_eq!(d.index as usize, i, "the kernel's locals by index");
            let l = b.local(d);
            b.out.locals.push(l);
        }
        for d in &lctx.bound {
            let l = b.local(d);
            b.out.locals.push(l);
        }
        b.out.bound = lctx.bound.len() as u32;
    }
    let exception = match ex {
        KernelException::UnknownConstant { name } => Exception::UnknownConstant { name: b.name(*name) },
        KernelException::AlreadyDeclared { name } => Exception::AlreadyDeclared { name: b.name(*name) },
        KernelException::DeclTypeMismatch { declaration, given_type } => {
            use leap_kernel::declaration::Declaration;
            let signature = match declaration {
                Declaration::Definition { signature, .. } | Declaration::Theorem { signature, .. } | Declaration::Opaque { signature, .. } => signature,
                _ => unreachable!("type mismatch of a declaration without a value"),
            };
            Exception::DeclTypeMismatch { name: b.name(signature.name), expected_type: b.term(signature.ty), given_type: b.term(*given_type) }
        }
        KernelException::DeclHasMVars { name, expr } => Exception::DeclHasMVars { name: b.name(*name), expr: b.term(*expr) },
        KernelException::DeclHasFVars { name, expr } => Exception::DeclHasFVars { name: b.name(*name), expr: b.term(*expr) },
        KernelException::FunExpected { expr, .. } => Exception::FunExpected { expr: b.term(*expr) },
        KernelException::TypeExpected { expr, .. } => Exception::TypeExpected { expr: b.term(*expr) },
        KernelException::LetTypeMismatch { binder, given_type, expected_type, .. } => {
            // The let's binder name, anonymous for a let the kernel was not given by the elaborator.
            let name = match b.binder(*binder).name {
                Some(name) => name,
                None => b.name(0),
            };
            Exception::LetTypeMismatch { name, given_type: b.term(*given_type), expected_type: b.term(*expected_type) }
        }
        KernelException::ExprTypeMismatch { expr, expected_type, .. } => Exception::ExprTypeMismatch { expr: b.term(*expr), expected_type: b.term(*expected_type) },
        KernelException::AppTypeMismatch { app, fn_type, arg_type, .. } => {
            Exception::AppTypeMismatch { app: b.term(*app), fn_type: b.term(*fn_type), arg_type: b.term(*arg_type) }
        }
        KernelException::InvalidProj { proj, .. } => Exception::InvalidProj { proj: b.term(*proj) },
        KernelException::ThmTypeIsNotProp { name, ty } => Exception::ThmTypeIsNotProp { name: b.name(*name), ty: b.term(*ty) },
        KernelException::Other(m) => Exception::Other(m.clone()),
        KernelException::DeterministicTimeout => Exception::DeterministicTimeout,
        KernelException::ExcessiveMemory => Exception::ExcessiveMemory,
        KernelException::DeepRecursion => Exception::DeepRecursion,
        KernelException::Interrupted => Exception::Interrupted,
    };
    b.out.exception = exception;
    b.out
}
