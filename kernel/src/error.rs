//! Structured kernel failures. Expression handles belong to the returning input;
//! rollback invalidates them just like any other handles allocated in a transaction.
use crate::{
    declaration::{Declaration, Signature},
    env::Environment,
    term::{Expr, Name, Node, Terms, Univ},
};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{fmt, sync::Arc};

pub type Error = crate::error_ast::Error<Diagnostic>;

/// A local's identity is its `Node::Free` index. Bound declarations are ordered
/// outermost first; their types use de Bruijn indices in the preceding context.
#[derive(Clone, Debug, Default)]
pub struct LocalContext {
    pub locals: Vec<LocalDeclaration>,
    pub bound: Vec<LocalDeclaration>,
}
#[derive(Clone, Debug)]
pub struct LocalDeclaration {
    pub index: u32,
    pub ty: Expr,
    pub value: Option<Expr>,
    /// The source Π/λ/let opened for this local, or `None` for internal locals.
    pub binder: Option<Expr>,
    /// Original constructor and zero-based binder position in its full type telescope.
    pub binder_origin: Option<(Name, u32)>,
}

impl LocalContext {
    fn import_exprs(self, importer: &mut Importer<'_>) -> Self {
        let mut locals = Vec::with_capacity(self.locals.len());
        for local in self.locals {
            locals.push(local.import_exprs(importer));
        }
        let mut bound = Vec::with_capacity(self.bound.len());
        for local in self.bound {
            bound.push(local.import_exprs(importer));
        }
        Self { locals, bound }
    }
}
impl LocalDeclaration {
    fn import_exprs(self, importer: &mut Importer<'_>) -> Self {
        let ty = importer.expr(self.ty);
        let value = match self.value {
            Some(value) => Some(importer.expr(value)),
            None => None,
        };
        let binder = match self.binder {
            Some(binder) => Some(importer.expr(binder)),
            None => None,
        };
        Self { index: self.index, ty, value, binder, binder_origin: self.binder_origin }
    }
}

/// Lean 4.35's `Lean.Kernel.Exception`. The returning `Input` supplies the
/// environment; expressions and names use that input's public storage handles.
/// Binders are the source binder nodes; the kernel keeps no binder names.
#[derive(Clone, Debug)]
pub enum KernelException {
    UnknownConstant {
        name: Name,
    },
    AlreadyDeclared {
        name: Name,
    },
    DeclTypeMismatch {
        declaration: Declaration,
        given_type: Expr,
    },
    DeclHasMVars {
        name: Name,
        expr: Expr,
    },
    DeclHasFVars {
        name: Name,
        expr: Expr,
    },
    FunExpected {
        lctx: LocalContext,
        expr: Expr,
    },
    TypeExpected {
        lctx: LocalContext,
        expr: Expr,
    },
    /// `binder` is the source let node whose value has the wrong type.
    LetTypeMismatch {
        lctx: LocalContext,
        binder: Expr,
        given_type: Expr,
        expected_type: Expr,
    },
    ExprTypeMismatch {
        lctx: LocalContext,
        expr: Expr,
        expected_type: Expr,
    },
    AppTypeMismatch {
        lctx: LocalContext,
        app: Expr,
        fn_type: Expr,
        arg_type: Expr,
    },
    InvalidProj {
        lctx: LocalContext,
        proj: Expr,
    },
    ThmTypeIsNotProp {
        name: Name,
        ty: Expr,
    },
    Other(String),
    DeterministicTimeout,
    ExcessiveMemory,
    DeepRecursion,
    Interrupted,
}
impl KernelException {
    pub(crate) fn lctx_mut(&mut self) -> Option<&mut LocalContext> {
        match self {
            Self::FunExpected { lctx, .. }
            | Self::TypeExpected { lctx, .. }
            | Self::LetTypeMismatch { lctx, .. }
            | Self::ExprTypeMismatch { lctx, .. }
            | Self::AppTypeMismatch { lctx, .. }
            | Self::InvalidProj { lctx, .. } => Some(lctx),
            _ => None,
        }
    }
    fn import_exprs(self, importer: &mut Importer<'_>) -> Self {
        match self {
            Self::DeclTypeMismatch { declaration, given_type } => {
                let declaration = match declaration {
                    Declaration::Definition { mut signature, value, hints, safety } => {
                        signature.ty = importer.expr(signature.ty);
                        Declaration::Definition { signature, value: importer.expr(value), hints, safety }
                    }
                    Declaration::Theorem { mut signature, value } => {
                        signature.ty = importer.expr(signature.ty);
                        Declaration::Theorem { signature, value: importer.expr(value) }
                    }
                    Declaration::Opaque { mut signature, value, unsafe_ } => {
                        signature.ty = importer.expr(signature.ty);
                        Declaration::Opaque { signature, value: importer.expr(value), unsafe_ }
                    }
                    _ => unreachable!("type mismatch of a declaration without a value"),
                };
                Self::DeclTypeMismatch { declaration, given_type: importer.expr(given_type) }
            }
            Self::DeclHasMVars { name, expr } => Self::DeclHasMVars { name, expr: importer.expr(expr) },
            Self::DeclHasFVars { name, expr } => Self::DeclHasFVars { name, expr: importer.expr(expr) },
            Self::FunExpected { lctx, expr } => Self::FunExpected {
                lctx: lctx.import_exprs(importer), expr: importer.expr(expr),
            },
            Self::TypeExpected { lctx, expr } => Self::TypeExpected {
                lctx: lctx.import_exprs(importer), expr: importer.expr(expr),
            },
            Self::LetTypeMismatch { lctx, binder, given_type, expected_type } => Self::LetTypeMismatch {
                lctx: lctx.import_exprs(importer), binder: importer.expr(binder), given_type: importer.expr(given_type), expected_type: importer.expr(expected_type),
            },
            Self::ExprTypeMismatch { lctx, expr, expected_type } => Self::ExprTypeMismatch {
                lctx: lctx.import_exprs(importer), expr: importer.expr(expr), expected_type: importer.expr(expected_type),
            },
            Self::AppTypeMismatch { lctx, app, fn_type, arg_type } => Self::AppTypeMismatch {
                lctx: lctx.import_exprs(importer), app: importer.expr(app), fn_type: importer.expr(fn_type), arg_type: importer.expr(arg_type),
            },
            Self::InvalidProj { lctx, proj } => Self::InvalidProj {
                lctx: lctx.import_exprs(importer), proj: importer.expr(proj),
            },
            Self::ThmTypeIsNotProp { name, ty } => Self::ThmTypeIsNotProp { name, ty: importer.expr(ty) },
            other => other,
        }
    }
}

/// The legacy command-line presentation, formatted only by `Display`.
pub(crate) enum Presentation {
    Text(String),
    Application {
        app: Expr,
        arg: Expr,
        domain: Expr,
        arg_type: Expr,
        depth: u32,
    },
}
struct Storage {
    terms: Terms,
    names: FxHashMap<Name, Arc<str>>,
    exception: KernelException,
    legacy_nodes: FxHashMap<Expr, Node>,
    provisional_constants: Vec<Signature>,
}
struct Details {
    exception: KernelException,
    presentation: Presentation,
    contexts: Vec<String>,
    storage: Option<Storage>,
    provisional_constants: Vec<Signature>,
}
/// A structured exception and its deferred CLI presentation.
pub struct Diagnostic(Box<Details>);
impl fmt::Debug for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.exception.fmt(f)
    }
}
impl From<String> for Diagnostic {
    fn from(message: String) -> Self {
        Self::new(
            KernelException::Other(message.clone()),
            Presentation::Text(message),
        )
    }
}
impl From<&str> for Diagnostic {
    fn from(message: &str) -> Self {
        message.to_owned().into()
    }
}
impl Diagnostic {
    #[cold]
    fn new(exception: KernelException, presentation: Presentation) -> Self {
        Self(Box::new(Details {
            exception,
            presentation,
            contexts: Vec::new(),
            storage: None,
            provisional_constants: Vec::new(),
        }))
    }
    pub(crate) fn resource(exception: KernelException, message: &str) -> Self {
        Self::new(exception, Presentation::Text(message.to_owned()))
    }
    #[cold]
    fn attach(&mut self, terms: &Terms, env: &Environment) {
        if self.0.storage.is_some() {
            return;
        }
        // Own only reachable diagnostic syntax. Sharing a newly frozen input
        // suffix would prevent rollback while the caller still holds the error.
        let mut importer = Importer {
            source: terms,
            target: Terms::new(),
            exprs: FxHashMap::default(),
            levels: FxHashMap::default(),
        };
        let exception = self.0.exception.clone().import_exprs(&mut importer);
        let mut provisional_constants = self.0.provisional_constants.clone();
        let mut index = 0;
        while index < provisional_constants.len() {
            let ty = provisional_constants[index].ty;
            provisional_constants[index].ty = importer.expr(ty);
            index += 1;
        }
        let mut legacy_nodes = FxHashMap::default();
        let mut names = FxHashMap::default();
        if let Presentation::Application {
            app,
            arg,
            domain,
            arg_type,
            ..
        } = self.0.presentation
        {
            let mut todo = vec![app, arg, domain, arg_type];
            while let Some(e) = todo.pop() {
                if legacy_nodes.contains_key(&e) {
                    continue;
                }
                let node = terms.unpack(e);
                match node {
                    Node::Const(n, _) => {
                        // Guard bounds so `attach` never fails on an out-of-range name handle.
                        if !names.contains_key(&n) && (n as usize) < env.names().len() {
                            names.insert(n, Arc::clone(env.names().get_uncached(n as usize).as_ref()));
                        }
                    }
                    Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                        todo.push(a);
                        todo.push(b);
                    }
                    Node::Let(a, b, c) => {
                        todo.push(a);
                        todo.push(b);
                        todo.push(c);
                    }
                    Node::Proj(n, _, a) => {
                        // Guard bounds so `attach` never fails on an out-of-range name handle.
                        if !names.contains_key(&n) && (n as usize) < env.names().len() {
                            names.insert(n, Arc::clone(env.names().get_uncached(n as usize).as_ref()));
                        }
                        todo.push(a);
                    }
                    _ => {}
                }
                legacy_nodes.insert(e, node);
            }
        }
        self.0.storage = Some(Storage {
            terms: importer.target,
            names,
            exception,
            legacy_nodes,
            provisional_constants,
        });
    }
}
impl Error {
    pub fn exception(&self) -> &KernelException {
        &self.diagnostic().0.exception
    }
    /// Constants provisionally installed for the failing declaration, in kernel
    /// installation order. Their type handles belong to the returning input.
    pub fn provisional_constants(&self) -> &[Signature] {
        &self.diagnostic().0.provisional_constants
    }
    #[cold]
    pub(crate) fn with_provisional_constants(mut self, constants: Vec<Signature>, terms: &Terms, env: &Environment) -> Self {
        let details = &mut self.diagnostic_mut().0;
        details.provisional_constants = constants;
        details.storage = None;
        self.attach(terms, env);
        self
    }
    #[cold]
    pub(crate) fn refresh_storage(mut self, terms: &Terms, env: &Environment) -> Self {
        self.diagnostic_mut().0.storage = None;
        self.attach(terms, env);
        self
    }
    pub(crate) fn is_unknown_local(&self) -> bool {
        matches!(self.exception(), KernelException::Other(message) if message == "unknown free variable")
    }
    fn diagnostic(&self) -> &Diagnostic {
        match self {
            Self::Invalid(d) | Self::Unsupported(d) | Self::Internal(d) => d,
        }
    }
    pub(crate) fn diagnostic_mut(&mut self) -> &mut Diagnostic {
        match self {
            Self::Invalid(d) | Self::Unsupported(d) | Self::Internal(d) => d,
        }
    }
    #[cold]
    pub(crate) fn structured(exception: KernelException, message: impl Into<String>) -> Self {
        Self::with_presentation(exception, Presentation::Text(message.into()))
    }
    #[cold]
    pub(crate) fn with_presentation(
        exception: KernelException,
        presentation: Presentation,
    ) -> Self {
        Self::Invalid(Diagnostic::new(exception, presentation))
    }
    pub(crate) fn attach(&mut self, terms: &Terms, env: &Environment) {
        self.diagnostic_mut().attach(terms, env);
    }
    pub(crate) fn local_context_mut(&mut self) -> Option<&mut LocalContext> {
        self.diagnostic_mut().0.exception.lctx_mut()
    }
    pub(crate) fn replace_exception(mut self, exception: KernelException) -> Self {
        self.diagnostic_mut().0.exception = exception;
        self.diagnostic_mut().0.storage = None;
        self
    }
    pub(crate) fn context(mut self, prefix: &str) -> Self {
        let details = &mut self.diagnostic_mut().0;
        details.contexts.push(prefix.to_owned());
        self
    }
    /// Copy worker read-back syntax into the caller's arena. Worker suffix ids
    /// can overlap parser ids, so even equal numeric ids must be re-interned.
    #[cold]
    pub(crate) fn import(&mut self, terms: &mut Terms) {
        let details = &mut self.diagnostic_mut().0;
        if let Some(storage) = &details.storage {
            let mut importer = Importer {
                source: &storage.terms,
                target: std::mem::take(terms),
                exprs: FxHashMap::default(),
                levels: FxHashMap::default(),
            };
            details.exception = storage.exception.clone();
            details.exception = details.exception.clone().import_exprs(&mut importer);
            details.provisional_constants = storage.provisional_constants.clone();
            let mut index = 0;
            while index < details.provisional_constants.len() {
                let ty = details.provisional_constants[index].ty;
                details.provisional_constants[index].ty = importer.expr(ty);
                index += 1;
            }
            *terms = importer.target;
        }
    }
}
impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::Invalid(message.into())
    }
}
impl From<&str> for Error {
    fn from(message: &str) -> Self {
        Self::Invalid(message.into())
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let details = &self.diagnostic().0;
        for context in details.contexts.iter().rev() {
            write!(f, "{context}: ")?;
        }
        match &details.presentation {
            Presentation::Text(message) => message.fmt(f),
            Presentation::Application {
                app,
                arg,
                domain,
                arg_type,
                depth,
            } => {
                let storage = details
                    .storage
                    .as_ref()
                    .expect("application diagnostic storage");
                let dom: Result<String, String> = Ok(storage.show(*domain, 12));
                let at: Result<String, String> = Ok(storage.show(*arg_type, 12));
                write!(
                    f,
                    "application type mismatch at {}: argument {} expected {:?} got {:?} (depth {})",
                    storage.show(*app, 6),
                    storage.show(*arg, 6),
                    dom,
                    at,
                    depth
                )
            }
        }
    }
}
impl Storage {
    fn show(&self, e: Expr, depth: usize) -> String {
        if depth == 0 {
            return format!("#{e}");
        }
        let sub = |e| self.show(e, depth - 1);
        match &self.legacy_nodes[&e] {
            Node::Bound(i) => format!("b{i}"),
            Node::Free(i) => format!("x{i}"),
            Node::Sort(l) => format!("Sort({l})"),
            Node::Const(n, _) => self.names[n].to_string(),
            Node::App(a, b) => format!("({} {})", sub(*a), sub(*b)),
            Node::Lam(a, b) => format!("(fun {} {})", sub(*a), sub(*b)),
            Node::Pi(a, b) => format!("(Pi {} {})", sub(*a), sub(*b)),
            Node::Let(a, b, c) => format!("(let {} := {}; {})", sub(*a), sub(*b), sub(*c)),
            Node::Proj(n, i, a) => format!("{}.{}({})", self.names[n], i, sub(*a)),
            Node::Nat(n) => n.to_string(),
            Node::Str(s) => format!("{s:?}"),
        }
    }
}

struct Importer<'a> {
    source: &'a Terms,
    target: Terms,
    exprs: FxHashMap<Expr, Expr>,
    levels: FxHashMap<u32, u32>,
}
impl Importer<'_> {
    fn level(&mut self, root: u32) -> u32 {
        let mut todo = vec![(root, false)];
        while let Some((l, ready)) = todo.pop() {
            if self.levels.contains_key(&l) {
                continue;
            }
            let node = self.source.u.levels[l as usize];
            if !ready {
                todo.push((l, true));
                match node {
                    Univ::Succ(a) => todo.push((a, false)),
                    Univ::Max(a, b) | Univ::IMax(a, b) => {
                        todo.push((a, false));
                        todo.push((b, false));
                    }
                    _ => {}
                }
                continue;
            }
            let node = match node {
                Univ::Succ(a) => Univ::Succ(self.levels[&a]),
                Univ::Max(a, b) => Univ::Max(self.levels[&a], self.levels[&b]),
                Univ::IMax(a, b) => Univ::IMax(self.levels[&a], self.levels[&b]),
                n => n,
            };
            let out = self.target.u.level(node);
            self.levels.insert(l, out);
        }
        self.levels[&root]
    }
    fn expr(&mut self, root: Expr) -> Expr {
        let mut todo = vec![(root, false)];
        while let Some((e, ready)) = todo.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let node = self.source.unpack(e);
            if !ready {
                todo.push((e, true));
                match node {
                    Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                        todo.push((a, false));
                        todo.push((b, false));
                    }
                    Node::Let(a, b, c) => {
                        todo.push((a, false));
                        todo.push((b, false));
                        todo.push((c, false));
                    }
                    Node::Proj(_, _, a) => todo.push((a, false)),
                    _ => {}
                }
                continue;
            }
            let node = match node {
                Node::Sort(l) => Node::Sort(self.level(l)),
                Node::Const(n, us) => {
                    let mut imported = Vec::with_capacity(us.len());
                    for level in us.iter() {
                        imported.push(self.level(*level));
                    }
                    let us = imported;
                    let out = self.target.constant(n, &us);
                    self.exprs.insert(e, out);
                    continue;
                }
                Node::App(a, b) => Node::App(self.exprs[&a], self.exprs[&b]),
                Node::Lam(a, b) => Node::Lam(self.exprs[&a], self.exprs[&b]),
                Node::Pi(a, b) => Node::Pi(self.exprs[&a], self.exprs[&b]),
                Node::Let(a, b, c) => Node::Let(self.exprs[&a], self.exprs[&b], self.exprs[&c]),
                Node::Proj(n, i, a) => Node::Proj(n, i, self.exprs[&a]),
                n => n,
            };
            let out = self.target.node(node);
            self.exprs.insert(e, out);
        }
        self.exprs[&root]
    }
}

/// Lean's free-text validation errors, constructed only on failed checks.
#[cold]
pub(crate) fn universe_arity(env: &Environment, name: Name, expected: usize, actual: usize) -> Error {
    format!("incorrect number of universe levels parameters for '{}', #{} expected, #{} provided",
        env.names()[name as usize], expected, actual).into()
}
#[cold]
pub(crate) fn undefined_universe(env: &Environment, levels: &crate::arena::Arena<Univ>, level: u32, params: &[Name]) -> Error {
    let mut todo = vec![level];
    let mut seen = FxHashSet::default();
    while let Some(level) = todo.pop() {
        if !seen.insert(level) { continue; }
        match levels[level as usize] {
            Univ::Param(name) if !params.contains(&name) => return format!(
                "invalid reference to undefined universe level parameter '{}'", env.names()[name as usize]).into(),
            Univ::Succ(a) => todo.push(a),
            Univ::Max(a, b) | Univ::IMax(a, b) => { todo.push(b); todo.push(a); }
            _ => {}
        }
    }
    unreachable!("undefined_universe requires a disallowed universe")
}
#[cold]
pub(crate) fn duplicate_universe(env: &Environment, params: &[Name]) -> Error {
    for (index, name) in params.iter().enumerate() {
        if params[index + 1..].contains(name) {
            return format!("failed to add declaration to environment, duplicate universe level parameter: '{}'",
                env.names()[*name as usize]).into();
        }
    }
    unreachable!("duplicate_universe requires duplicate parameters")
}

#[cold]
pub(crate) fn duplicate_mutual(env: &Environment, names: &[Name]) -> Error {
    for (index, name) in names.iter().enumerate() {
        if names[index + 1..].contains(name) {
            return format!("invalid mutual definition, duplicate declaration name '{}'", env.names()[*name as usize]).into();
        }
    }
    unreachable!("duplicate_mutual requires duplicate declaration names")
}

#[cfg(test)]
include!("../tests/unit/error.rs");
