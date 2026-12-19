//! The term-level interface to the checking engine, and declaration checking.
use crate::{
    declaration::{Declaration, Safety, Signature},
    env::*,
    error::{Error, KernelException, LocalContext},
    nbe::{Engine, Store},
    term::*,
};
pub(crate) type Result<T> = std::result::Result<T, crate::error::Error>;

/// Check a definition, theorem, opaque constant or axiom: its type is a type
/// (a proposition for a theorem) and its value, if any, has that type. The
/// term storage and the store are handed back with the verdict. Its spellings
/// resolve in `context`, the one captured when it was declared: a panic for
/// [`crate::synthetic::Context::LIVE`], which a check of a job never uses. A check that reaches a binary Nat
/// operation without a native verdict in `store` stops; the operation's verdict is recorded and the declaration
/// checked again from the start.
pub(crate) fn check_declaration(
    mut t: Terms,
    env: &Environment,
    context: &crate::synthetic::Context,
    mut store: Store,
    d: &Decl,
    value: Option<Expr>,
    theorem: bool,
    limits: crate::limits::Limits,
) -> (Terms, Store, Result<()>) {
    assert!(!context.live(), "a declaration checks in the context captured when it was declared");
    let r = loop {
        let frozen = t.frozen();
        let mut en = Engine::new(
            limits.config,
            t,
            Some(&frozen),
            env,
            context,
            store,
            d.params.clone(),
            d.unsafe_,
            d.partial,
        );
        en.native_on_demand();
        en.limit_recursion(limits.max_rec_depth());
        en.start_attempt(crate::limits::Budget::from(limits));
        let r = check_typed(&mut en, d, value, theorem);
        let r = en.budget.finish(r);
        let wanted = en.wanted();
        (t, store) = en.into_parts();
        match wanted {
            Some(op) => {
                crate::native::authorized(&mut t, env, context, store.verdicts(), op);
            }
            None => break r,
        }
    };
    let r = match r {
        Ok(()) => Ok(()),
        Err(error) => {
            let mut error = declaration_error(error, &t, d, value);
            error.attach(&mut t, env);
            Err(error)
        }
    };
    (t, store, r)
}

#[cold]
fn declaration_error(error: Error, terms: &Terms, d: &Decl, value: Option<Expr>) -> Error {
    if !error.is_unknown_local() {
        return error;
    }
    let expr = if terms.has_free_at(d.ty) {
        d.ty
    } else {
        value.unwrap_or(d.ty)
    };
    Error::structured(
        KernelException::DeclHasFVars { name: d.name, expr },
        "unknown local",
    )
}

/// `check_declaration` on an engine under the declaration's parameters.
fn check_typed(en: &mut Engine<'_>, d: &Decl, value: Option<Expr>, theorem: bool) -> Result<()> {
    let level = en
        .check_decl_type(d.ty)
        .map_err(|error| en.type_expected(error, d.ty, "type expected"))?;
    if theorem && !en.is_level_zero(level) {
        return Err(Error::structured(
            KernelException::ThmTypeIsNotProp {
                name: d.name,
                ty: d.ty,
            },
            "theorem type is not a proposition",
        ));
    }
    if let Some(value) = value {
        let ok = match en.check_decl_value(value, d.ty) {
            Ok(true) => return Ok(()),
            Ok(false) => false,
            Err(error @ Error::Unsupported(_)) => return Err(error),
            Err(error) => {
                // Re-run via standard path for exact structured diagnostic with source binders.
                let vt = en.infer_term(true, value)?;
                let ty = en.eval_term(d.ty)?;
                if !en.types_agree(vt, ty)? {
                    false
                } else {
                    return Err(error);
                }
            }
        };
        if !ok {
            let vt = en.infer_term(true, value)?;
            let given_type = en.read_back(vt)?;
            let signature = Signature {
                name: d.name,
                params: d.params.clone(),
                ty: d.ty,
            };
            let declaration = if theorem {
                Declaration::Theorem { signature, value }
            } else if let Kind::Definition { hints, .. } = d.kind {
                Declaration::Definition {
                    signature,
                    value,
                    hints,
                    safety: if d.partial {
                        Safety::Partial
                    } else if d.unsafe_ {
                        Safety::Unsafe
                    } else {
                        Safety::Safe
                    },
                }
            } else {
                Declaration::Opaque {
                    signature,
                    value,
                    unsafe_: d.unsafe_,
                }
            };
            return Err(Error::structured(
                KernelException::DeclTypeMismatch {
                    declaration,
                    given_type,
                },
                "value does not have the declared type",
            ));
        }
    }
    Ok(())
}

/// Type checking on terms, for checking inductive types, quotients and
/// reserved declarations. Locals are `Node::Free` indices into the engine's
/// locals.
pub(crate) struct Checker<'a> {
    pub en: Engine<'a>,
    /// The environment's canonical type annotation gadgets, found on first use.
    pub(crate) gadgets: Option<crate::inductive::Gadgets>,
    #[cfg(test)]
    pub(crate) probes: Probes,
}
impl<'a> Checker<'a> {
    /// A checker with no locals, owning the term storage `t` and keeping its
    /// values in `store`, which may hold values of earlier checkers over the
    /// same terms.
    /// A checker resolving spellings in `context` (in `env` without one).
    pub(crate) fn new(config: crate::limits::Config, t: Terms, env: &'a Environment, context: &'a crate::synthetic::Context, store: Store, params: Vec<Name>) -> Self {
        Self::with_safety(config, t, env, context, store, params, false)
    }

    pub(crate) fn with_safety(
        config: crate::limits::Config,
        t: Terms,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        mut store: Store,
        params: Vec<Name>,
        unsafe_: bool,
    ) -> Self {
        store.new_local_context();
        Self {
            en: Engine::new(config, t, None, env, context, store, params, unsafe_, false),
            gadgets: None,
            #[cfg(test)]
            probes: Probes::default(),
        }
    }
    /// A checker that continues the local context of an earlier checker over
    /// the same store, with that checker's locals and binders: as one checker
    /// spanning both would, it gives each local the value it had there. No
    /// checker may have been made over the store in between.
    pub(crate) fn continuing(
        config: crate::limits::Config,
        t: Terms,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        store: Store,
        params: Vec<Name>,
        unsafe_: bool,
        locals: Vec<(Expr, Option<Expr>)>,
        local_binders: Vec<(u32, Expr)>,
    ) -> Self {
        let mut ck = Self {
            en: Engine::new(config, t, None, env, context, store, params, unsafe_, false),
            gadgets: None,
            #[cfg(test)]
            probes: Probes::default(),
        };
        ck.en.initialize_locals(locals);
        ck.en.local_binders = local_binders;
        ck
    }
    /// The term storage and the store, handed back to their owner.
    pub(crate) fn into_parts(self) -> (Terms, Store) {
        self.en.into_parts()
    }
    fn local_context(&self) -> LocalContext {
        self.en.diagnostic_context()
    }
    /// Register an internal local, or a local opened from the given source binder.
    pub(crate) fn local(&mut self, ty: Expr, val: Option<Expr>, binder: Option<Expr>) -> Expr {
        let i = self.en.push_local(ty, val);
        if let Some(binder) = binder {
            self.en.local_binders.push((i, binder));
        }
        self.en.t.node(Node::Free(i))
    }
    /// Fully infer the annotation in the current context before adding the local.
    pub(crate) fn checked_local(&mut self, ty: Expr, binder: Option<Expr>) -> Result<Expr> {
        self.en.infer_term(true, ty)?;
        Ok(self.local(ty, None, binder))
    }
    /// The annotation of local `v`.
    pub(crate) fn annotation(&self, v: Expr) -> Expr {
        self.en.locals()[self.free(v) as usize].0
    }
    /// The index of local `v`.
    fn free(&self, v: Expr) -> u32 {
        match self.en.t.view_node(v) {
            NodeView::Free(i) => i,
            _ => unreachable!(),
        }
    }
    /// Whether the locals `vars` have consecutive indices.
    fn consecutive(&self, vars: &[Expr]) -> bool {
        let mut i = 1;
        while i < vars.len() {
            if self.free(vars[i]) != self.free(vars[i - 1]) + 1 {
                return false;
            }
            i += 1;
        }
        true
    }
    pub(crate) fn bind(&mut self, vars: &[Expr], mut body: Expr, lambda: bool) -> Expr {
        // Consecutive locals are abstracted in one pass over the body, and
        // each binder type over the locals before it.
        if let (Some(&first), Some(&last)) = (vars.first(), vars.last())
            && self.consecutive(vars)
        {
            let lo = self.free(first);
            body = self.en.t.abstract_range(body, lo, self.free(last));
            for i in (lo..lo + vars.len() as u32).rev() {
                let ty = self.en.locals()[i as usize].0;
                let ty = if i > lo {
                    self.en.t.abstract_range(ty, lo, i - 1)
                } else {
                    ty
                };
                body = self.en.t.node(if lambda {
                    Node::Lam(ty, body)
                } else {
                    Node::Pi(ty, body)
                });
            }
            return body;
        }
        for &v in vars.iter().rev() {
            let NodeView::Free(i) = self.en.t.view_node(v) else {
                unreachable!()
            };
            body = self.en.t.abstract_free(body, i, 0);
            let ty = self.en.locals()[i as usize].0;
            body = self.en.t.node(if lambda {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            });
        }
        body
    }
    /// Walk the Π binders of `e` while `next` gives a value for each: it
    /// gets the binder's position, its domain with the earlier binders
    /// replaced by their values, and its source node. The values, and the rest of `e` with them
    /// replaced. Each part of `e` is instantiated once.
    pub(crate) fn telescope(
        &mut self,
        e: Expr,
        mut next: impl FnMut(&mut Self, usize, Expr, Expr) -> Result<Option<Expr>>,
    ) -> Result<(Vec<Expr>, Expr)> {
        let mut values = Vec::new();
        let mut body = e;
        while let NodeView::Pi(a, b) = self.en.t.view_node(body) {
            let domain = self.en.t.subst_many(a, &values);
            let Some(v) = next(self, values.len(), domain, body)? else {
                break;
            };
            values.push(v);
            body = b;
        }
        let rest = self.en.t.subst_many(body, &values);
        Ok((values, rest))
    }
    /// The universe level of `e`'s type, which must be a sort.
    pub(crate) fn infer_sort(&mut self, e: Expr, check: bool) -> Result<Level> {
        let en = &mut self.en;
        let ty = en.infer_term(check, e)?;
        let l = en.level_of_sort(ty).map_err(|error| {
            en.type_expected(
                error,
                e,
                format!("sort expected as the type of expression {e}"),
            )
        })?;
        Ok(en.export_level(l))
    }
    /// The level of the sort that the type `e` reduces to: its certified weak
    /// head normal form must be a literal `Sort`, as in Lean's `ensure_sort`.
    pub(crate) fn ensure_sort(&mut self, e: Expr) -> Result<Level> {
        let w = self.whnf(e)?;
        if let NodeView::Sort(l) = self.en.t.view_node(w) {
            Ok(l)
        } else {
            let lctx = self.local_context();
            Err(Error::structured(
                KernelException::TypeExpected { lctx, expr: e },
                format!("type expected at expression {e}"),
            ))
        }
    }
    /// The source node, domain and body (with loose bound variable 0) of a function type.
    pub(crate) fn pi(&mut self, e: Expr) -> Result<(Expr, Expr, Expr)> {
        let w = self.whnf(e)?;
        if let NodeView::Pi(a, b) = self.en.t.view_node(w) {
            Ok((w, a, b))
        } else {
            let lctx = self.local_context();
            Err(Error::structured(
                KernelException::FunExpected { lctx, expr: e },
                format!("function type expected at expression {e}"),
            ))
        }
    }
    /// Whether `e`'s type is `Prop`.
    pub(crate) fn is_prop(&mut self, e: Expr) -> Result<bool> {
        let en = &mut self.en;
        let ty = en.infer_term(false, e)?;
        en.is_sort_zero(ty)
    }
    pub(crate) fn infer(&mut self, e: Expr, check: bool) -> Result<Expr> {
        let en = &mut self.en;
        let ty = en.infer_term(check, e)?;
        en.read_back(ty)
    }
    /// The weak head normal form of the type `e`, certified by `certify`.
    pub(crate) fn whnf(&mut self, e: Expr) -> Result<Expr> {
        let w = self.reduce(e)?;
        self.certify(e, w)?;
        Ok(w)
    }
    /// The weak head normal form of `e`, read back without a certificate.
    pub(crate) fn reduce(&mut self, e: Expr) -> Result<Expr> {
        #[cfg(test)]
        self.probes.reduce();
        if self.is_whnf(e) {
            return Ok(e);
        }
        let en = &mut self.en;
        let v = en.eval_term(e)?;
        let w = en.weak_head(v)?;
        en.read_back(w)
    }
    /// Check that a weak head reduct `w` of the type `e` is a type that
    /// converts with it.
    pub(crate) fn certify(&mut self, e: Expr, w: Expr) -> Result<()> {
        if w == e {
            return Ok(());
        }
        #[cfg(test)]
        self.probes.certify();
        self.infer_sort(e, true)?;
        self.infer_sort(w, true)?;
        if !self.defeq(e, w)? {
            return Err("weak head reduct does not convert with the type it was reduced from".into());
        }
        Ok(())
    }
    /// Whether `e` is syntactically in weak head normal form: a binder, sort
    /// or literal, or an application of a constant that neither unfolds nor
    /// eliminates, or of a local without a value.
    fn is_whnf(&self, e: Expr) -> bool {
        match self.en.t.view_node(e) {
            NodeView::Pi(..) | NodeView::Lam(..) | NodeView::Sort(_) | NodeView::Nat | NodeView::Str => true,
            NodeView::App(..) | NodeView::Const(..) | NodeView::Free(_) => {
                let (head, arity) = self.en.t.head_arity(e);
                match self.en.t.view_node(head) {
                    NodeView::Const(n, _) if arity == 1 && self.en.is_nat_succ(n) => false,
                    NodeView::Const(n, _) => {
                        if self.en.context.has_opaque() && self.is_opaque_non_native_const(n, arity) {
                            return true;
                        }
                        matches!(
                            self.en.env.decls().get(&n).map(|d| &d.kind),
                            Some(
                                Kind::Inductive { .. }
                                    | Kind::Constructor { .. }
                                    | Kind::Axiom
                                    | Kind::Opaque
                            )
                        )
                    }
                    NodeView::Free(i) => self
                        .en
                        .locals()
                        .get(i as usize)
                        .is_some_and(|(_, v)| v.is_none()),
                    _ => false,
                }
            }
            _ => false,
        }
    }
    #[cold]
    #[inline(never)]
    fn is_opaque_non_native_const(&self, n: Name, arity: usize) -> bool {
        self.en.context.is_opaque_def(n)
            && !(arity == 2 && crate::native::Op::of(&self.en.env.names()[n as usize]).is_some())
    }
    pub(crate) fn defeq(&mut self, a: Expr, b: Expr) -> Result<bool> {
        let en = &mut self.en;
        let a = en.eval_term(a)?;
        let b = en.eval_term(b)?;
        en.types_agree(a, b)
    }
    pub(crate) fn named_const(&mut self, n: &str, us: &[Level]) -> Result<Expr> {
        let n = crate::synthetic::require(self.en.env, self.en.context, n)?;
        self.en.env.get(n)?;
        Ok(self.en.t.constant(n, us))
    }
}

#[cfg(test)]
include!("../tests/unit/check.rs");
