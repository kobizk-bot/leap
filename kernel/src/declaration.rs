//! Declarations over handles interned in one [`Input`].
//!
//! Construct names through `input.env` and expressions and universes through
//! `input.t`. Handles and every handle embedded in a node belong to that input;
//! they must remain stored while declarations refer to them. `declare` queues
//! safe ordinary declarations; unsafe and partial declarations are installed
//! as uninterpreted entries after structural validation, without typing.
//! Safe declarations cannot use either kind. A sequence is accepted only after `flush` succeeds;
//! roll back an active [`crate::parse::Checkpoint`] if declaring or flushing
//! fails, or discard the input. Declaration candidates are installed before
//! their checks finish; failure does not remove them automatically.
//!
//! Names, universes and expressions created before a checkpoint survive its
//! rollback with the same meaning. `declare`, `flush`, freezing and cache
//! resets do not invalidate input handles. Rewinding term storage invalidates
//! its removed expression/universe suffix; rollback also invalidates its
//! removed names. Removed numeric IDs can be reused, so caller memos must
//! discard entries created after the rollback checkpoint. Typed declarations
//! retain generated terms; the NDJSON reader reclaims only its record-local
//! scratch, and checking workers reclaim only their private scratch.
use crate::{
    check::Result,
    env::{Decl, Hints, Kind},
    parse::Input,
    term::{Expr, Name},
};

#[derive(Clone, Debug)]
pub struct Signature {
    pub name: Name,
    /// Universe-parameter names, in instantiation order.
    pub params: Vec<Name>,
    pub ty: Expr,
}

#[derive(Clone, Copy, Debug)]
pub enum Safety {
    Safe,
    Unsafe,
    Partial,
}

#[derive(Clone, Copy, Debug)]
pub enum QuotientKind {
    Type,
    Constructor,
    Lift,
    Induction,
}
impl QuotientKind {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Constructor => "ctor",
            Self::Lift => "lift",
            Self::Induction => "ind",
        }
    }
}

/// One mutual block. Constructor indices and the block's mutual-name lists
/// are derived from the order of `types` and their `constructors`.
#[derive(Clone, Debug)]
pub struct InductiveBlock {
    /// Initial term binders shared by every type and constructor in the block.
    pub params: u32,
    pub types: Vec<Inductive>,
}

/// An inductive signature and its constructors. The kernel computes nested,
/// recursive and reflexive metadata while validating the mutual block.
#[derive(Clone, Debug)]
pub struct Inductive {
    pub signature: Signature,
    pub indices: u32,
    pub constructors: Vec<Constructor>,
    pub unsafe_: bool,
}

#[derive(Clone, Debug)]
pub struct Constructor {
    pub signature: Signature,
    /// Constructor binders after the block's shared parameters.
    pub fields: u32,
    pub unsafe_: bool,
}

/// One member of a [`Declaration::MutualDefinitions`] block.
#[derive(Clone, Debug)]
pub struct MutualDefinition {
    pub signature: Signature,
    pub value: Expr,
    pub hints: Hints,
}

/// Input declarations. Constructor and recursor declarations can only be
/// installed by the inductive validator; recursors are generated internally.
#[derive(Clone, Debug)]
pub enum Declaration {
    Axiom {
        signature: Signature,
        unsafe_: bool,
    },
    Definition {
        signature: Signature,
        value: Expr,
        hints: Hints,
        safety: Safety,
    },
    Theorem {
        signature: Signature,
        value: Expr,
    },
    Opaque {
        signature: Signature,
        value: Expr,
        unsafe_: bool,
    },
    Inductive(InductiveBlock),
    Quotient {
        signature: Signature,
        kind: QuotientKind,
    },
    /// Unsafe or partial definitions whose bodies may refer to each other, as
    /// Lean adds the `_unsafe_rec` clique of a `partial def` with `let rec`s.
    /// Every member's value has the whole block in scope; types do not. The
    /// block is installed as uninterpreted entries, all or none. `Safe` is
    /// rejected: safe mutual recursion reaches the kernel compiled to
    /// recursors or well-founded recursion.
    MutualDefinitions {
        defs: Vec<MutualDefinition>,
        safety: Safety,
    },
}

impl Declaration {
    /// The names the declaration installs besides generated recursors, and its inductive types.
    fn names(&self) -> (Vec<Name>, Vec<Name>) {
        let mut names = Vec::new();
        let mut types = Vec::new();
        match self {
            Declaration::Axiom { signature, .. }
            | Declaration::Definition { signature, .. }
            | Declaration::Theorem { signature, .. }
            | Declaration::Opaque { signature, .. }
            | Declaration::Quotient { signature, .. } => names.push(signature.name),
            Declaration::Inductive(block) => {
                for t in &block.types {
                    names.push(t.signature.name);
                    types.push(t.signature.name);
                    for c in &t.constructors {
                        names.push(c.signature.name);
                    }
                }
            }
            Declaration::MutualDefinitions { defs, .. } => {
                for d in defs {
                    names.push(d.signature.name);
                }
            }
        }
        (names, types)
    }
}

impl Signature {
    pub(crate) fn into_decl(
        self,
        input: &Input,
        kind: Kind,
        unsafe_: bool,
        partial: bool,
    ) -> Result<Decl> {
        input.valid_name(self.name)?;
        for &param in &self.params {
            input.valid_name(param)?;
        }
        if crate::parse::has_duplicates(&self.params) {
            return Err(crate::error::duplicate_universe(&input.env, &self.params));
        }
        input.valid_expr(self.ty)?;
        Ok(Decl {
            name: self.name,
            params: self.params,
            ty: self.ty,
            kind,
            unsafe_,
            partial,
            identity: None,
        })
    }
}

impl Input {
    pub(crate) fn valid_name(&self, name: Name) -> Result<()> {
        if self.env.names().try_get(name as usize).is_none() {
            return Err("unknown name handle".into());
        }
        Ok(())
    }
    pub(crate) fn valid_expr(&self, expr: Expr) -> Result<()> {
        if self.t.try_view_node(expr).is_none()
            || self.t.try_meta_at(expr).is_none()
        {
            return Err("unknown expression handle".into());
        }
        Ok(())
    }

    /// Declare using this input's interned handles. This has the same safety,
    /// scope, dependency and typing checks as the NDJSON reader. Safe ordinary
    /// declarations are queued: call [`Input::flush`] to obtain their verdict.
    /// Unsafe and partial plain declarations are installed after validating
    /// closed syntax, universe parameters and dependency scope, without a
    /// typing job. Their bodies never unfold and safe declarations cannot use them.
    /// Unsafe and partial mutual definition blocks are installed the same way,
    /// with every member's name in scope in every member's value.
    /// Identical existing declarations are no-ops, including their count and
    /// queue; differing content or partially present mutual blocks is an error.
    /// Inductive blocks retain all generated recursors and their terms.
    /// Only [`Input::declaration_name`] makes the names with the reserved
    /// component `_leap_copy`; any other such name is rejected.
    pub fn declare(&mut self, declaration: Declaration) -> Result<()> {
        self.transaction_ready()?;
        let (names, types) = declaration.names();
        // An identical redeclaration installs nothing, so its declarations keep their modules.
        let fresh = !names.iter().any(|n| self.env.decls().contains_key(n));
        if self.is_root() {
            self.root_declaration(&names, fresh)?;
        }
        let result = self.screen_copy_names(&names).and_then(|()| {
            if !fresh {
                let mut i = 0;
                while i < names.len() {
                    self.check_dependency_visibility(names[i])?;
                    i += 1;
                }
            }
            self.declare_inner(declaration)
        });
        if result.is_ok() && fresh && self.in_module() {
            self.register_installed(&names, &types);
        }
        self.transaction_result(result)
    }
    /// An import root's input declares only in its view, and a fresh declaration never takes a protected spelling's
    /// exact key ([`Input::declaration_name`] gives it a copy).
    fn root_declaration(&self, names: &[Name], fresh: bool) -> Result<()> {
        if !self.in_module() {
            return Err("an import root's input declares only in its root's view".into());
        }
        if fresh && let Some(&n) = names.iter().find(|&&n| crate::synthetic::is_protected(&self.env, n)) {
            return Err(format!("an import root does not declare '{}' at its exact name", self.env.names()[n as usize]).into());
        }
        Ok(())
    }
    fn declare_inner(&mut self, declaration: Declaration) -> Result<()> {
        if self.identical_redeclaration(&declaration)? { return Ok(()); }
        match declaration {
            Declaration::Axiom { signature, unsafe_ } => {
                let d = signature.into_decl(self, Kind::Axiom, unsafe_, false)?;
                self.declaration(d, None, false)
            }
            Declaration::Definition {
                signature,
                value,
                hints,
                safety,
            } => {
                self.valid_expr(value)?;
                let d = signature.into_decl(
                    self,
                    Kind::Definition { value, hints },
                    matches!(safety, Safety::Unsafe),
                    matches!(safety, Safety::Partial),
                )?;
                self.declaration(d, Some(value), false)
            }
            Declaration::Theorem { signature, value } => {
                self.valid_expr(value)?;
                let d = signature.into_decl(self, Kind::Opaque, false, false)?;
                self.typed_theorem(d, value)
            }
            Declaration::Opaque {
                signature,
                value,
                unsafe_,
            } => {
                self.valid_expr(value)?;
                let d = signature.into_decl(self, Kind::Opaque, unsafe_, false)?;
                self.declaration(d, Some(value), false)
            }
            Declaration::Inductive(block) => {
                let result = crate::inductive::add_typed(self, block);
                self.finish_package(result)
            }
            Declaration::Quotient { signature, kind } => {
                let kind = kind.as_str();
                let d = signature.into_decl(self, Kind::Quot(kind.into()), false, false)?;
                let result = crate::quotient::declare(self, d, kind);
                self.finish_package(result)
            }
            Declaration::MutualDefinitions { defs, safety } => {
                self.mutual_definition_block(defs, safety)
            }
        }
    }
    /// Install a new mutual definition block. The NDJSON reader declares
    /// the cliques it reads through this entry point too.
    pub(crate) fn mutual_definition_block(
        &mut self,
        defs: Vec<MutualDefinition>,
        safety: Safety,
    ) -> Result<()> {
        if defs.is_empty() {
            return Err("invalid empty mutual definition".into());
        }
        let (unsafe_, partial) = match safety {
            Safety::Safe => {
                return Err("invalid mutual definition, declaration is not tagged as unsafe/partial".into());
            }
            Safety::Unsafe => (true, false),
            Safety::Partial => (false, true),
        };
        let mut decls = Vec::with_capacity(defs.len());
        for def in defs {
            self.valid_expr(def.value)?;
            let value = def.value;
            let d = def.signature.into_decl(
                self,
                Kind::Definition { value, hints: def.hints },
                unsafe_,
                partial,
            )?;
            decls.push((d, value));
        }
        self.mutual_definitions(decls)
    }
}

#[path = "declaration/identical.rs"]
mod identical;
pub(crate) use identical::fingerprint_of;
pub(crate) use identical::Fingerprints;

#[cfg(test)]
include!("../tests/unit/declaration.rs");
