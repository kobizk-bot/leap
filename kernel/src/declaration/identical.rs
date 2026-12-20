//! Exact source identity, without reduction or changes to checking state.
use super::*;
use crate::{
    env::{Environment, Identity, NameKey},
    parse::ModuleIdentity,
    term::{Level, Terms, Univ},
};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};

/// Imported compound nodes need not be hash-consed. Memoizing pairs bounds
/// comparison by the visited DAG, including when a new term uses base children.
#[derive(Default)]
struct Equal {
    exprs: FxHashSet<(Expr, Expr)>,
    levels: FxHashSet<(u32, u32)>,
}
impl Equal {
    fn level(&mut self, t: &Terms, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            if a == b || !self.levels.insert((a, b)) {
                continue;
            }
            let (Some(a), Some(b)) = (
                t.u.levels.try_get(a as usize),
                t.u.levels.try_get(b as usize),
            ) else {
                return false;
            };
            match (*a, *b) {
                (Univ::Zero, Univ::Zero) => {}
                (Univ::Param(a), Univ::Param(b)) if a == b => {}
                (Univ::Succ(a), Univ::Succ(b)) => todo.push((a, b)),
                (Univ::Max(a, b), Univ::Max(c, d)) | (Univ::IMax(a, b), Univ::IMax(c, d)) => {
                    todo.push((a, c));
                    todo.push((b, d));
                }
                _ => return false,
            }
        }
        true
    }
    fn expr(&mut self, t: &Terms, a: Expr, b: Expr) -> bool {
        if a == b {
            return true;
        }
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            if a == b || !self.exprs.insert((a, b)) {
                continue;
            }
            let (Some(va), Some(vb)) = (t.try_view_node(a), t.try_view_node(b)) else {
                return false;
            };
            match (va, vb) {
                (crate::term::NodeView::Bound(x), crate::term::NodeView::Bound(y))
                | (crate::term::NodeView::Free(x), crate::term::NodeView::Free(y))
                    if x == y => {}
                (crate::term::NodeView::Sort(x), crate::term::NodeView::Sort(y)) => {
                    if !self.level(t, x, y) {
                        return false;
                    }
                }
                (
                    crate::term::NodeView::Const(na, empty_a),
                    crate::term::NodeView::Const(nb, empty_b),
                ) => {
                    if na != nb || empty_a != empty_b {
                        return false;
                    }
                    if !empty_a {
                        let us = t.const_universe_args(a);
                        let vs = t.const_universe_args(b);
                        if us.len() != vs.len() {
                            return false;
                        }
                        let mut i = 0;
                        while i < us.len() {
                            if !self.level(t, us[i], vs[i]) {
                                return false;
                            }
                            i += 1;
                        }
                    }
                }
                (crate::term::NodeView::App(a, b), crate::term::NodeView::App(c, d))
                | (crate::term::NodeView::Lam(a, b), crate::term::NodeView::Lam(c, d))
                | (crate::term::NodeView::Pi(a, b), crate::term::NodeView::Pi(c, d)) => {
                    todo.push((a, c));
                    todo.push((b, d));
                }
                (crate::term::NodeView::Let(a, b, c), crate::term::NodeView::Let(d, e, f)) => {
                    todo.push((a, d));
                    todo.push((b, e));
                    todo.push((c, f));
                }
                (crate::term::NodeView::Proj(n, i, a), crate::term::NodeView::Proj(m, j, b))
                    if n == m && i == j =>
                {
                    todo.push((a, b))
                }
                (crate::term::NodeView::Nat, crate::term::NodeView::Nat)
                    if t.nat_literal(a) == t.nat_literal(b) => {}
                (crate::term::NodeView::Str, crate::term::NodeView::Str)
                    if t.str_literal(a) == t.str_literal(b) => {}
                _ => return false,
            }
        }
        true
    }
    fn signature(&mut self, input: &Input, new: &Signature, old: &Decl) -> bool {
        new.name == old.name && new.params == old.params && self.expr(&input.t, new.ty, old.ty)
    }
}

/// The structural fingerprint of the closed expression `e`: 128 bits folded
/// over its nodes, with constants and projected structures by their
/// declaration identity ([`Input::declaration_identity`]), universe parameters
/// by their name components and everything else by structure, so that it does
/// not depend on the handles a run interned. Expressions `Equal::expr` finds
/// equal have equal fingerprints. A name without an identity is an error. Two
/// different values with equal fingerprints are a 128-bit collision; then a
/// theorem redeclared with an identical statement and a different proof is a
/// no-op rather than a conflicting duplicate, which installs nothing.
pub(crate) fn fingerprint_of(input: &mut Input, e: Expr) -> Result<u128> {
    let mut f = std::mem::take(&mut input.fingerprints);
    let r = f.expr(input, e);
    input.fingerprints = f;
    r
}

/// Fingerprints by handle, each computed once per value: compound nodes need
/// not be hash-consed, and a value's DAG can be exponentially smaller than its tree.
/// The input keeps them from value to value while the handles and declaration
/// identities they read stay as they are (`Input::forget_fingerprints`).
#[derive(Default)]
pub(crate) struct Fingerprints {
    exprs: FxHashMap<Expr, u128>,
    levels: FxHashMap<u32, u128>,
    names: FxHashMap<Name, u128>,
    constants: FxHashMap<Name, u128>,
}

const SEED: u128 = 0x243f_6a88_85a3_08d3_1319_8a2e_0370_7344;

/// Fold `word` into both 64-bit lanes of `h`, each a SplitMix64 finalizer
/// round over its own transformation of the word.
fn absorb(h: u128, word: u64) -> u128 {
    let high = crate::storage::mix((h >> 64) as u64, word);
    let low = crate::storage::mix(h as u64, word.rotate_left(29) ^ 0xa409_3822_299f_31d0);
    (high as u128) << 64 | low as u128
}

fn absorb_wide(h: u128, word: u128) -> u128 {
    absorb(absorb(h, (word >> 64) as u64), word as u64)
}

/// Fold the bytes of `bytes`, after their length, eight at a time.
fn absorb_bytes(mut h: u128, bytes: &[u8]) -> u128 {
    h = absorb(h, bytes.len() as u64);
    let mut start = 0;
    while start < bytes.len() {
        let width = (bytes.len() - start).min(8);
        let end = start + width;
        let mut word = [0u8; 8];
        word[..width].copy_from_slice(&bytes[start..end]);
        h = absorb(h, u64::from_le_bytes(word));
        start = end;
    }
    h
}

fn absorb_nat(h: u128, value: &BigUint) -> u128 {
    let digits = value.to_u32_digits();
    let len = digits.len();
    let mut h = absorb(h, (len / 2 + len % 2) as u64);
    let mut i = 0;
    while i < len {
        let mut word = digits[i] as u64;
        i += 1;
        if i < len {
            word |= (digits[i] as u64) << 32;
            i += 1;
        }
        h = absorb(h, word);
    }
    h
}

impl Fingerprints {
    /// A declaration's identity: its module, then its row there.
    fn constant(&mut self, input: &Input, n: Name) -> Result<u128> {
        if let Some(&h) = self.constants.get(&n) {
            return Ok(h);
        }
        let Some(identity) = input.declaration_identity(n) else {
            return Err(format!("'{}' has no declaration identity", input.env.names()[n as usize]).into());
        };
        let h = match identity.module {
            ModuleIdentity::Native(module) => absorb_bytes(absorb(SEED, 40), module.as_bytes()),
            ModuleIdentity::Local(slot) => absorb(absorb(SEED, 41), slot as u64),
        };
        let h = absorb(h, identity.row as u64);
        self.constants.insert(n, h);
        Ok(h)
    }
    /// A universe parameter's name by its components.
    fn name(&mut self, env: &Environment, root: Name) -> u128 {
        let mut todo = vec![(root, false)];
        while let Some((n, ready)) = todo.pop() {
            if self.names.contains_key(&n) {
                continue;
            }
            let key = env.name_key(n);
            let prefix = match key {
                NameKey::Root => None,
                NameKey::Str(p, _) | NameKey::Num(p, _) => Some(*p),
            };
            if !ready {
                if let Some(p) = prefix {
                    todo.push((n, true));
                    todo.push((p, false));
                    continue;
                }
            }
            let h = match key {
                NameKey::Root => absorb(SEED, 30),
                NameKey::Str(p, s) => absorb_bytes(absorb_wide(absorb(SEED, 31), self.names[p]), s.as_bytes()),
                NameKey::Num(p, i) => absorb_nat(absorb_wide(absorb(SEED, 32), self.names[p]), i),
            };
            self.names.insert(n, h);
        }
        self.names[&root]
    }
    fn level(&mut self, t: &Terms, env: &Environment, root: u32) -> u128 {
        let mut todo = vec![(root, false)];
        while let Some((l, ready)) = todo.pop() {
            if self.levels.contains_key(&l) {
                continue;
            }
            let node = t.u.levels[l as usize];
            let (a, b) = match node {
                Univ::Zero | Univ::Param(_) => (None, None),
                Univ::Succ(a) => (Some(a), None),
                Univ::Max(a, b) | Univ::IMax(a, b) => (Some(a), Some(b)),
            };
            if !ready {
                todo.push((l, true));
                if let Some(a) = a { todo.push((a, false)); }
                if let Some(b) = b { todo.push((b, false)); }
                continue;
            }
            let h = match node {
                Univ::Zero => absorb(SEED, 0),
                Univ::Param(p) => absorb_wide(absorb(SEED, 1), self.name(env, p)),
                Univ::Succ(a) => absorb_wide(absorb(SEED, 2), self.levels[&a]),
                Univ::Max(a, b) => absorb_wide(absorb_wide(absorb(SEED, 3), self.levels[&a]), self.levels[&b]),
                Univ::IMax(a, b) => absorb_wide(absorb_wide(absorb(SEED, 4), self.levels[&a]), self.levels[&b]),
            };
            self.levels.insert(l, h);
        }
        self.levels[&root]
    }
    fn constant_expr(&mut self, input: &Input, name: Name, args: &[Level]) -> Result<u128> {
        let identity = self.constant(input, name)?;
        let mut h = absorb(absorb_wide(absorb(SEED, 13), identity), args.len() as u64);
        let mut i = 0;
        while i < args.len() {
            h = absorb_wide(h, self.level(&input.t, &input.env, args[i]));
            i += 1;
        }
        Ok(h)
    }
    fn expr(&mut self, input: &Input, root: Expr) -> Result<u128> {
        let (t, env) = (&input.t, &input.env);
        let mut todo = vec![(root, false)];
        while let Some((e, ready)) = todo.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let Some(view) = t.try_view_node(e) else {
                return Err("unknown expression handle".into());
            };
            if !ready {
                todo.push((e, true));
                match view {
                    crate::term::NodeView::App(a, b)
                    | crate::term::NodeView::Lam(a, b)
                    | crate::term::NodeView::Pi(a, b) => {
                        todo.push((a, false));
                        todo.push((b, false));
                    }
                    crate::term::NodeView::Let(a, b, c) => {
                        todo.push((a, false));
                        todo.push((b, false));
                        todo.push((c, false));
                    }
                    crate::term::NodeView::Proj(_, _, a) => todo.push((a, false)),
                    _ => {}
                }
                continue;
            }
            let h = match view {
                crate::term::NodeView::Bound(i) => absorb(absorb(SEED, 10), i as u64),
                crate::term::NodeView::Free(i) => absorb(absorb(SEED, 11), i as u64),
                crate::term::NodeView::Sort(l) => absorb_wide(absorb(SEED, 12), self.level(t, env, l)),
                crate::term::NodeView::Const(n, empty) => {
                    if empty {
                        self.constant_expr(input, n, &[])?
                    } else {
                        let us = t.const_universe_args(e);
                        self.constant_expr(input, n, &us)?
                    }
                }
                crate::term::NodeView::App(a, b) => absorb_wide(absorb_wide(absorb(SEED, 14), self.exprs[&a]), self.exprs[&b]),
                crate::term::NodeView::Lam(a, b) => absorb_wide(absorb_wide(absorb(SEED, 15), self.exprs[&a]), self.exprs[&b]),
                crate::term::NodeView::Pi(a, b) => absorb_wide(absorb_wide(absorb(SEED, 16), self.exprs[&a]), self.exprs[&b]),
                crate::term::NodeView::Let(a, b, c) => absorb_wide(
                    absorb_wide(absorb_wide(absorb(SEED, 17), self.exprs[&a]), self.exprs[&b]),
                    self.exprs[&c],
                ),
                crate::term::NodeView::Proj(n, i, a) => {
                    absorb_wide(absorb(absorb_wide(absorb(SEED, 18), self.constant(input, n)?), i as u64), self.exprs[&a])
                }
                crate::term::NodeView::Nat => absorb_nat(absorb(SEED, 19), t.nat_literal(e)),
                crate::term::NodeView::Str => absorb_bytes(absorb(SEED, 20), t.str_literal(e).as_bytes()),
            };
            self.exprs.insert(e, h);
        }
        Ok(self.exprs[&root])
    }
}

fn hints_equal(a: Hints, b: Hints) -> bool {
    match (a, b) {
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => true,
        (Hints::Regular(a), Hints::Regular(b)) => a == b,
        _ => false,
    }
}

impl Input {
    /// Drop the value fingerprints kept so far: the handles or declaration
    /// identities they read are changing.
    pub(crate) fn forget_fingerprints(&mut self) {
        self.fingerprints = Fingerprints::default();
    }

    /// False denotes a fresh name. An occupied name must match every source
    /// field; partial blocks and conflicting names fail before any mutation.
    /// A redeclared theorem is fingerprinted with fingerprints of its own,
    /// so that the check leaves the input unchanged.
    pub(super) fn identical_redeclaration(&self, new: &Declaration) -> Result<bool> {
        if let Declaration::Inductive(block) = new {
            return self.identical_block(block);
        }
        if let Declaration::MutualDefinitions { defs, safety } = new {
            return self.identical_mutual_definitions(defs, *safety);
        }
        let signature = match new {
            Declaration::Axiom { signature, .. }
            | Declaration::Definition { signature, .. }
            | Declaration::Theorem { signature, .. }
            | Declaration::Opaque { signature, .. }
            | Declaration::Quotient { signature, .. } => signature,
            Declaration::Inductive(_) | Declaration::MutualDefinitions { .. } => unreachable!(),
        };
        let Some(old) = self.env.decls().get(&signature.name) else {
            return Ok(false);
        };
        if self.is_opaque_def(signature.name) {
            return Err(crate::error::Error::structured(
                crate::error::KernelException::AlreadyDeclared { name: signature.name },
                "conflicting duplicate declaration",
            ));
        }
        let mut eq = Equal::default();
        let same = eq.signature(self, signature, old)
            && match new {
                Declaration::Axiom { unsafe_, .. } => {
                    matches!(old.kind, Kind::Axiom)
                        && old.identity.is_none()
                        && old.unsafe_ == *unsafe_
                        && !old.partial
                }
                Declaration::Definition {
                    value,
                    hints,
                    safety,
                    ..
                } => {
                    if let Kind::Definition {
                        value: old_value,
                        hints: old_hints,
                    } = old.kind
                    {
                        old.unsafe_ == matches!(safety, Safety::Unsafe)
                            && old.partial == matches!(safety, Safety::Partial)
                            && hints_equal(*hints, old_hints)
                            && eq.expr(&self.t, *value, old_value)
                    } else {
                        false
                    }
                }
                Declaration::Theorem { value, .. } => {
                    matches!(old.kind, Kind::Opaque)
                        && !old.unsafe_
                        && !old.partial
                        && match old.identity.as_deref() {
                            Some(Identity::Body {
                                value: old_value,
                                theorem: true,
                            }) => eq.expr(&self.t, *value, *old_value),
                            Some(Identity::Theorem { fingerprint }) => {
                                Fingerprints::default().expr(self, *value).is_ok_and(|f| f == *fingerprint)
                            }
                            _ => false,
                        }
                }
                Declaration::Opaque { value, unsafe_, .. } => {
                    matches!(old.kind, Kind::Opaque)
                        && old.unsafe_ == *unsafe_
                        && !old.partial
                        && match old.identity.as_deref() {
                            Some(Identity::Body {
                                value: old_value,
                                theorem: false,
                            }) => eq.expr(&self.t, *value, *old_value),
                            _ => false,
                        }
                }
                Declaration::Quotient { kind, .. } => {
                    !old.unsafe_
                        && !old.partial
                        && match &old.kind {
                            Kind::Quot(old_kind) => old_kind == kind.as_str(),
                            _ => false,
                        }
                }
                Declaration::Inductive(_) | Declaration::MutualDefinitions { .. } => false,
            };
        if same {
            Ok(true)
        } else {
            Err(crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: signature.name }, "conflicting duplicate declaration"))
        }
    }
    /// A block is new when none of its names is occupied, identical when every
    /// member matches an existing definition of the same safety, and an error
    /// otherwise.
    fn identical_mutual_definitions(&self, defs: &[MutualDefinition], safety: Safety) -> Result<bool> {
        let names: Vec<Name> = defs.iter().map(|d| d.signature.name).collect();
        if crate::parse::has_duplicates(&names) {
            return Err(crate::error::duplicate_mutual(&self.env, &names));
        }
        let occupied = defs
            .iter()
            .filter(|d| self.env.decls().contains_key(&d.signature.name))
            .count();
        if occupied == 0 {
            return Ok(false);
        }
        if occupied < defs.len() {
            return Err("partially present mutual definition block".into());
        }
        for d in defs {
            self.identical_redeclaration(&Declaration::Definition {
                signature: d.signature.clone(),
                value: d.value,
                hints: d.hints,
                safety,
            })?;
        }
        Ok(true)
    }
    fn identical_block(&self, block: &InductiveBlock) -> Result<bool> {
        let mut names = Vec::new();
        let mut used = FxHashSet::default();
        let mut occupied = false;
        let mut missing = false;
        for i in &block.types {
            names.push(i.signature.name);
            if !used.insert(i.signature.name) {
                return Err("duplicate inductive block name".into());
            }
            if self.env.decls().contains_key(&i.signature.name) {
                occupied = true;
            } else {
                missing = true;
            }
            for c in &i.constructors {
                if !used.insert(c.signature.name) {
                    return Err("duplicate inductive block name".into());
                }
                if self.env.decls().contains_key(&c.signature.name) {
                    occupied = true;
                } else {
                    missing = true;
                }
            }
        }
        if !occupied {
            return Ok(false);
        }
        if missing {
            return Err("partially present inductive block".into());
        }
        let mut eq = Equal::default();
        for i in &block.types {
            self.identical_type(&mut eq, i, block.params, &names)?;
        }
        Ok(true)
    }
    #[inline]
    fn identical_type(
        &self,
        eq: &mut Equal,
        i: &Inductive,
        block_params: u32,
        names: &Vec<Name>,
    ) -> Result<()> {
        let old = &self.env.decls()[&i.signature.name];
        if !eq.signature(self, &i.signature, old) || old.partial {
            return Err("conflicting duplicate inductive signature".into());
        }
        let Some(Identity::Inductive {
            params,
            indices,
            ctors,
            all,
            unsafe_,
            ..
        }) = old.identity.as_deref()
        else {
            return Err("conflicting duplicate inductive kind".into());
        };
        // Identical signatures and block structure determine the computed metadata.
        if *params != block_params as usize
            || *indices != i.indices as usize
            || all != names
            || *unsafe_ != i.unsafe_
            || ctors.len() != i.constructors.len()
        {
            return Err("conflicting duplicate inductive metadata".into());
        }
        let mut index = 0;
        while index < i.constructors.len() {
            let c = &i.constructors[index];
            if ctors[index] != c.signature.name {
                return Err("conflicting duplicate constructor order".into());
            }
            self.identical_constructor(eq, c, i.signature.name, block_params)?;
            index += 1;
        }
        Ok(())
    }
    #[inline]
    fn identical_constructor(
        &self,
        eq: &mut Equal,
        c: &Constructor,
        parent: Name,
        block_params: u32,
    ) -> Result<()> {
        let old = &self.env.decls()[&c.signature.name];
        if !eq.signature(self, &c.signature, old) || old.partial {
            return Err("conflicting duplicate constructor signature".into());
        }
        let (induct, params, fields, unsafe_) = match old.identity.as_deref() {
            Some(Identity::Constructor {
                induct,
                params,
                fields,
                unsafe_,
            }) => (*induct, *params, *fields, *unsafe_),
            _ => match old.kind {
                Kind::Constructor {
                    induct,
                    params,
                    fields,
                } => (induct, params, fields, old.unsafe_),
                _ => return Err("conflicting duplicate constructor kind".into()),
            },
        };
        if induct != parent
            || params != block_params as usize
            || fields != c.fields as usize
            || unsafe_ != c.unsafe_
        {
            return Err("conflicting duplicate constructor metadata".into());
        }
        Ok(())
    }
}

#[cfg(test)]
include!("../../tests/unit/declaration/identical.rs");
