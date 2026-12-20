//! Module views: which declarations a module of a file build sees, as Lean resolves names per import closure.
//!
//! Two modules outside each other's import closures may each declare the same name. The second declaration is
//! installed under a fresh structural copy name (either `n._leap_copy.k` or, when a proper prefix of `n` was
//! already copied in the current module, under that copied prefix so inductive constructors stay inside their
//! inductive's namespace), which only [`Input::declaration_name`] mints, so every installed declaration keeps a
//! unique name and everything after name resolution works on these names unchanged. A module's view maps each display
//! name with several copies to
//! the one its import closure sees; two visible copies are an import clash unless one subsumes the other as stock's
//! `subsumesInfo` decides (equal types and universe parameters, a theorem over a theorem or an axiom, or two
//! propositional axioms), and then resolve to the subsuming one.
//!
//! Base declarations have no module unless [`Input::base_owner`] names one, and every module sees them. The NDJSON
//! reader never enters a module: without a view, resolution is the identity, so a repeated name stays a duplicate
//! declaration. Checkpoints journal the views; a view lasts until the checkpoint that entered it closes.
use super::{DeclarationIdentity, Input, ModuleIdentity};
use crate::check::Result;
use crate::env::{Decl, Environment, Identity, Kind, NameKey};
use crate::storage::{Base, Map};
use crate::term::{Expr, Name, Terms};
use std::sync::Arc;

#[path = "views/bootstrap.rs"]
mod bootstrap;

/// The name component of copies.
pub(crate) const COPY: &str = "_leap_copy";

#[derive(Default)]
pub(crate) struct ModuleViews {
    /// The ordinal of each module entered, by the caller's module index.
    modules: Map<u32, u32>,
    ordinals_by_name: Map<Arc<str>, u32>,
    names: Base<Arc<str>>,
    /// Direct requirements, by ordinal, used to order mutually subsuming copies.
    parents: Base<Vec<u32>>,
    /// Each module's import closure, itself included, as a bitset over ordinals.
    closures: Base<Vec<u64>>,
    /// The number of base modules, which take the first ordinals.
    base: usize,
    /// The module and optional section-local row of each owned declaration (`NO_DECLARATION_ROW` when unindexed).
    owners: crate::storage::packed::OwnerMap,
    /// Native identities supplied for caller module indices, before entering them.
    native_modules: Map<u32, Arc<str>>,
    native_indices: Map<Arc<str>, u32>,
    /// Committed kernel sections by caller module index.
    pub(super) artifacts: Map<u32, Arc<super::artifact::Installed>>,
    /// Logical module names by ordinal. Unnamed modules use their local ordinal.
    identities: Base<Option<Arc<str>>>,
    next_row: u32,
    pub(super) direct_imports: Vec<u32>,
    pub(super) installed_blocks: Vec<Vec<Name>>,
    /// Every installed declaration of each display name that has copies, in installation order.
    copies: Map<Name, Vec<Name>>,
    /// The display name of each installed copy.
    copy_of: Map<Name, Name>,
    /// The display names that have copies, in the order they got their first.
    repeated: Base<Name>,
    /// The current module's ordinal.
    current: Option<u32>,
    /// The current view's declaration of each display name it does not resolve to itself.
    local: Map<Name, Name>,
    /// The copies minted in the current view, with their display names.
    minted: Map<Name, Name>,
    /// Full declarations of the current view's imported partial axioms.
    partial_definitions: Vec<Arc<Decl>>,
    /// Per-`Name` `owner_ordinal + 1` for registered unexposed definitions (`0` if exposed/not registered).
    unexposed_owner: Arc<Vec<u32>>,
    /// Registered native arithmetic names eligible for authorized numeral computation.
    unexposed_native: Vec<Name>,
    /// Checkpoint undo log for `unexposed_owner` updates.
    unexposed_undo: Vec<Name>,
    /// Active checking-view body visibility mask for the entered module, or `None` when unmasked / `expose_all`.
    pub(super) current_opaque: Option<Arc<crate::synthetic::OpaqueMask>>,
    generation: u64,
    /// Whether an export name record had the component [`COPY`].
    read_copy_component: bool,
}

/// Where the views stand at a checkpoint.
pub(crate) struct ViewsMark {
    closures: usize,
    base: usize,
    repeated: usize,
    pub(super) current: Option<u32>,
    next_row: u32,
    blocks: usize,
    unexposed_undo: usize,
    unexposed_len: usize,
    unexposed_native: usize,
}

impl ModuleViews {
    /// Seal the module sequences, whose values `share` gives out from now on.
    pub(crate) fn seal(&mut self) {
        self.names.seal();
        self.parents.seal();
        self.closures.seal();
        self.identities.seal();
        self.repeated.seal();
    }
    /// The registry and ownership these views hold outside a module, as a loaded image restores them: the sealed
    /// module sequences shared, the maps copied, no current module.
    pub(crate) fn share(&self) -> Self {
        assert!(self.current.is_none(), "share views inside a module");
        Self {
            modules: self.modules.clone(),
            ordinals_by_name: self.ordinals_by_name.clone(),
            names: self.names.share(),
            parents: self.parents.share(),
            closures: self.closures.share(),
            base: self.base,
            owners: self.owners.clone(),
            native_modules: self.native_modules.clone(),
            native_indices: self.native_indices.clone(),
            artifacts: self.artifacts.clone(),
            identities: self.identities.share(),
            copies: self.copies.clone(),
            copy_of: self.copy_of.clone(),
            repeated: self.repeated.share(),
            unexposed_owner: Arc::clone(&self.unexposed_owner),
            unexposed_native: self.unexposed_native.clone(),
            ..Self::default()
        }
    }
    pub(super) fn is_empty(&self) -> bool {
        self.current.is_none() && self.local.len() == 0
    }
    pub(crate) fn begin(&mut self) -> ViewsMark {
        self.modules.begin();
        self.ordinals_by_name.begin();
        self.artifacts.begin();
        self.owners.begin();
        self.copies.begin();
        self.copy_of.begin();
        ViewsMark {
            closures: self.closures.len(),
            base: self.base,
            repeated: self.repeated.len(),
            current: self.current,
            next_row: self.next_row,
            blocks: self.installed_blocks.len(),
            unexposed_undo: self.unexposed_undo.len(),
            unexposed_len: self.unexposed_owner.len(),
            unexposed_native: self.unexposed_native.len(),
        }
    }
    /// Keep the changes since `mark`; the view ends with the checkpoint that entered it.
    pub(crate) fn commit(&mut self, mark: &ViewsMark) {
        self.modules.commit();
        self.ordinals_by_name.commit();
        self.artifacts.commit();
        self.owners.commit();
        self.copies.commit();
        self.copy_of.commit();
        if mark.current.is_none() && self.current.is_some() {
            self.current = None;
            self.current_opaque = None;
            self.next_row = 0;
            self.direct_imports.clear();
            self.installed_blocks.clear();
            self.clear_view();
        }
    }
    pub(crate) fn clear_unexposed_undo(&mut self) {
        self.unexposed_undo.clear();
    }
    pub(crate) fn rollback(&mut self, t: &Terms, env: &Environment, mark: ViewsMark) {
        self.modules.rollback();
        self.ordinals_by_name.rollback();
        self.artifacts.rollback();
        self.owners.rollback();
        self.copies.rollback();
        self.copy_of.rollback();
        self.closures.truncate(mark.closures);
        self.identities.truncate(mark.closures);
        self.names.truncate(mark.closures);
        self.parents.truncate(mark.closures);
        self.repeated.truncate(mark.repeated);
        self.base = mark.base;
        self.current = mark.current;
        self.next_row = mark.next_row;
        self.installed_blocks.truncate(mark.blocks);
        if self.unexposed_undo.len() > mark.unexposed_undo {
            let table = Arc::make_mut(&mut self.unexposed_owner);
            // Registration only writes empty slots, once each.
            while self.unexposed_undo.len() > mark.unexposed_undo {
                let name = self.unexposed_undo.pop().expect("registered name");
                table[name as usize] = 0;
            }
            table.truncate(mark.unexposed_len);
            self.unexposed_native.truncate(mark.unexposed_native);
        }
        if self.current.is_none() {
            self.direct_imports.clear();
            self.partial_definitions.clear();
            self.current_opaque = None;
        }
        self.clear_view();
        if self.current.is_some() {
            self.select_all(t, env).expect("a rollback removes copies only");
        }
    }
    fn clear_view(&mut self) {
        if self.local.len() != 0 || self.minted.len() != 0 {
            self.generation = self.generation.checked_add(1).expect("view generation overflow");
        }
        self.local = Map::default();
        self.minted = Map::default();
    }
    fn add_module(&mut self, module: u32, name: &str, imports: &[u32]) -> Result<u32> {
        if self.modules.contains_key(&module) || self.ordinals_by_name.contains_key(name) {
            return Err(format!("module {name} is entered already").into());
        }
        let ordinal = u32::try_from(self.closures.len()).map_err(|_| "too many modules")?;
        let mut closure = vec![0u64; ordinal as usize / 64 + 1];
        closure[ordinal as usize / 64] |= 1 << (ordinal % 64);
        let mut parents = Vec::with_capacity(imports.len());
        let mut i = 0;
        while i < imports.len() {
            let import = imports[i];
            let Some(&o) = self.modules.get(&import) else {
                return Err(format!("module {module} imports module {import}, which is not entered").into());
            };
            parents.push(o);
            union_closure(&mut closure, &self.closures[o as usize]);
            i += 1;
        }
        self.closures.push(closure);
        self.identities.push(self.native_modules.get(&module).cloned());
        self.modules.insert(module, ordinal);
        let name: Arc<str> = Arc::from(name);
        self.ordinals_by_name.insert(name.clone(), ordinal);
        self.names.push(name);
        self.parents.push(parents);
        Ok(ordinal)
    }
    fn remove_last_module(&mut self, module: u32) {
        let name = self.names.pop().expect("module was added");
        self.modules.remove(&module);
        self.ordinals_by_name.remove(&name);
        self.identities.pop();
        self.parents.pop();
        self.closures.pop();
    }
    fn visible(&self, n: Name) -> bool {
        let Some(current) = self.current else { return true };
        let Some(owner) = self.owners.owner(n) else { return true };
        self.includes(current, owner)
    }
    pub(crate) fn is_opaque_def(&self, n: Name) -> bool {
        self.current_opaque.as_ref().is_some_and(|m| m.is_hidden(n))
    }
    fn resolve_owner_decl(&self, owner: u32, display: Name) -> Option<Name> {
        if let Some(copies) = self.copies.get(&display) {
            let mut ci = 0;
            while ci < copies.len() {
                let cand = copies[ci];
                if self.owners.owner(cand) == Some(owner) {
                    return Some(cand);
                }
                ci += 1;
            }
            None
        } else {
            (self.owners.owner(display) == Some(owner)).then_some(display)
        }
    }
    /// Select the active checking-view body visibility mask before resolving competing copies.
    fn select_opaque_mask(&mut self, expose_all: bool, expose_private_of: &[u32]) -> Result<()> {
        self.current_opaque = self.opaque_mask(expose_all, expose_private_of)?;
        Ok(())
    }
    fn opaque_mask(&self, expose_all: bool, expose_private_of: &[u32]) -> Result<Option<Arc<crate::synthetic::OpaqueMask>>> {
        let current = self.current.expect("an entered module");
        if expose_all {
            if !expose_private_of.is_empty() {
                return Err("expose_private_of must be empty when expose_all is set".into());
            }
            return Ok(None);
        }
        let mut private_visible = if expose_private_of.is_empty() {
            Vec::new()
        } else {
            vec![0u64; current as usize / 64 + 1]
        };
        let mut i = 0;
        while i < expose_private_of.len() {
            let module = expose_private_of[i];
            let &owner = self.modules.get(&module).ok_or("unknown expose_private_of module")?;
            if owner == current || !self.includes(current, owner) {
                return Err("expose_private_of module is outside the module's imports".into());
            }
            let word = owner as usize / 64;
            let bit = 1u64 << (owner % 64);
            if private_visible[word] & bit != 0 {
                return Err("duplicate expose_private_of module".into());
            }
            private_visible[word] |= bit;
            i += 1;
        }
        if self.unexposed_owner.is_empty() {
            return Ok(None);
        }
        Ok(Some(Arc::new(crate::synthetic::OpaqueMask {
            unexposed_owner: Arc::clone(&self.unexposed_owner),
            unexposed_native: self.unexposed_native.clone(),
            current,
            private_visible,
        })))
    }
    /// Select the export form of one installed declaration, before resolving competing copies.
    fn select_partial_axioms(&mut self, env: &mut Environment, axioms: &[(u32, Name)]) -> Result<()> {
        let current = self.current.expect("an entered module");
        for &(module, display) in axioms {
            let &owner = self.modules.get(&module).ok_or("unknown partial axiom owner")?;
            if owner == current || !self.includes(current, owner) {
                return Err("partial axiom owner is outside the module's imports".into());
            }
            let n = self.resolve_owner_decl(owner, display).ok_or("partial axiom has no installed declaration")?;
            let d = env.decls().get(&n).ok_or("partial axiom has no installed declaration")?;
            if !d.partial {
                return Err("partial axiom does not name a partial definition".into());
            }
            let axiom = Decl {
                name: n, params: d.params.clone(), ty: d.ty, kind: Kind::Axiom,
                unsafe_: true, partial: false, identity: None,
            };
            self.partial_definitions.push(d.clone());
            env.replace_view_declaration(Arc::new(axiom));
        }
        Ok(())
    }
    fn restore_partial_definitions(&mut self, env: &mut Environment) {
        for d in self.partial_definitions.drain(..) {
            env.replace_view_declaration(d);
        }
    }
    fn includes(&self, current: u32, owner: u32) -> bool {
        let closure = &self.closures[current as usize];
        closure.get(owner as usize / 64).is_some_and(|w| w & (1 << (owner % 64)) != 0)
    }
    /// Build the current view's resolution of every repeated display name.
    fn select_all(&mut self, t: &Terms, env: &Environment) -> Result<()> {
        let mut local = Map::default();
        let mut i = 0;
        let mut ranks = None;
        while i < self.repeated.len() {
            let display = self.repeated[i];
            if let Some(chosen) = self.select(t, env, display, &mut ranks)?
                && chosen != display
            {
                local.insert(display, chosen);
            }
            i += 1;
        }
        if local.len() != 0 {
            self.generation = self.generation.checked_add(1).expect("view generation overflow");
        }
        self.local = local;
        Ok(())
    }
    /// The declaration of `display` the current view sees, as stock's import keeps one of several copies.
    fn select(&self, t: &Terms, env: &Environment, display: Name, ranks: &mut Option<Vec<usize>>) -> Result<Option<Name>> {
        let copies = &self.copies[&display];
        let mut chosen: Option<Name> = None;
        let mut i = 0;
        while i < copies.len() {
            let c = copies[i];
            i += 1;
            if !self.visible(c) {
                continue;
            }
            chosen = match chosen {
                None => Some(c),
                Some(prev) if subsumes(t, env, &self.current_opaque, c, prev) => {
                    if subsumes(t, env, &self.current_opaque, prev, c) {
                        if ranks.is_none() {
                            *ranks = Some(self.canonical_ranks());
                        }
                        let ranks = ranks.as_ref().expect("canonical ranks were calculated");
                        let rank = |name| self.owners.owner(name).map_or(0, |owner| ranks[owner as usize]);
                        Some(if rank(c) > rank(prev) { c } else { prev })
                    } else {
                        Some(c)
                    }
                }
                Some(prev) if subsumes(t, env, &self.current_opaque, prev, c) => Some(prev),
                Some(_) => {
                    return Err(crate::error::Error::structured(
                        crate::error::KernelException::AlreadyDeclared { name: display },
                        format!("import failed, environment already contains '{}' from another module", env.names()[display as usize]),
                    ));
                }
            };
        }
        Ok(chosen)
    }
    /// Canonical topological order of the current closure, with logical names breaking ties.
    fn canonical_ranks(&self) -> Vec<usize> {
        let current = self.current.expect("a module view is active") as usize;
        let closure = &self.closures[current];
        let mut indegree = vec![0; current + 1];
        let mut dependents = vec![Vec::new(); current + 1];
        let mut ready = Vec::new();
        let mut module = 0;
        while module <= current {
            if closure[module / 64] & (1 << (module % 64)) != 0 {
                let parents = &self.parents[module];
                add_dependents(&mut dependents, parents, module);
                indegree[module] = parents.len();
                if indegree[module] == 0 {
                    self.push_ready(&mut ready, module);
                }
            }
            module += 1;
        }
        let mut ranks = vec![0; current + 1];
        let mut rank = 1;
        while let Some(module) = self.pop_ready(&mut ready) {
            ranks[module] = rank;
            rank += 1;
            self.release_dependents(&dependents[module], &mut indegree, &mut ready);
        }
        ranks
    }
    fn release_dependents(
        &self,
        dependents: &[usize],
        indegree: &mut [usize],
        ready: &mut Vec<usize>,
    ) {
        let mut i = 0;
        while i < dependents.len() {
            let next = dependents[i];
            indegree[next] -= 1;
            if indegree[next] == 0 {
                self.push_ready(ready, next);
            }
            i += 1;
        }
    }
    fn name_precedes(&self, left: usize, right: usize) -> bool {
        let left = self.names[left].as_bytes();
        let right = self.names[right].as_bytes();
        let mut i = 0;
        while i < left.len() && i < right.len() {
            if left[i] != right[i] {
                return left[i] < right[i];
            }
            i += 1;
        }
        left.len() < right.len()
    }
    /// Keep the ready modules in a min-heap ordered by logical name.
    fn push_ready(&self, ready: &mut Vec<usize>, module: usize) {
        let mut i = ready.len();
        ready.push(module);
        while i != 0 {
            let parent = (i - 1) / 2;
            let prior = ready[parent];
            if !self.name_precedes(module, prior) {
                break;
            }
            ready[i] = prior;
            i = parent;
        }
        ready[i] = module;
    }
    fn pop_ready(&self, ready: &mut Vec<usize>) -> Option<usize> {
        if ready.is_empty() {
            return None;
        }
        let first = ready[0];
        let last = ready.pop().expect("the ready heap is nonempty");
        if ready.is_empty() {
            return Some(first);
        }
        let mut i = 0;
        while i < ready.len() / 2 {
            let mut child = 2 * i + 1;
            let right = child + 1;
            if right < ready.len() && self.name_precedes(ready[right], ready[child]) {
                child = right;
            }
            if !self.name_precedes(ready[child], last) {
                break;
            }
            ready[i] = ready[child];
            i = child;
        }
        ready[i] = last;
        Some(first)
    }
    /// Record `n`, just installed, as the current module's, and as a copy of its display name `display`.
    fn register(&mut self, n: Name, display: Name, env: &Environment) -> bool {
        let Some(current) = self.current else { return false };
        let row = if self.identities[current as usize].is_some() {
            let row = self.next_row;
            assert!(row != crate::storage::packed::NO_DECLARATION_ROW, "module declaration row overflow");
            self.next_row += 1;
            row
        } else {
            crate::storage::packed::NO_DECLARATION_ROW
        };
        self.owners.insert(n, (current, row));
        if display == n {
            if let Some(copies) = self.copies.get(&display) {
                let mut copies = copies.clone();
                if !copies.contains(&n) {
                    copies.push(n);
                    self.copies.insert(display, copies);
                }
            }
            return false;
        }
        let mut copies = match self.copies.get(&display) {
            Some(copies) => copies.clone(),
            None => {
                self.repeated.push(display);
                if env.decls().contains_key(&display) { vec![display] } else { Vec::new() }
            }
        };
        copies.push(n);
        self.copies.insert(display, copies);
        self.copy_of.insert(n, display);
        if self.local.get(&display) != Some(&n) {
            self.local.insert(display, n);
            self.generation = self.generation.checked_add(1).expect("view generation overflow");
            return true;
        }
        false
    }
}

fn union_closure(closure: &mut [u64], imported: &[u64]) {
    let mut i = 0;
    while i < imported.len() {
        closure[i] |= imported[i];
        i += 1;
    }
}

fn add_dependents(dependents: &mut [Vec<usize>], parents: &[u32], module: usize) {
    let mut i = 0;
    while i < parents.len() {
        dependents[parents[i] as usize].push(module);
        i += 1;
    }
}

/// The exported axiom form retains the declaration's safety bit.
fn axiom_form(mask: &Option<Arc<crate::synthetic::OpaqueMask>>, name: Name, d: &crate::env::Decl) -> bool {
    matches!(d.kind, Kind::Axiom)
        || (matches!(d.kind, Kind::Definition { .. }) && !d.partial && mask.as_ref().is_some_and(|m| m.is_hidden(name)))
}

/// Stock's `subsumesInfo`: `a` may stand for `b` when both have the same type and universe parameters and `a` is a
/// theorem and `b` a theorem or a safe axiom (including a masked non-exposed safe definition), or both are axioms of
/// the same safety with propositional types.
fn subsumes(
    t: &Terms,
    env: &Environment,
    opaque: &Option<Arc<crate::synthetic::OpaqueMask>>,
    a_name: Name,
    b_name: Name,
) -> bool {
    let (Ok(a), Ok(b)) = (env.get(a_name), env.get(b_name)) else { return false };
    if a.params != b.params || !t.same_structure(a.ty, b.ty) {
        return false;
    }
    let theorem = |d: &crate::env::Decl| {
        matches!(d.kind, Kind::Opaque)
            && matches!(d.identity.as_deref(), Some(Identity::Body { theorem: true, .. } | Identity::Theorem { .. }))
    };
    if theorem(a) {
        return theorem(b) || (axiom_form(opaque, b_name, b) && !b.unsafe_);
    }
    axiom_form(opaque, a_name, a)
        && axiom_form(opaque, b_name, b)
        && a.unsafe_ == b.unsafe_
        && prop_cheap(t, env, a.ty)
}

/// Stock's `isPropCheap`: `ty = ∀ ..., p xs...` where `p : ∀ args..., Prop` has as many binders as `xs`.
fn prop_cheap(t: &Terms, env: &Environment, ty: Expr) -> bool {
    let mut e = ty;
    while let crate::term::NodeView::Pi(_, body) = t.view_node(e) {
        e = body;
    }
    let mut args = 0usize;
    while let crate::term::NodeView::App(f, _) = t.view_node(e) {
        e = f;
        args += 1;
    }
    let crate::term::NodeView::Const(p, _) = t.view_node(e) else { return false };
    let Ok(p) = env.get(p) else { return false };
    let mut p = p.ty;
    while args > 0 {
        let crate::term::NodeView::Pi(_, body) = t.view_node(p) else { return false };
        p = body;
        args -= 1;
    }
    matches!(t.view_node(p), crate::term::NodeView::Sort(0))
}

/// Whether some component of `n` is the reserved [`COPY`].
fn has_copy_component(env: &Environment, mut n: Name) -> bool {
    loop {
        match env.name_key(n) {
            NameKey::Root => return false,
            NameKey::Str(pre, s) => {
                if s.as_ref() == COPY {
                    return true;
                }
                n = *pre;
            }
            NameKey::Num(pre, _) => n = *pre,
        }
    }
}

impl Input {
    /// Associate a native module's logical name with its caller index before entering it.
    pub fn name_native_module(&mut self, module: u32, name: &str) -> Result<()> {
        self.transaction_ready()?;
        if self.transaction.is_some() || name.is_empty() {
            return Err("native module identities require a name and no active checkpoint".into());
        }
        if self.views.modules.contains_key(&module)
            || self.views.native_modules.contains_key(&module)
            || self.views.native_indices.contains_key(name)
        {
            return Err("native module identity is already registered".into());
        }
        let name: Arc<str> = Arc::from(name);
        self.views.native_modules.insert(module, name.clone());
        self.views.native_indices.insert(name, module);
        Ok(())
    }

    /// Resolve an installed declaration to the same identity throughout its lifetime.
    pub(crate) fn declaration_identity(&self, name: Name) -> Option<DeclarationIdentity<'_>> {
        if let Some((module, row)) = self.views.owners.declaration_row(name) {
            let module = ModuleIdentity::Native(self.views.identities[module as usize].as_deref()?);
            return Some(DeclarationIdentity { module, row });
        }
        if let Some(ordinal) = self.views.owners.owner(name) {
            if ordinal as usize >= self.views.base {
                return Some(DeclarationIdentity {
                    module: ModuleIdentity::Local(ordinal.checked_add(1)?),
                    row: name,
                });
            }
        }
        if self.env.decls().contains_key(&name) {
            return Some(DeclarationIdentity { module: ModuleIdentity::Local(0), row: name });
        }
        None
    }

    /// Register non-partial definitions owned by `module` as unexposed (body-hidden to downstream `module`
    /// views that do not include `module` in `expose_private_of`).
    pub fn register_unexposed_defs(&mut self, module: u32, display_names: &[Name]) -> Result<()> {
        self.transaction_ready()?;
        if self.views.current.is_some() {
            return Err("cannot register unexposed definitions inside an active module view".into());
        }
        if !self.jobs.is_empty() {
            return Err("registering unexposed definitions requires the earlier checks to be finished".into());
        }
        if display_names.is_empty() {
            return Ok(());
        }
        let (tag, resolved, max_name) = self.resolve_unexposed(module, display_names)?;
        let table = Arc::make_mut(&mut self.views.unexposed_owner);
        if table.len() <= max_name {
            table.resize(max_name + 1, 0);
        }
        for (n, native) in resolved {
            if native {
                self.views.unexposed_native.push(n);
            }
            if self.transaction.is_some() {
                self.views.unexposed_undo.push(n);
            }
            table[n as usize] = tag;
        }
        Ok(())
    }

    /// Resolve and validate the entire batch before changing the registration table.
    fn resolve_unexposed(&self, module: u32, display_names: &[Name]) -> Result<(u32, Vec<(Name, bool)>, usize)> {
        let &owner = self.views.modules.get(&module).ok_or("unknown unexposed definition owner")?;
        let mut resolved = Vec::with_capacity(display_names.len());
        let mut seen = rustc_hash::FxHashSet::default();
        let mut max_name = 0usize;
        for &display in display_names {
            let n = self
                .views
                .resolve_owner_decl(owner, display)
                .ok_or("unexposed definition has no installed declaration")?;
            let d = self
                .env
                .decls()
                .get(&n)
                .ok_or("unexposed definition has no installed declaration")?;
            if !matches!(d.kind, Kind::Definition { .. }) || d.partial {
                return Err("unexposed definition must name a non-partial definition".into());
            }
            if !seen.insert(n) {
                return Err("duplicate unexposed definition".into());
            }
            if self.views.unexposed_owner.get(n as usize).copied().unwrap_or(0) != 0 {
                return Err("unexposed definition is already registered".into());
            }
            max_name = max_name.max(n as usize);
            resolved.push((n, !d.unsafe_ && crate::native::Op::of(&self.env.names()[n as usize]).is_some()));
        }
        let tag = owner.checked_add(1).ok_or("module ordinal overflow")?;
        Ok((tag, resolved, max_name))
    }

    /// Enter import root `module`'s view in an import root's input, as [`Input::enter_module`] enters a module's, with
    /// the partial definitions of its imports it sees as axioms (`partial_axioms`, as a native module's entry takes
    /// them) and its body-exposure settings (`expose_all`, `expose_private_of`). The module must not be one registered
    /// as a native module: a root publishes nothing.
    pub fn enter_root_view(
        &mut self,
        module: u32,
        name: &str,
        imports: &[u32],
        partial_axioms: &[(u32, Name)],
        expose_all: bool,
        expose_private_of: &[u32],
    ) -> Result<()> {
        self.transaction_ready()?;
        if !self.root {
            return Err("only an import root's input enters a root view".into());
        }
        if self.native_module_name(module).is_some() {
            return Err("an import root's view is no native module's".into());
        }
        self.enter_module_view(module, name, imports, partial_axioms, expose_all, expose_private_of)?;
        self.root_view = Some(module);
        Ok(())
    }
    pub(in crate::parse) fn enter_module_view(
        &mut self,
        module: u32,
        name: &str,
        imports: &[u32],
        partial_axioms: &[(u32, Name)],
        expose_all: bool,
        expose_private_of: &[u32],
    ) -> Result<()> {
        if self.transaction.is_none() {
            return Err("entering a module requires an active checkpoint".into());
        }
        if self.views.current.is_some() {
            return Err("a module is entered already".into());
        }
        // A mask replaces declarations or hides definition bodies, which queued checks read as they were.
        if !partial_axioms.is_empty() && !self.jobs.is_empty() {
            return Err("masking partial axioms requires the earlier checks to be finished".into());
        }
        if !expose_all && !self.views.unexposed_owner.is_empty() && !self.jobs.is_empty() {
            return Err("masking unexposed definitions requires the earlier checks to be finished".into());
        }
        if self.native_module_name(module).is_some_and(|expected| expected != name) {
            return Err("module name differs from its registered artifact identity".into());
        }
        let ordinal = self.views.add_module(module, name, imports)?;
        self.views.current = Some(ordinal);
        let selected = self
            .views
            .select_partial_axioms(&mut self.env, partial_axioms)
            .and_then(|()| self.views.select_opaque_mask(expose_all, expose_private_of))
            .and_then(|()| self.views.select_all(&self.t, &self.env));
        if let Err(error) = selected {
            self.views.restore_partial_definitions(&mut self.env);
            self.views.current_opaque = None;
            self.views.current = None;
            self.views.remove_last_module(module);
            return Err(error);
        }
        if self.views.identities[ordinal as usize].is_some() {
            self.views.direct_imports.extend_from_slice(imports);
        }
        if self.has_partial_axioms() || self.views.current_opaque.is_some() {
            self.clear_checking_stores_for_mask();
        } else {
            self.refresh_context(false);
        }
        self.clear_dependencies();
        Ok(())
    }
    pub(super) fn has_partial_axioms(&self) -> bool {
        !self.views.partial_definitions.is_empty()
    }
    pub(crate) fn is_opaque_def(&self, name: Name) -> bool {
        self.views.is_opaque_def(name)
    }
    pub(super) fn restore_partial_definitions(&mut self) {
        if self.has_partial_axioms() {
            self.views.restore_partial_definitions(&mut self.env);
            self.clear_checking_stores_for_mask();
        }
    }
    /// The current view's declaration of display name `n`: the visible copy, else `n`.
    pub fn visible_constant(&self, n: Name) -> Name {
        if self.views.local.len() == 0 {
            return n;
        }
        self.views.local.get(&n).copied().unwrap_or(n)
    }
    /// The name to declare display name `n` under in the current view: its visible declaration, or `n` when no
    /// declaration has or reserves it ([`Environment::taken`]) and no proper prefix of `n` is a copy declared in the
    /// current view; when all existing declarations are invisible, or a proper prefix of `n` was copied in this view
    /// (so constructors of a copied inductive stay inside its namespace), a fresh copy, which
    /// [`Input::visible_constant`] returns for `n` from now on in this view. An import root's input declares a
    /// protected name ([`crate::synthetic::is_protected`]) under a fresh copy also when no declaration has it, so that
    /// nothing a running program declares is a builtin or resolves a spelling. A root's primitive quotients are copies
    /// too, which the quotient check reads through the root's view (`quotient::declare`). Without a view, `n`.
    pub fn declaration_name(&mut self, n: Name) -> Name {
        let protect = self.root;
        self.view_declaration_name(n, protect)
    }
    /// The name a replayed module section declares display name `n` under: [`Input::declaration_name`]'s, but a protected
    /// spelling no declaration has keeps its exact key also in an import root's input, as the section's writer
    /// declared it (`check_relocation` refuses to move the fixed names).
    pub(crate) fn replay_declaration_name(&mut self, n: Name) -> Name {
        self.view_declaration_name(n, false)
    }
    fn view_declaration_name(&mut self, n: Name, protect: bool) -> Name {
        if self.views.current.is_none() {
            return n;
        }
        if let Some(&c) = self.views.local.get(&n) {
            return c;
        }
        // A package registers its generated recursor names also when it omits a recursor, so a hidden block's
        // reserved name gets a copy like a hidden declaration's.
        if self.env.taken(n) && self.views.visible(n) {
            return n;
        }
        // Do not relocate names crafted with the reserved `_leap_copy` component: leave them to `screen_copy_name`.
        let relocated = if has_copy_component(&self.env, n) {
            None
        } else {
            self.minted_prefix(n)
        };
        let exact = relocated.is_none()
            && !self.env.taken(n)
            && !(protect && crate::synthetic::is_protected(&self.env, n));
        if exact {
            return n;
        }
        let copy = match relocated {
            Some(candidate)
                if !self.env.taken(candidate) && !self.views.minted.contains_key(&candidate) =>
            {
                candidate
            }
            _ => {
                let base = relocated.unwrap_or(n);
                let marker = self.env.str_name(base, COPY);
                let mut k: u32 = 1;
                loop {
                    let copy = self.env.num_name(marker, k.into());
                    if !self.env.taken(copy) && !self.views.minted.contains_key(&copy) {
                        break copy;
                    }
                    k += 1;
                }
            }
        };
        self.views.minted.insert(copy, n);
        self.views.local.insert(n, copy);
        self.views.generation = self.views.generation.checked_add(1).expect("view generation overflow");
        self.refresh_context(false);
        copy
    }
    /// Whether `copy` is a copy minted or already installed in the current module's view.
    fn is_current_view_copy(&self, copy: Name) -> bool {
        self.views.minted.contains_key(&copy)
            || (self.views.copy_of.contains_key(&copy)
                && self.views.owners.owner(copy) == self.views.current)
    }
    /// If a proper prefix of `n` is a copy in the current view, return `n` with its longest such
    /// prefix replaced by that copy (so constructors of a copied inductive stay inside its
    /// namespace, as nested inductive specialization requires).
    fn minted_prefix(&mut self, n: Name) -> Option<Name> {
        if self.views.local.len() == 0 {
            return None;
        }
        self.relocate_minted_prefix(n)
    }
    fn relocate_minted_prefix(&mut self, n: Name) -> Option<Name> {
        match self.env.name_key(n).clone() {
            NameKey::Root => None,
            NameKey::Str(pre, s) => {
                let relocated_pre = if let Some(&copy) = self.views.local.get(&pre)
                    && self.is_current_view_copy(copy)
                {
                    copy
                } else {
                    self.relocate_minted_prefix(pre)?
                };
                Some(self.env.str_name(relocated_pre, &s))
            }
            NameKey::Num(pre, i) => {
                let relocated_pre = if let Some(&copy) = self.views.local.get(&pre)
                    && self.is_current_view_copy(copy)
                {
                    copy
                } else {
                    self.relocate_minted_prefix(pre)?
                };
                Some(self.env.num_name(relocated_pre, i))
            }
        }
    }
    /// The installed declaration spelling `text` names in the current view (`synthetic`): the declaration spelled
    /// exactly so, when the view sees it and routes the spelling to it. A copy is never a builtin, so a view routing
    /// the spelling to a copy has none.
    pub(crate) fn spelling(&self, text: &str) -> Option<Name> {
        let &n = self.env.name_map().get(text)?;
        (self.visible_constant(n) == n && self.env.decls().contains_key(&n) && self.views.visible(n)).then_some(n)
    }
    /// The spelling context of what is declared now.
    pub(crate) fn context(&self) -> Arc<crate::synthetic::Context> {
        Arc::clone(&self.context)
    }
    /// Live spelling resolution carrying the active checking-view body visibility mask.
    pub(crate) fn live_context(&self) -> crate::synthetic::Context {
        crate::synthetic::Context::live_with_opaque(self.views.current_opaque.clone())
    }
    /// Refresh the spelling context eagerly after a spelling, view, mask, ownership or rollback change.
    /// With `force`, always allocate a new generation even if every spelling resolves alike.
    pub(crate) fn refresh_context(&mut self, force: bool) {
        let mut names: crate::synthetic::Resolutions = [None; crate::synthetic::SPELLINGS.len()];
        for (i, text) in crate::synthetic::SPELLINGS.iter().enumerate() {
            names[i] = self.spelling(text);
        }
        if force || !self.context.resolves_as(&names) {
            self.generations = self.generations.checked_add(1).expect("spelling context generation overflow");
            self.context = Arc::new(crate::synthetic::Context::new(
                self.generations,
                names,
                self.context.refreshed_mask(force, &self.views.current_opaque),
            ));
        }
    }
    /// Whether the current view sees a declaration of display name `n`.
    pub fn declared(&self, n: Name) -> bool {
        let c = self.visible_constant(n);
        self.env.decls().contains_key(&c) && self.views.visible(c)
    }
    /// The display name of `n`: a copy's original name, also inside the names generated from a copy (`T'.rec`).
    pub fn display_name(&mut self, n: Name) -> Name {
        if self.views.copy_of.len() == 0 && self.views.minted.len() == 0 {
            return n;
        }
        self.display(n)
    }
    fn display(&mut self, n: Name) -> Name {
        if let Some(&d) = self.views.copy_of.get(&n).or_else(|| self.views.minted.get(&n)) {
            return d;
        }
        match self.env.name_key(n).clone() {
            NameKey::Root => n,
            NameKey::Str(pre, s) => {
                let p = self.display(pre);
                if p == pre { n } else { self.env.str_name(p, &s) }
            }
            NameKey::Num(pre, i) => {
                let p = self.display(pre);
                if p == pre { n } else { self.env.num_name(p, i) }
            }
        }
    }
    /// Whether display name `n` has copies or a view-specific declaration: terms naming it depend on the view.
    pub fn repeated(&self, n: Name) -> bool {
        self.views.copies.contains_key(&n) || self.views.local.contains_key(&n)
    }
    /// Changes whenever the current view's resolution of some display name changes.
    pub fn view_generation(&self) -> u64 {
        self.views.generation
    }
    /// Note an export name record with component `part`.
    #[inline(always)]
    pub(crate) fn read_name_part(&mut self, part: &str) {
        if part.len() == COPY.len() && part == COPY {
            self.views.read_copy_component = true;
        }
    }
    /// Reject an export's declaration of a name with the reserved component [`COPY`]. Export names only have it
    /// after a name record with that component.
    #[inline(always)]
    pub(crate) fn reject_copy_name(&self, n: Name) -> Result<()> {
        if !self.views.read_copy_component {
            return Ok(());
        }
        self.screen_copy_name(n)
    }
    /// Only [`Input::declaration_name`] makes names with the reserved component [`COPY`]: a copy minted in the current
    /// view, or an installed copy that the view resolves a display name to, which the declaration then redeclares.
    /// An unknown handle is left to the declaration's own validation.
    pub(crate) fn screen_copy_name(&self, n: Name) -> Result<()> {
        if self.env.name_keys().try_get(n as usize).is_none() {
            return Ok(());
        }
        if has_copy_component(&self.env, n) && !self.views.minted.contains_key(&n) && !self.views.copy_of.contains_key(&n) {
            return Err(format!("invalid declaration '{}', it uses the reserved component '{COPY}'", self.env.names()[n as usize]).into());
        }
        Ok(())
    }
    pub(crate) fn screen_copy_names(&self, names: &[Name]) -> Result<()> {
        let mut i = 0;
        while i < names.len() {
            self.screen_copy_name(names[i])?;
            i += 1;
        }
        Ok(())
    }
    pub(crate) fn in_module(&self) -> bool {
        self.views.current.is_some()
    }
    pub(super) fn native_module_name(&self, module: u32) -> Option<&str> {
        self.views.native_modules.get(&module).map(Arc::as_ref)
    }
    pub(super) fn native_module_index(&self, name: &str) -> Option<u32> {
        self.views.native_indices.get(name).copied()
    }
    pub(super) fn artifact_imports(&self, module: u32, dependency: u32) -> bool {
        let Some(&module) = self.views.modules.get(&module) else { return false };
        let Some(&dependency) = self.views.modules.get(&dependency) else { return false };
        module != dependency && self.views.includes(module, dependency)
    }
    pub(super) fn has_unowned_declarations(&self) -> bool {
        self.env.decls().len() != self.views.owners.len()
    }
    pub(super) fn current_module_is(&self, module: u32) -> bool {
        self.views.current.is_some_and(|ordinal| self.views.modules.get(&module) == Some(&ordinal))
    }
    pub(super) fn committed_display_name(&self, name: Name) -> Name {
        self.views.copy_of.get(&name).copied().unwrap_or(name)
    }
    pub(super) fn artifact_has_copy_component(&self, name: Name) -> bool {
        has_copy_component(&self.env, name)
    }
    /// The installed quotient primitive of kind `kind`, display name `display`, whose `Quot` is `quot`
    /// ([`crate::quotient::family`]): the declaration at `display` or one of its copies.
    pub(crate) fn quotient_member(&self, quot: Name, kind: &str, display: Name) -> Option<Name> {
        match self.views.copies.get(&display) {
            Some(copies) => self.quotient_member_among(copies.as_slice(), quot, kind),
            None => self.quotient_member_among(&[display], quot, kind),
        }
    }
    /// The quotient primitive of kind `kind` among the declarations `candidates` whose `Quot` is `quot`.
    fn quotient_member_among(&self, candidates: &[Name], quot: Name, kind: &str) -> Option<Name> {
        let mut i = 0;
        while i < candidates.len() {
            if let Some(d) = self.env.decls().get(&candidates[i])
                && matches!(&d.kind, Kind::Quot(k) if k == kind)
                && crate::quotient::family(self, d) == Some(quot)
            {
                return Some(candidates[i]);
            }
            i += 1;
        }
        None
    }
    /// The quotient-member rule for a quotient primitive of kind `kind` other than `type`, display name `display`,
    /// about to be installed in the current module over `Quot` declaration `quot`: a `Quot` has at most one primitive
    /// of each kind, declared in the module that declared the `Quot`, or outside any module for a `Quot` outside any
    /// module.
    pub(crate) fn check_quotient_member(&self, quot: Name, kind: &str, display: Name) -> Result<()> {
        if self.views.owners.owner(quot) != self.views.current {
            return Err("quotient primitive outside the module of its Quot".into());
        }
        if self.quotient_member(quot, kind, display).is_some() {
            return Err("second quotient primitive of its kind for one Quot".into());
        }
        Ok(())
    }
    /// The quotient-member rule over every installed quotient primitive, for an input entered from an image: each
    /// primitive other than a `Quot` names one `Quot`, is the only one of its kind for that `Quot`, and has its owner.
    pub(crate) fn check_quotient_members(&self) -> Result<()> {
        for (kind, text) in [("ctor", "Quot.mk"), ("lift", "Quot.lift"), ("ind", "Quot.ind")] {
            let Some(&display) = self.env.name_map().get(text) else { continue };
            match self.views.copies.get(&display) {
                Some(copies) => self.check_quotient_bucket(copies.as_slice(), kind)?,
                None => self.check_quotient_bucket(&[display], kind)?,
            }
        }
        Ok(())
    }
    /// [`Input::check_quotient_members`] for the primitives of kind `kind` among the declarations `candidates`, those
    /// of one display name.
    fn check_quotient_bucket(&self, candidates: &[Name], kind: &str) -> Result<()> {
        let mut families: Vec<Name> = Vec::new();
        let mut i = 0;
        while i < candidates.len() {
            if let Some(d) = self.env.decls().get(&candidates[i])
                && matches!(&d.kind, Kind::Quot(k) if k == kind)
            {
                let quot = crate::quotient::family(self, d).ok_or("quotient primitive names no single Quot")?;
                if self.views.owners.owner(candidates[i]) != self.views.owners.owner(quot) {
                    return Err("quotient primitive outside the module of its Quot".into());
                }
                if families.contains(&quot) {
                    return Err("second quotient primitive of its kind for one Quot".into());
                }
                families.push(quot);
            }
            i += 1;
        }
        Ok(())
    }
    pub(super) fn register_artifact_declaration(&mut self, name: Name, display: Name) {
        if self.views.register(name, display, &self.env) {
            self.refresh_context(false);
        }
    }
    /// Resolve an already elaborated declaration identity in the current view.
    pub(crate) fn get_dependency(&self, name: Name) -> Result<&Decl> {
        self.check_dependency_visibility(name)?;
        self.env.get(name)
    }
    pub(crate) fn check_dependency_visibility(&self, name: Name) -> Result<()> {
        if !self.views.visible(name) {
            return Err(self.env.unknown_constant(name));
        }
        Ok(())
    }
    /// Record the declarations `names`, just installed in the current module, with the recursors generated for
    /// the inductive `types` among them (`T.rec`, and the nested `T.rec_i` of the first).
    pub(crate) fn register_installed(&mut self, names: &[Name], types: &[Name]) {
        let mut installed = names.to_vec();
        let mut i = 0;
        while i < types.len() {
            installed.push(self.env.str_name(types[i], "rec"));
            i += 1;
        }
        if let Some(&first) = types.first() {
            let Ok(Decl { kind: Kind::Inductive { nested, .. }, .. }) = self.env.get(first) else {
                unreachable!("the accepted package installed its first inductive")
            };
            let nested = *nested;
            let mut k = 0;
            while k < nested {
                k += 1;
                let mut suffix = String::from("rec_");
                crate::env::push_decimal(&mut suffix, k as u64);
                installed.push(self.env.str_name(first, &suffix));
            }
        }
        let mut changed = false;
        let mut i = 0;
        while i < installed.len() {
            let n = installed[i];
            i += 1;
            let display = self.display_name(n);
            changed |= self.views.register(n, display, &self.env);
        }
        if changed {
            self.refresh_context(false);
        }
        if self.views.current.is_some_and(|module| self.views.identities[module as usize].is_some()) {
            self.views.installed_blocks.push(installed);
        }
    }
}

#[cfg(test)]
include!("../../tests/unit/parse/views.rs");
