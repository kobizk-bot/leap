//! Command state shared by the running elaborator, editor restarts and deferred consumers.
#![forbid(unsafe_code)]

use super::{
    HeldRealization, LocalEntries, MarkedMeta, PersistentMap, PersistentSet, Realization,
    RealizationOwner, Scope, command, method_specs, predef, syntax_cmds,
};
use crate::{name::Name, shared::Shared, syntax::Syntax};

/// The lexical scope and declaration metadata left by a command. All growing collections
/// are persistent or copy-on-write. A reader keeps this value as long as it needs the
/// command's view, independently of term backtracking and of later command results.
///
/// A linter's input also carries the task-local quotation context, messages and frozen
/// Lean environment. An editor restart has its own parser and kernel checkpoints.
#[derive(Clone, Default)]
pub struct CommandState {
    roots: CommandRoots,
    pub(super) realized_by: Realizations,
}

impl std::ops::Deref for CommandState {
    type Target = CommandRoots;
    fn deref(&self) -> &Self::Target { &self.roots }
}

impl std::ops::DerefMut for CommandState {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.roots }
}

/// The roots a reader can use without entering the command's runtime.
#[derive(Clone, Default)]
pub struct CommandRoots {
    pub(super) definitions: DefinitionMetadata,
    pub scope: Shared<Scope>,
    /// The enclosing scopes, outermost first.
    pub scopes: Shared<Vec<command::OuterScope>>,
    /// The namespaces this file's `namespace` and `section` commands registered.
    pub file_namespaces: PersistentSet<Name>,
    /// The number of top-level commands of the file entered so far (the end of input counts as one).
    pub top_level_commands: usize,
    /// Where each declaration the module added was added (`addDecl`'s reference), for the kernel's later refusal.
    pub(super) decl_refs: PersistentMap<Name, Syntax>,
    /// The declarations added while elaboration errors were suppressed (after a parse error), whose kernel refusal
    /// Lean's `addDecl` logs into the suppressed log.
    pub(super) suppressed_decls: PersistentSet<Name>,
    /// The options each of the module's declarations was made under, native and Lean's: its realizations run under
    /// them, as Lean's realization context keeps the options `enableRealizationsForConst` saw.
    pub(super) declaration_options: PersistentMap<Name, (crate::meta::Opts, super::lean_meta::ScopeOptions)>,
    /// The declarations the command gave `@[extern]` (Lean's `isExtern`).
    pub extern_decls: PersistentSet<Name>,
    /// The module's declarations marked `meta` (Lean's `markMeta`).
    pub marked_meta: MarkedMeta,
    /// The equation theorems registered for their definitions by `getEqnsFor?` in the module's environment, each
    /// with its definition (Lean's `eqnsExt` `mapInv`, not exported).
    pub(super) eqn_thm_owner: PersistentMap<Name, Name>,
    /// The module's realizations made on an asynchronous proof's branch only: a later declaration's branch lacks them,
    /// and its `realizeConst` realizes them again.
    pub(super) async_realized: PersistentSet<Name>,
    /// Realizations an asynchronous proof made that stay on its branch (not reserved names): the module's
    /// environment does not contain them, so map-declaration extensions export no entry of theirs.
    pub(super) branch_only_realized: PersistentSet<Name>,
    /// The module's private realizations the public view finds through `allRealizations` only: `addDecl` leaves
    /// them out of the public `asyncConstsMap` collection.
    pub(super) private_realizations: PersistentSet<Name>,
    /// The realizations a restore of the environment took back and no request realized again since: the restored
    /// environment lacks them, so the next request realizes them again (Lean's realization context hands back their
    /// constants and the environment takes them anew).
    pub(super) dropped_realized: PersistentSet<Name>,
    /// The constants each theorem elaborated on a branch of its own added there, in the order the module has them,
    /// itself among them: the theorem's nested constants in Lean's `Environment.asyncConstsMap`.
    pub proof_branches: PersistentMap<Name, std::sync::Arc<[Name]>>,
    /// The constants of `realized_by`: the module's, whichever Lean environment branch realized them, as Lean
    /// memoizes a realization for every branch.
    pub(super) realized_consts: PersistentSet<Name>,
    pub(super) realization_env_len: PersistentMap<Name, usize>,
    pub(super) realization_owners_generation: u64,
    /// The `extraModUses` entries only asynchronous proofs recorded, with the declarations whose proofs did: the
    /// extension's local state of the main branch, and of every other proof branch, does not have them, though the
    /// module exports them (`asyncMode := .sync`).
    pub(super) proof_mod_uses: PersistentMap<(Name, bool, bool), smallvec::SmallVec<[Name; 1]>>,
    /// Matcher and auxiliary lemma limits at the point a declaration enables realizations.
    pub(super) realization_offsets: PersistentMap<Name, (usize, usize)>,
    /// The module's global and scoped (with their namespace) native macros, by declaration order.
    pub(super) module_macros: LocalEntries<(u64, Option<Name>, std::sync::Arc<syntax_cmds::native_macro::NativeMacro>)>,
    /// The declaration order of the module's native macros.
    pub(super) macro_seq: u64,
    /// The constants `addAndCompileUnsafe` added (`_unsafe_rec` cliques and `unsafe` definitions), which have no
    /// realization context.
    pub(super) unsafe_cliques: PersistentSet<Name>,
    pub(super) equation_views: predef::EquationViews,
    /// The module's constants with a realization context (`enableRealizationsForConst`), from where Lean's elaborators
    /// and Lean code give them one, each with its place in the order they got one: only these, and imported constants,
    /// have constants realized for them.
    pub(super) realizations_enabled: PersistentMap<Name, usize>,
    /// The module's entries of the realizations its environment does not hold: made on a branch Lean code left, they
    /// stay memoized and return to the module when a request replays them into its environment.
    pub(super) held_realizations: PersistentMap<Name, HeldRealization>,
    /// The constant each realized constant was realized for (`realizeConst`'s `forConst`), and the realized constants
    /// of each: a realization lives in the context of its constant, and leaves with it.
    pub(super) realized_for: PersistentMap<Name, Vec<(Option<usize>, RealizationOwner)>>,
    pub(super) realizations_of: PersistentMap<Name, Vec<Name>>,
}

/// Metadata attached to constants in the environment. A file starts with the
/// definitions of its dependencies, including those installed from checkpoints.
#[derive(Clone, Default)]
pub(super) struct DefinitionMetadata {
    /// Lean's `defHeightOverrideExt`: the heights `getMaxHeight` takes for the structural `_f` helpers, abbreviations.
    pub(super) height_overrides: PersistentMap<Name, u32>,
    /// Structural and well-founded recursion metadata (`Structural.eqnInfoExt`
    /// and `WF.eqnInfoExt`) of the environment, indexed by each function of a
    /// clique. Import and checkpoint loading install these before the file starts.
    pub(super) rec_eqn_infos: PersistentMap<Name, std::sync::Arc<predef::fun_ind::RecEqnInfo>>,
    /// The fixpoint information of the functions defined by `partial_fixpoint` and its lattice variants
    /// (`PartialFixpoint.eqnInfoExt`).
    pub(super) pf_eqn_infos: PersistentMap<Name, std::sync::Arc<predef::partial_fixpoint::EqnInfo>>,
    /// The argument correspondences of native functional principles.
    pub(super) fun_ind_infos: PersistentMap<Name, predef::fun_ind::FunIndInfo>,
    /// The instances of the run with `@[method_specs]`.
    pub(super) method_specs: PersistentMap<Name, method_specs::MethodSpecsAttr>,
}

/// Lean replays a realization's snapshot task with its constants. The entries are
/// immutable native data. A task may contain a callback into its originating
/// runtime, so the two roots are updated together and projected only as a unit.
#[derive(Clone, Default)]
pub(super) struct Realizations {
    entries: PersistentMap<Name, Realization>,
    tasks: PersistentMap<Name, lean_rt::obj::Obj>,
}

impl std::ops::Deref for Realizations {
    type Target = PersistentMap<Name, Realization>;
    fn deref(&self) -> &Self::Target { &self.entries }
}

impl Realizations {
    pub(super) fn insert(&mut self, n: Name, value: Realization, task: Option<lean_rt::obj::Obj>) {
        self.entries.insert(n, value);
        if let Some(task) = task {
            self.tasks.insert(n, task);
        } else {
            self.tasks.remove(&n);
        }
    }

    pub(super) fn snapshot(&self, n: &Name) -> Option<lean_rt::obj::Obj> {
        self.tasks.get(n).cloned()
    }

    pub(super) fn remove(&mut self, n: &Name) {
        self.entries.remove(n);
        self.tasks.remove(n);
    }

    pub(super) fn forget_containing(&mut self, left: &[Name]) {
        self.entries.retain(|_, r| !r.consts.iter().any(|m| left.contains(m)));
        self.tasks.retain(|n, _| self.entries.contains_key(n));
    }
}

pub(super) struct PublishedCommand {
    roots: CommandRoots,
    entries: PersistentMap<Name, Realization>,
}

impl PublishedCommand {
    pub(super) fn into_local(self) -> CommandState {
        CommandState {
            roots: self.roots,
            realized_by: Realizations { entries: self.entries, tasks: Default::default() },
        }
    }
}

impl CommandState {
    /// A snapshot task has to be replayed by the runtime that created it.
    pub(super) fn publish(&self) -> Option<PublishedCommand> {
        self.realized_by.tasks.is_empty().then(|| PublishedCommand {
            roots: self.roots.clone(),
            entries: self.realized_by.entries.clone(),
        })
    }

    /// Start a fresh file in the same engine. Cache generations belong to the engine,
    /// so two files must not reuse a realization cache generation.
    pub(super) fn begin_file(&mut self, red: &crate::info::Reducibility) {
        let mut next = Self::default();
        next.definitions = std::mem::take(&mut self.definitions);
        next.equation_views.new_file(red);
        self.install(next);
    }

    /// Resume editing from this boundary. Invalidate caches filled on the discarded suffix,
    /// even when the next command repeats the same changes to realization owners.
    pub(super) fn resume(&mut self, saved: &Self) {
        self.install(saved.clone());
    }

    fn install(&mut self, mut next: Self) {
        next.realization_owners_generation = self.realization_owners_generation.max(next.realization_owners_generation) + 1;
        *self = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{elab::Elab, env::{Env, Store}, meta::Meta, syntax::{Info, Node}};

    #[test]
    fn publishing_a_command_preserves_the_whole_realization_result() {
        let mut st = Store::empty();
        let name = st.names.of("a");
        let nested = st.names.of("a.nested");
        let memo = || Realization { consts: vec![name, nested].into(), records: Vec::new().into() };
        let mut state = CommandState::default();
        let task = || lean_rt::obj::Obj::scalar(7);
        state.realized_by.insert(name, memo(), Some(task()));
        let saved = state.clone();
        assert!(state.publish().is_none());
        state.realized_by.insert(name, memo(), None);
        let reader = state.publish().unwrap();
        state.realized_by.remove(&name);
        let reader = std::thread::spawn(move || {
            assert_eq!(reader.entries[&name].consts.as_ref(), &[name, nested]);
            reader
        }).join().unwrap().into_local();
        assert!(reader.realized_by.snapshot(&name).is_none());
        state.resume(&saved);
        assert_eq!(state.realized_by.snapshot(&name).unwrap().borrow().addr(), task().borrow().addr());
        state.realized_by.forget_containing(&[nested]);
        assert!(state.publish().unwrap().entries.is_empty());
        state.resume(&saved);
        state.realized_by.remove(&name);
        assert!(state.publish().unwrap().entries.is_empty());
    }

    #[test]
    fn readers_keep_their_lexical_scope_and_declaration_sites() {
        let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let outer = elab.m.st.names.of("Outer");
        let inner = elab.m.st.names.of("Inner");
        let decl = elab.m.st.names.of("first");
        let site = |pos| Syntax::with_info(Node::Atom("first".into()), Info::Synth { pos, end: pos + 5, canonical: true });
        let live = &mut elab.command;
        live.scope.ns = outer;
        let saved = live.scope.clone();
        live.scopes.push(command::OuterScope { id: 1, header: inner, saved });
        live.scope.ns = inner;
        live.decl_refs.insert(decl, site(12));
        live.marked_meta.insert(decl);
        live.definitions.height_overrides.insert(decl, 3);
        live.realizations_enabled.insert(decl, 0);
        live.realization_offsets.insert(decl, (1, 2));
        live.top_level_commands = 2;
        let lint = live.clone();
        let restart = elab.save_command_snapshot();
        let live = &mut elab.command;
        assert!(Shared::ptr_eq(&lint.scope, &live.scope));
        assert!(Shared::ptr_eq(&lint.scopes, &live.scopes));
        assert!(lint.decl_refs.ptr_eq(&live.decl_refs));

        live.scope.ns = outer;
        live.scopes[0].saved.ns = Name::ANON;
        live.decl_refs.insert(decl, site(41));
        live.suppressed_decls.insert(decl);
        live.marked_meta.truncate(0);
        live.proof_branches.insert(decl, vec![decl].into());
        live.definitions.height_overrides.insert(decl, 4);
        live.realizations_enabled.clear();
        live.top_level_commands += 1;
        live.realization_owners_generation = 11;
        assert_eq!(lint.scope.ns, inner);
        assert_eq!(lint.scopes[0].saved.ns, outer);
        assert_eq!(lint.decl_refs[&decl].head_pos(), Some(12));
        assert!(!lint.suppressed_decls.contains(&decl));
        assert!(lint.marked_meta.contains(&decl));
        assert!(lint.proof_branches.is_empty());

        live.realization_offsets.insert(inner, (7, 9));
        live.proof_mod_uses.entry((outer, false, false)).or_default().push(inner);
        elab.unlinted_realizations.insert(inner);
        elab.realizations_off.insert(inner, vec![inner].into());
        elab.realized_undo.push(crate::elab::RealizationUndo {
            name: inner, branch: false, asynchronous: true, proof_only: false, export: None,
        });
        elab.restore_command_snapshot(&restart);
        let resumed = &elab.command;
        assert_eq!(resumed.top_level_commands, 2);
        assert_eq!(resumed.scope.ns, inner);
        assert_eq!(resumed.scopes[0].saved.ns, outer);
        assert!(resumed.decl_refs.ptr_eq(&lint.decl_refs));
        assert!(resumed.marked_meta.contains(&decl));
        assert_eq!(resumed.definitions.height_overrides[&decl], 3);
        assert!(resumed.realizations_enabled.ptr_eq(&lint.realizations_enabled));
        assert_eq!(resumed.realization_offsets[&decl], (1, 2));
        assert!(!resumed.realization_offsets.contains_key(&inner));
        assert!(resumed.proof_mod_uses.is_empty());
        assert!(elab.unlinted_realizations.is_empty());
        assert!(elab.realizations_off.is_empty());
        assert!(resumed.proof_branches.is_empty());
        assert!(!resumed.async_realized.contains(&inner));
        assert!(!resumed.dropped_realized.contains(&inner));
        assert!(resumed.realization_owners_generation > 11);
        assert!(Shared::ptr_eq(&resumed.scope, &lint.scope));
        let generation = resumed.realization_owners_generation;
        elab.new_file(outer, true);
        assert!(elab.command.realization_owners_generation > generation);
        assert!(elab.command.decl_refs.is_empty());
        assert!(elab.command.realizations_enabled.is_empty());
        assert!(elab.command.definitions.height_overrides.ptr_eq(&lint.definitions.height_overrides));
        assert_eq!(elab.command.definitions.height_overrides[&decl], 3);
        assert_eq!(lint.definitions.height_overrides[&decl], 3);
    }
}
