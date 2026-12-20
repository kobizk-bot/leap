//! Command state shared by the running elaborator, editor restarts and deferred consumers.
#![forbid(unsafe_code)]

use super::{
    HeldRealization, LocalEntries, MarkedMeta, PersistentMap, PersistentSet, Realization,
    RealizationOwner, Scope, command, method_specs, predef, syntax_cmds,
};
use crate::{name::Name, shared::Shared, syntax::Syntax};

type ModUse = (Name, bool, bool);
/// Each extra module use in the current command and the proof that recorded it, or `None` on the main branch.
pub(super) type PendingModUses = Option<LocalEntries<(ModUse, Option<Name>)>>;

/// The lexical scope and declaration metadata left by a command. All growing collections
/// are persistent or copy-on-write. A reader keeps this value as long as it needs the
/// command's view, independently of term backtracking and of later command results.
///
/// A linter's input also carries the task-local quotation context, messages and frozen
/// Lean environment. An editor restart has its own parser and kernel checkpoints.
#[derive(Clone, Default)]
pub struct CommandState {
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
    /// What each realization key made: `realizeConst`'s memoized result.
    pub(super) realized_by: PersistentMap<Name, Realization>,
    /// The constants each theorem elaborated on a branch of its own added there, in the order the module has them,
    /// itself among them: the theorem's nested constants in Lean's `Environment.asyncConstsMap`.
    pub proof_branches: PersistentMap<Name, std::rc::Rc<[Name]>>,
    /// The constants of `realized_by`: the module's, whichever Lean environment branch realized them, as Lean
    /// memoizes a realization for every branch.
    pub(super) realized_consts: PersistentSet<Name>,
    pub(super) realization_env_len: PersistentMap<Name, usize>,
    pub(super) realization_owners_generation: u64,
    /// The `extraModUses` entries only asynchronous proofs recorded, with the declarations whose proofs did: the
    /// extension's local state of the main branch, and of every other proof branch, does not have them, though the
    /// module exports them (`asyncMode := .sync`).
    proof_mod_uses: PersistentMap<ModUse, smallvec::SmallVec<[Name; 1]>>,
    /// Writes still subject to tactic backtracking and Lean environment selection.
    pub(super) pending_mod_uses: PendingModUses,
    /// Matcher and auxiliary lemma limits at the point a declaration enables realizations.
    pub(super) realization_offsets: PersistentMap<Name, (usize, usize)>,
    /// The module's global and scoped (with their namespace) native macros, by declaration order.
    pub(super) module_macros: LocalEntries<(u64, Option<Name>, std::rc::Rc<syntax_cmds::native_macro::NativeMacro>)>,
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
    pub(super) rec_eqn_infos: PersistentMap<Name, std::rc::Rc<predef::fun_ind::RecEqnInfo>>,
    /// The fixpoint information of the functions defined by `partial_fixpoint` and its lattice variants
    /// (`PartialFixpoint.eqnInfoExt`).
    pub(super) pf_eqn_infos: PersistentMap<Name, std::rc::Rc<predef::partial_fixpoint::EqnInfo>>,
    /// The argument correspondences of native functional principles.
    pub(super) fun_ind_infos: PersistentMap<Name, predef::fun_ind::FunIndInfo>,
    /// The instances of the run with `@[method_specs]`.
    pub(super) method_specs: PersistentMap<Name, method_specs::MethodSpecsAttr>,
}

impl CommandState {
    /// A checked entry is absent locally if only other proofs recorded it. A main-branch
    /// write is visible to every branch, including proofs in the same command.
    pub(super) fn other_proofs_only(&self, key: ModUse, proof: Option<Name>) -> bool {
        let mut found = false;
        if let Some(uses) = &self.pending_mod_uses {
            for &(entry, owner) in uses.iter() {
                if entry != key { continue; }
                if owner.is_none() || owner == proof { return false; }
                found = true;
            }
        }
        match self.proof_mod_uses.get(&key) {
            Some(owners) => !proof.is_some_and(|p| owners.contains(&p)),
            None => found,
        }
    }

    /// Commit only the environment selected at the end of the command.
    pub(super) fn settle_mod_uses(&mut self) {
        let Some(uses) = self.pending_mod_uses.take() else { return };
        for &(key, proof) in uses.iter() {
            if let Some(name) = proof {
                let owners = self.proof_mod_uses.entry(key).or_default();
                if !owners.contains(&name) { owners.push(name); }
            } else {
                self.proof_mod_uses.remove(&key);
            }
        }
    }

    /// Start a fresh file in the same engine. Cache generations belong to the engine,
    /// so two files must not reuse a realization cache generation.
    pub(super) fn begin_file(&mut self, red: &crate::info::Reducibility) {
        let mut next = Self {
            definitions: std::mem::take(&mut self.definitions),
            ..Self::default()
        };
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
    fn readers_keep_their_lexical_scope_and_declaration_sites() {
        let mut elab = Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()));
        let outer = elab.m.st.names.of("Outer");
        let inner = elab.m.st.names.of("Inner");
        let decl = elab.m.st.names.of("first");
        let site = |pos| Syntax::with_info(Node::Atom("first".into()), Info::Synth { pos, end: pos + 5, canonical: true });
        let live = &mut elab.command;
        live.scope.ns = outer;
        live.scopes.push(command::OuterScope { id: 1, header: inner, saved: live.scope.clone() });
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
