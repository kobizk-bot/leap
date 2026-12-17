import Layered.Check.CheckBlock
import SessionTheory.ListLemmas
import Layered.Check.MetaStore
import Layered.Check.AddTyped
import Layered.Check.DeclareFrames
import Layered.Check.MemberFlags
import Layered.Check.BlockDecls
import Layered.Check.BlockSpell
import Layered.Check.MutualDecls

/-! Row and metadata facts for flat inductive blocks. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The rows a block leaves: every earlier row stays, and every new row has one of the names `fresh`. -/
def BlockRows (rows R : U32 → Option env.Decl) (fresh : List U32) : Prop :=
  (∀ n d, rows n = some d → R n = some d) ∧ ∀ n d, R n = some d → rows n = none → n ∈ fresh

/-- A closed term of a store lies in every store extending it. -/
theorem TermClosed.lt {t t' : term.Terms} {e : U32} (h : TermClosed t e)
    (hx : TermArenasExtend t.scope t'.scope) (hw : TermStoreWF t'.scope) :
    e.val < termLen t'.scope := by
  obtain ⟨raw, hr, -⟩ := h
  obtain ⟨x, hx0, -⟩ := rawDenotes_children hr
  exact termCell_some_lt hw.packed (hx.cells _ _ hx0)

/-- A verdict map whose positive entries come from a store or from the base verdicts, each under its own key
(`VerdictsFrom`), has receipts wherever both sources have them, over grown terms and an environment that keeps
every row. -/
theorem HolderOK.of_provenance {t t' : term.Terms} {ev ev' : env.Environment} {s s' : nbe.Store}
    {base : nbe.Known × NativeVerdicts}
    (hs : HolderOK t ev s.verdict_known s.native) (hb : HolderOK t ev base.1 base.2) (hprov : VerdictsFrom s' s base)
    (hxN : TermArenasExtend t.scope t'.scope) (hxL : ArenaExtends t.u.levels t'.u.levels)
    (hkeys : IndexExtends ev.name_keys ev'.name_keys) (hnames : IndexExtends ev.names ev'.names)
    (hrows : RowsKept ev ev') : HolderOK t' ev' s'.verdict_known s'.native := by
  intro ctx heads m hm
  rcases hprov m hm with ⟨hm0, hk⟩ | ⟨hm0, hk⟩
  · exact HolderOK.grow hs hxN hxL hkeys hnames hrows ctx (hk ▸ heads) m hm0
  · exact HolderOK.grow hb hxN hxL hkeys hnames hrows ctx (hk ▸ heads) m hm0

/-- In well-formed arenas, index lookups that carry over carry every cell over. -/
theorem ArenaExtends.of_index {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (ha : ArenaWF a)
    (h : IndexExtends a b) : ArenaExtends a b := by
  intro i x hx
  have hmax : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
    have : 0 < 2 ^ System.Platform.numBits := by positivity
    omega
  have hi : i < 2 ^ UScalarTy.Usize.numBits := by
    have := (ha.some_lt hx).trans_le ha.bounded
    omega
  have hc : arenaCell a (UScalar.ofNatCore i hi : Usize).val = some x := by
    rw [UScalar.ofNatCore_val_eq]; exact hx
  have hb' := Leap.EndStatement.arenaCell_of_index (h _ _ (arena_index_of_cell hc))
  rwa [UScalar.ofNatCore_val_eq] at hb'

/-- Every type has a row among the inductive rows `generate_inner` folds. -/
theorem indRows_present {np : Usize} {recursive : Bool} {names : Slice U32} {res : U32}
    {inds : List inductive.Ind} {ils : List U32} {ds : List env.Decl}
    (hds : List.Forall₂ (IndRow np recursive names res) (inds.zip ils) ds) (hlen : ils.length = inds.length)
    (R : U32 → Option env.Decl) :
    ∀ i ∈ inds, ∃ d, ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R
      i.d.name = some d := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  have hik : (inds[j], ils[j]'(by omega)) ∈ inds.zip ils := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [List.length_zip, hlen, hj], by simp⟩
  obtain ⟨d, hd, nv, ident, -, rfl⟩ := List.Forall₂.mem_left hds hik
  exact foldl_update_member (·.name) (fun x => x) ds R _ hd

end Layered.Check
