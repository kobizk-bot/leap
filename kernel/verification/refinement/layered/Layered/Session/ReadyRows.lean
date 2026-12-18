import Layered.Session.DeclsCut
import Layered.Session.Transactions
import Layered.Check.HolderTransport
import Layered.Check.NestedRestore

/-!
# Rows, arenas and holder transport across agreeing environments
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Terms

namespace Layered.Session

/-! ### Cells and environments that agree -/

theorem rowsKept_of_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) : RowsKept ev ev' :=
  fun m d hd => ⟨d, by rw [lookupDeclInMap_agree hE]; exact hd, RowKept.refl d⟩

theorem arenaExtends_of_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (wa : ArenaWF a)
    (wb : ArenaWF b) (h : arenaVals a = arenaVals b) : ArenaExtends a b := fun i x hx => by
  rw [arenaCell_eq_vals wb, ← h, ← arenaCell_eq_vals wa]
  exact hx

/-- A holder at terms whose cells another's extend and at an environment another agrees with is a holder there. -/
theorem HolderOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {key : nbe.Known} {vs : NativeVerdicts}
    (h : HolderOK t ev key vs) (hN : TermArenasExtend t.scope t'.scope)
    (hL : ArenaExtends t.u.levels t'.u.levels) (hE : EnvAgrees ev' ev) (wNm : ArenaWF ev.names)
    (wNm' : ArenaWF ev'.names) (wK : ArenaWF ev.name_keys) (wK' : ArenaWF ev'.name_keys) :
    HolderOK t' ev' key vs :=
  HolderOK.grow h hN hL (IndexExtends.of_extends (arenaExtends_of_vals wK wK' hE.2.2.2.2.2.2.2.symm))
    (IndexExtends.of_extends (arenaExtends_of_vals wNm wNm' hE.2.2.2.2.2.2.1.symm)) (rowsKept_of_agree hE)

end Layered.Session
