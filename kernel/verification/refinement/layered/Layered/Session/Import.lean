import Layered.Nbe.Physical.InvBatchC1
import Layered.Terms.AbstractRange
import Layered.Check.GenerateInner
import Layered.Check.TermsPrivExt

/-!
# Diagnostic importer state and `Vec.push` value lemma
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- The state maintained by the diagnostic importer in its target terms. -/
structure ImportTermsOK (terms : term.Terms) : Prop where
  store : StoreOK terms.u.levels terms.scope
  levels : LevelArenaWF terms.u.levels
  inst : InstOK terms

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = Result.ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

end Layered.Session
