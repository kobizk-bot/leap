module

public meta import Lean.Elab.Command
public meta import Lean.Meta.CongrTheorems

/-! A realization is one unit of constants, records and output, memoized for the module: a request on a branch that
lacks it replays it. -/

open Lean Meta

/-! `#check` leaves the environment its realizations went into: the congruence theorem is held with its
`congrKindsExt` entry, which a later request finds with it, after a command that read the extension without it. -/

#check Vector.extract.hcongr_5

run_meta do
  let some _ ← mkCongrSimpForConst? ``Vector.extract [0] | failure

run_meta do
  let some thm ← mkHCongrWithArityForConst? ``Vector.extract [0] 5 | failure
  guard (thm.argKinds.size == 5)

/-! The unfolding lemma and the `eq_def` it is proved from are held together: the module's kernel check sees neither
without the other, and a later request replays both. -/

def realizationReplayMap (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: realizationReplayMap f xs

#check realizationReplayMap.eq_unfold

theorem realizationReplayMapNil (f : Nat → Nat) : realizationReplayMap f [] = [] :=
  congrFun (congrFun realizationReplayMap.eq_unfold f) []
