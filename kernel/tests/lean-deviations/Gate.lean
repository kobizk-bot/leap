/- The gate of Lean 4.35's `tests/elab/kernel_is_prop_issue.lean`, which Lean's kernel accepts and leap-kernel rejects (`Issue.gateT`). The elaborator abstracts the major premises of `gateB` and `gateC` into theorems; `GateP` and `GateQ` convert only by unfolding the theorem `Issue.gateB._proof_1` to `Acc.intro …` for iota, and theorems are opaque to reduction in leap-kernel. -/
import Lean
set_option maxHeartbeats 20000
open Lean

namespace Issue
def gateStep (x : Bool) (n : Nat) (ih : (m : Nat) → m < n → Bool) : Bool :=
  match n with
  | 0 => x
  | k + 1 => ih k (Nat.lt_succ_self k)
def gateRun (x : Bool) (n : Nat) (h : Acc (· < ·) n) : Bool :=
  Acc.rec (fun m _ => gateStep x m) h
opaque gateSeed : Acc (· < ·) 1 := Nat.lt_wfRel.wf.apply 1
def gateA := gateRun false 1 gateSeed
def gateB := gateRun false 1 (Acc.intro 1 fun _ => Acc.inv gateSeed)
def gateC := gateRun false 0 (Acc.inv gateSeed (Nat.lt_succ_self 0))
theorem gateRun_eq (x : Bool) (n : Nat) (h : Acc (· < ·) n) : gateRun x n h = x := by
  induction h with
  | intro n smaller ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [gateRun, gateStep] using ih n (Nat.lt_succ_self n)
def GateP : Prop := gateA = gateB
def GateQ : Prop := gateA = gateC
opaque gateWitness : GateQ :=
  (gateRun_eq false _ _).trans (gateRun_eq false _ _).symm
end Issue

def gateDecl : Declaration :=
  .thmDecl { name := `Issue.gateT, levelParams := [], type := mkConst ``Issue.GateP, value := mkConst ``Issue.gateWitness, all := [`Issue.gateT] }

run_meta do
  unless (Kernel.isDefEq (← getEnv) {} (mkConst ``Issue.GateP) (mkConst ``Issue.GateQ)).toOption == some true do
    throwError "stock kernel: GateP and GateQ differ"
  addDecl gateDecl
