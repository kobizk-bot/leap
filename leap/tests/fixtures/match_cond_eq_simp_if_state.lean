module
public meta import Lean.Meta.Basic
public section

/-! Match conditional-equation `simpIfTarget` state restore and `postDefault` re-visitation:
1. When `proveCondEqThm`'s `simpIfTarget` leaves the goal unchanged (`mvarId' == mvarId`), stock throws
   `"simpIf failed"` inside `<|>` and rolls back all environment realizations made during that pass
   (`depFn.congr_simp` must not persist).
2. When `splitIfTarget?`'s `simpIfTarget` reduces a conditional (`UnfoldPre::Conditionals`), stock's
   `postDefault` returns `.continue` rather than `.done`, so `!singlePass` re-visits the rewritten
   expression in one pass — both simplifying nested conditionals exposed by the first reduction (under
   `backward.split false` as well as in `proveCondEqThm`) and realizing `Eq.ndrec.congr_simp`. -/

def depFn (n : Nat) (h : n = n) : Nat :=
  let _ := h
  n

def matchEq (n : Nat) (h : n = n) : (k : Nat) → (s : String) → depFn n h = k → Nat
  | 100, _, _ => 1
  | _, "x", rfl => 2
  | _, _, rfl => 3

def use_split (n : Nat) (h : n = n) (k : Nat) (s : String) (hk : depFn n h = k) :
    PLift (matchEq n h k s hk ≤ 3) := ⟨by
  unfold matchEq
  split <;> decide⟩

open Lean in
/-- info: depFn=false Eq.ndrec=true -/
#guard_msgs in
run_meta do
  let env ← getEnv
  logInfo m!"depFn={env.contains `depFn.congr_simp} Eq.ndrec={env.contains `Eq.ndrec.congr_simp}"

set_option backward.split false in
theorem nested_if_single_split (p : Prop) [Decidable p] (a b c : Nat) :
    (if p then (if p then a else b) else c) = (if p then a else c) := by
  split
  · next _ =>
    guard_target = a = a
    rfl
  · rfl
