module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Eqns

@[expose] public section

/-! A natively realized equation lemma is visible to Lean code's lookups exactly where Lean's `realizeConst` makes it
visible: not after the command that realized it left its environment (`#check`), and in the caller's environment, and
the commands after it, once Lean code asks for it. -/

def realizationVisibilityG (x : Option Nat) (h : x ≠ none) : Nat :=
  match x with
  | none => by contradiction
  | some a => a

def realizationVisibilityK (x : Option Nat) (h : x ≠ none) : Nat :=
  match x with
  | none => by contradiction
  | some a => a

#check realizationVisibilityG.eq_2
#check realizationVisibilityK.eq_2

open Lean Meta in
run_meta do
  guard !((← getEnv).contains `realizationVisibilityG.eq_2)
  guard ((← getEnv).find? `realizationVisibilityG.eq_2).isNone
  withoutModifyingEnv do
    let some _ ← getEqnsFor? `realizationVisibilityG | failure
    guard (backwardDefeqAttr.hasTag (← getEnv) `realizationVisibilityG.eq_1)
  guard !((← getEnv).contains `realizationVisibilityG.eq_2)
  guard !((← getEnv).contains `realizationVisibilityK.eq_2)
  let some eqs ← getEqnsFor? `realizationVisibilityK | failure
  guard (eqs.size == 2)
  for n in eqs do
    guard ((← getEnv).contains n)
    guard ((← getEnv).find? n).isSome
  guard (backwardDefeqAttr.hasTag (← getEnv) `realizationVisibilityK.eq_1)

open Lean Meta in
run_meta do
  guard ((← getEnv).contains `realizationVisibilityK.eq_2)
  guard ((← getEnv).find? `realizationVisibilityK.eq_1).isSome
  guard (backwardDefeqAttr.hasTag (← getEnv) `realizationVisibilityK.eq_1)
