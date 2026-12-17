module

public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Command

open Lean Meta Elab Tactic

/-! `#check` elaborates its term in an environment it goes back from: the records of the matchers its `match`es make
leave the module's record log after Lean code took up the log in the simp set's state. The simp lemma declared
afterwards is in the state Lean code reads next, though the log's positions shifted when the matchers' records left. -/

@[simp] theorem first_simp_lemma : (0 : Nat) + 0 = 0 := rfl

#check (show ∀ (b : Bool) (n : Nat) (o : Option Nat) (l : List Nat),
    0 < (match b with | false => (1 : Nat) | true => 2) + (match n with | 0 => 1 | _ + 1 => 2)
      + (match o with | none => 1 | some _ => 2) + (match l with | [] => 1 | _ :: _ => 2) + 1 by
  run_tac do discard <| getSimpTheorems
  intro b n o l; exact Nat.zero_lt_succ _)

@[simp] theorem later_simp_lemma : (1 : Nat) * 1 = 1 := rfl

/-- info: true -/
#guard_msgs in
run_meta do logInfo m!"{(← getSimpTheorems).isLemma (.decl ``later_simp_lemma)}"
