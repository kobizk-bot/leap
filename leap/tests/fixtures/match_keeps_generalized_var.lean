/-! `match`'s `withToClear` keeps a generalized variable the alternative's type may depend on: with the match's type a
metavariable, the alternative's is a fresh one whose context has the variable, so the hole sees the original `hi`. -/

/--
trace: i : Nat
xs : Array Nat
hi✝ : i < xs.size
x✝ : Nat
hi : x✝ < xs.size
⊢ i < xs.size
-/
#guard_msgs in
example (i : Nat) (xs : Array Nat) (hi : i < xs.size) :=
  match i with
  | 0 => x
  | _ => xs[i]'?_
where x := 13
finally all_goals trace_state
        all_goals assumption
