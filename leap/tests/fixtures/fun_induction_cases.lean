/-! Regression fixture for native `fun_induction` and `fun_cases`:
- explicit arguments and bare-identifier call collection (`FunInd.collect`), including dropped-arg & alpha-equivalent deduplication
- `generalizing` clauses and automatic generalization of non-fvar and let-bound targets
- `with | ... => ...` alternatives, multi-LHS alternatives, wildcards, and pre-tactics
- `set_option tactic.fun_induction.unfolding false` vs default `true`
- `fun_cases` on definitions with branching (`if`/`match`), unfolding and non-unfolding
- imported stdlib functions (`Nat.gcd` via `fun_induction` and `fun_cases`)
- error paths (no call found, ambiguous call, wrong arity, non-function head, mutual recursion, non-definition). -/

namespace FunIndFixture

def countdown : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => countdown n (acc + 1)

def choose (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 2 else 3

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

def withDropped (p : Nat → Nat) (_unused : Nat) : Nat → Nat
  | 0 => p 0
  | n + 1 => withDropped p _unused n

/-- Explicit arguments, unfolding (default) with named alternatives. -/
theorem countdown_explicit (n acc : Nat) : countdown n acc = n + acc := by
  fun_induction countdown n acc with
  | case1 acc => simp
  | case2 n acc ih => rw [ih]; omega

/-- Bare identifier (`FunInd.collect`) finding a unique call in the goal. -/
theorem countdown_bare (n acc : Nat) : countdown n acc = n + acc := by
  fun_induction countdown with
  | case1 acc => simp
  | case2 n acc ih => rw [ih]; omega

/-- Bare identifier deduplicating calls that differ only in dropped args and alpha-equivalent binders. -/
theorem withDropped_dedup (n a b : Nat) :
    withDropped (fun x => x) a n = withDropped (fun y => y) b n := by
  set_option tactic.fun_induction.unfolding false in
  fun_induction withDropped with
  | case1 => rfl
  | case2 n ih => simp [withDropped, ih]

/-- `generalizing` clause with `fun_induction`. -/
theorem countdown_generalizing (n acc k : Nat) : countdown n acc + k = n + acc + k := by
  fun_induction countdown n acc generalizing k with
  | case1 acc => simp
  | case2 n acc ih => rw [ih]; omega

/-- Non-fvar and let-bound target generalization (`generalizeTargets`). -/
theorem countdown_non_fvar (n acc : Nat) : countdown (n + 0) acc = (n + 0) + acc := by
  fun_induction countdown (n + 0) acc with
  | case1 acc => simp
  | case2 n acc ih => rw [ih]; omega

theorem countdown_let_target (n acc : Nat) :
    let m := n
    countdown m acc = m + acc := by
  intro m
  fun_induction countdown m acc with
  | case1 acc => simp
  | case2 n acc ih => rw [ih]; omega

/-- `tactic.fun_induction.unfolding false` uses `.induct` instead of `.induct_unfolding`. -/
theorem countdown_no_unfolding (n acc : Nat) : countdown n acc = n + acc := by
  set_option tactic.fun_induction.unfolding false in
  fun_induction countdown n acc with
  | case1 acc => simp [countdown]
  | case2 n acc ih => simp [countdown, ih]; omega

/-- Multi-LHS alternatives with `fun_cases`. -/
theorem choose_pos (n : Nat) : 0 < choose n := by
  fun_cases choose n with
  | case1 | case2 => decide
  | case3 => decide

/-- Bare-identifier `fun_cases` and non-unfolding `fun_cases`. -/
theorem choose_bare (n : Nat) : choose n ≤ 3 := by
  fun_cases choose with
  | _ => decide

theorem choose_no_unfolding (n : Nat) : 0 < choose n := by
  set_option tactic.fun_induction.unfolding false in
  fun_cases choose n with
  | case1 h => simp [choose, h]
  | case2 _ h2 => simp [choose, h2]
  | case3 h1 h2 => simp [choose, h1, h2]

/-- Imported stdlib function (`Nat.gcd`) via `fun_induction` and `fun_cases`, plus pre-realized `Char.utf8Size`. -/
theorem gcd_self_eq (a b : Nat) : Nat.gcd a b = Nat.gcd a b := by
  fun_induction Nat.gcd a b <;> rfl

theorem gcd_cases (a b : Nat) : Nat.gcd a b = Nat.gcd a b := by
  fun_cases Nat.gcd a b <;> rfl

theorem char_utf8Size_pos (c : Char) : 0 < Char.utf8Size c := by
  fun_cases Char.utf8Size c <;> decide

/-- Error paths recover identically to stock under `first | ... | rfl`, including unknown identifier backtracking. -/
theorem error_paths (n m : Nat) : n + m = n + m := by
  first | fun_induction countdown | skip
  first | fun_induction isEven n | skip
  first | fun_induction Nat.succ n | skip
  first | fun_induction countdown n | skip
  first | fun_induction (n + m) | skip
  first | fun_induction nonexistentFun n | skip
  rfl

theorem ambiguous_error (a b c d : Nat)
    (h : countdown a b = countdown c d) : countdown a b = countdown c d := by
  first | fun_induction countdown | exact h

/--
error: Could not find suitable call of `countdown` in the goal
-/
#guard_msgs in
example (n : Nat) : n = n := by
  fun_induction countdown

/--
error: Found more than one suitable call of `countdown` in the goal. Please include the desired arguments.
-/
#guard_msgs in
example (a b c d : Nat) (h : countdown a b = countdown c d) : countdown a b = countdown c d := by
  fun_induction countdown

/--
error: No functional induction theorem for `isEven`, or the function is mutually recursive
-/
#guard_msgs in
example (n : Nat) : isEven n = isEven n := by
  fun_induction isEven n

/--
error: No functional cases theorem for `Nat.succ`, or the function is mutually recursive
-/
#guard_msgs in
example (n : Nat) : Nat.succ n = Nat.succ n := by
  fun_cases Nat.succ n

/--
error: Expected fully applied application of `countdown` with 2 arguments, but found 1 arguments
-/
#guard_msgs in
example (n : Nat) : n = n := by
  fun_induction countdown n

/--
error: Expected application headed by a function constant
-/
#guard_msgs in
example (f : Nat → Nat) (n : Nat) : f n = f n := by
  fun_induction f n

@[deprecated "use countdown" (since := "2026-01-01")]
def depCountdown : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => depCountdown n (acc + 1)

/--
warning: `FunIndFixture.depCountdown` has been deprecated: use countdown
-/
#guard_msgs in
theorem depCountdown_no_extra_warning (n acc : Nat) : depCountdown n acc = n + acc := by
  fun_induction depCountdown n acc with
  | case1 acc => simp
  | case2 n acc ih => rw [ih]; omega

/--
warning: `FunIndFixture.depCountdown` has been deprecated: use countdown
-/
#guard_msgs in
theorem depCountdown_cases_no_extra_warning (n acc : Nat) : depCountdown n acc ≤ n + acc := by
  fun_cases depCountdown n acc with
  | case1 acc => omega
  | case2 n acc => simp [depCountdown_no_extra_warning]; omega

end FunIndFixture
