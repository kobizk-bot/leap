module

/-! `grind` inside a `#check` term realizes equations and splitters for the matchers of the term's `match`es. They live
in the context of their matchers: they leave with them when `#check` goes back to the environment it started from, and
the module's constants are checked without them. -/

inductive CNat where
  | zero
  | succ (n : CNat)

def cadd : CNat → CNat → CNat
  | .zero, n => n
  | .succ m, n => .succ (cadd m n)

#check (show ∀ (b : Bool) (n : Nat) (o : Option Nat) (l : List Nat),
    0 < (match b with | false => (1 : Nat) | true => 2) + (match n with | 0 => 1 | _ + 1 => 2)
      + (match o with | none => 1 | some _ => 2) + (match l with | [] => 1 | _ :: _ => 2) + 1 by
  intro b n o l; grind)

@[grind =] theorem cadd_zero_left (n : CNat) : cadd .zero n = n := rfl

theorem cadd_zero_left_twice (n : CNat) : cadd .zero (cadd .zero n) = n := by
  grind
