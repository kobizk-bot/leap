module
public import CompPoly.Data.Option.Lemmas
@[expose] public section
namespace LeapFunIndMetadata
universe u

def walk : Nat → Nat
  | 0 => 0
  | n + 1 => walk n + 1

theorem walk_eq (n : Nat) : walk n = n := by
  fun_induction walk n <;> simp_all [walk]

theorem count_eq {α : Sort u} (unused : α) (base n : Nat) :
    count unused base n = base + n := by
  fun_induction count unused base n <;> simp_all [count] <;> omega

theorem count_eq_plain {α : Sort u} (unused : α) (base n : Nat) :
    count unused base n = base + n := by
  induction n using count.induct <;> simp_all [count] <;> omega

theorem remaining_eq (limit i : Nat) : remaining limit i = limit - i := by
  fun_induction remaining limit i <;> simp_all <;> omega

theorem countdown_eq (n acc : Nat) : countdown n acc = n + acc := by
  fun_induction countdown n acc <;> simp_all <;> omega

def syncPrinciple := @countdownSync.induct_unfolding

theorem choose_le (n : Nat) : choose n ≤ n := by
  fun_cases choose n <;> simp_all [choose]

theorem nonrecursive_fallback (n : Nat) : Nat.succ n = n + 1 := by
  first | fun_induction Nat.succ n | rfl

end LeapFunIndMetadata
end
