module

public import Mathlib.Data.Nat.Init

@[expose] public section

/-! `rcases n with - | n` on a natural number gives the cases `0` and `n + 1` (`Nat.casesAuxOn`), and `dsimp` then
rewrites a `let`-bound `Nat.rec` with `Nat.rec_zero` (Mathlib.Data.Nat.Init), as `Mathlib.ModelTheory.Fraisse` does:
it records that module, not `Init.Data.Nat.Basic` (`Nat.zero_eq`). -/

theorem dsimpNatRecCases (F : ℕ → ℕ) (n : ℕ) (h : ∀ m, F m = m) : True := by
  let G : ℕ → ℕ := @Nat.rec (fun _ => ℕ) (F 0) fun _ N => N + 1
  have : G n = G n := by
    rcases n with - | n
    · dsimp [G]
    · dsimp [G]
  trivial
