import CompPoly.Bivariate.Bytes

/-! The kernel proof's shape that stock records `Init.Meta` (the `dsimp!` macro's declaration) and
`Lean.Meta.Tactic.SplitIf` (`split`'s simprocs) for, as in `Proof.Reader.FastPaths`: imported macros with nested
`first`s, whose earlier alternatives run an imported tactic elaborator that fails, under `repeat'`. -/

set_option backward.split false

def fixtureStep : Nat → Nat
  | 0 => 1
  | n + 1 => fixtureStep n

def fixtureCursor (b : Bool) (n : Nat) : Nat :=
  if hb : b = true then fixtureStep (n + 2) + (if n = 1 then 0 else 1) else fixtureStep n

theorem fixtureFastPaths (b : Bool) (x : Nat) (h : fixtureCursor b 1 = x) : x = 1 := by
  unfold fixtureCursor at h
  repeat' (first
    | (simp only [Nat.add_zero] at h; done)
    | fixture_fast_step h)
  all_goals omega

