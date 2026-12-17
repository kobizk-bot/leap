module
public meta import Lean.Meta.Basic
public section

/-! A function's parameter dependencies take its result type as stated, not reduced (`forallBoundedTelescope`):
an abbreviation's instance argument the result type mentions is a result dependency, so the congruence argument kinds are
all fixed or rewritten and simp realizes no `congr_simp` theorem for it (`Mathlib.Algebra.Category.Grp.FilteredColimits`'s
`G.mk`). -/

class P (n : Nat) : Prop where

abbrev Gx (n : Nat) [P n] : Type := Nat

abbrev Gx.mk (n : Nat) [P n] (x : Nat) : Gx n := x

theorem Gx.mk_zero (n : Nat) [P n] : Gx.mk n 0 = (0 : Nat) := rfl

def probe (n : Nat) [P n] (x : Nat) (h : x = 0) : PLift (Gx.mk n x = (0 : Nat)) := ⟨by
  simp only [h, Gx.mk_zero]⟩

open Lean in
/-- info: false -/
#guard_msgs in
run_meta logInfo m!"{(← getEnv).contains `Gx.mk.congr_simp}"
