module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Rat.Defs
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! `norm_cast`'s `proveEqUsingDown` simplifies with the `down` set in a plain `Simp.simp` run, not `Simp.main`: the
lemmas it uses (here `Nat.cast_zero`, proving the numeral `0 = ((0 : ℕ) : ℤ)`) are not recorded. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

theorem modCastProbe (q : ℚ) (h : q.den = 0) : (q.den : ℤ) = 0 := mod_cast h

/--
info: Init.Coe false false
Init.Data.Cast false false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Mathlib.Algebra.CharZero.Defs false false
Mathlib.Data.Int.Notation false false
Mathlib.Data.Rat.Init false false
-/
#guard_msgs in
#eval dumpExtraModUses
