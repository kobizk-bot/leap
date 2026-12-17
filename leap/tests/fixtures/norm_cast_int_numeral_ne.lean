module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Int.Cast.Lemmas
@[expose] public section

/-! `mod_cast` turning `(-2 : ℤ) ≠ 1` into `(-2 : ℂ) ≠ 1` uses the lemmas stock's does, so it records the same
extra module uses (Mathlib.NumberTheory.LSeries.Nonvanishing's `F_neg_two`). -/

/--
trace: [extraModUses] recording private regular extra mod use Mathlib.Basic.Complex.Basic of _aux_Mathlib_Basic_Complex_Basic___macroRules_termℂ_1
---
trace: [extraModUses] recording private regular extra mod use Init.Notation of «_aux_Init_Notation___macroRules_term_=__2»
---
trace: [extraModUses] recording private regular extra mod use Init.Tactics of Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_rwSeq_1
---
trace: [extraModUses] recording private regular extra mod use Init.Coe of instCoeTOfCoeHTCT
[extraModUses] recording private regular extra mod use Init.Data.Cast of instCoeHTCTNatOfNatCast
[extraModUses] recording private regular extra mod use Init.Data.Int.Basic of instCoeHTCTIntOfIntCast
[extraModUses] recording private regular extra mod use Mathlib.Data.Int.Cast.Basic of Int.cast_negSucc
[extraModUses] recording private regular extra mod use Mathlib.Data.Int.Cast.Lemmas of Int.cast_inj
[extraModUses] recording private regular extra mod use Init.SimpLemmas of ne_eq
[extraModUses] recording private regular extra mod use Mathlib.Tactic.Push of ne_eq
---
trace: [extraModUses] recording private regular extra mod use Init.Core of «_aux_Init_Core___macroRules_term_≠__2»
---
trace: [extraModUses] recording private regular extra mod use Mathlib.Data.Int.Notation of _aux_Mathlib_Data_Int_Notation___macroRules_termℤ_1
-/
#guard_msgs in
set_option trace.extraModUses true in
example (f : ℂ → ℂ) (y : ℂ) (h : f (-2) = 0) : Function.update f 1 y (-2) = 0 := by
  rw [Function.update_of_ne (mod_cast (by decide : (-2 : ℤ) ≠ 1))]
  exact h
