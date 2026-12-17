import TS.Monad

/-!
# Specifications for `Std.Do`

Hoare triples for the primitives of `M` and the rule for `while` loops, as `@[spec]` lemmas for
`mvcgen`. A triple `⦃P⦄ x ⦃⇓ r => Q r⦄` in `M` says that from `P`, `x` returns a value `r` with
`Q r`: it is not `stuck`, does not throw and terminates.
-/

namespace TS

open Std.Do

/-- The shape of postconditions in `M`: a result, an `Err`, or non-termination. -/
abbrev PS : PostShape := .except Err (.except PUnit .pure)

@[spec] theorem chk_spec {x : Int} {Q : PostCond Int PS} (h : -maxSafe ≤ x ∧ x ≤ maxSafe) :
    ⦃Q.1 x⦄ chk x ⦃Q⦄ := by
  simp only [chk, h, and_self, ↓reduceIte]
  exact Triple.pure _ .rfl

@[spec] theorem read_spec {xs : Array α} {i : Int} {Q : PostCond α PS}
    (h : 0 ≤ i ∧ i.toNat < xs.size) : ⦃Q.1 xs[i.toNat]⦄ read xs i ⦃Q⦄ := by
  simp only [read, h, and_self, ↓reduceDIte]
  exact Triple.pure _ .rfl

/-- The invariant of a `while` loop on states `β`, and a measure that each iteration decreases. -/
@[spec_invariant_type]
structure LoopInv (β : Type) where
  inv : β → Prop
  measure : β → Nat

/-- The rule for `while`: each iteration from a state with the invariant either continues with the
invariant and a smaller measure, or ends with the postcondition. -/
@[spec] theorem loop_spec {β : Type} {init : β} {f : Unit → β → M (ForInStep β)}
    {Q : PostCond β PS} (I : LoopInv β)
    (step : ∀ b, ⦃⌜I.inv b⌝⦄ f () b ⦃(fun r => match r with
      | .yield b' => ⌜I.inv b' ∧ I.measure b' < I.measure b⌝
      | .done b' => Q.1 b', Q.2)⦄) :
    ⦃⌜I.inv init⌝⦄ forIn Lean.Loop.mk init f ⦃Q⦄ := by
  show ⦃⌜I.inv init⌝⦄ loop f init ⦃Q⦄
  induction hn : I.measure init using Nat.strongRecOn generalizing init with
  | ind n ih =>
    rw [loop.eq_1]
    apply Triple.bind _ _ (step init)
    rintro (b | b)
    · exact Triple.pure _ .rfl
    · apply SPred.entails_nil_pure_intro
      rintro ⟨hb, hlt⟩
      exact ih _ (hn ▸ hlt) rfl hb

/-- A triple from `True` says the computation returns a value. -/
theorem returns_of_triple {x : M α} {P : α → Prop} (h : ⦃⌜True⌝⦄ x ⦃⇓ r => ⌜P r⌝⦄) :
    ∃ r, x = pure r ∧ P r :=
  Option.of_wp_eq (prog := x.run) rfl (fun o => ∃ r, o = some (.ok r) ∧ P r) <| by
    have h := h trivial
    simp only [WP.wp, PredTrans.apply_pushExcept] at h
    refine SPred.entails_nil_intro fun _ => (wp x.run).mono _ _ ⟨fun e => ?_, by simp⟩ h
    cases e <;> simp

/-- The array is sorted in increasing order. -/
def Sorted (xs : Array Int) : Prop := ∀ i j, i ≤ j → j < xs.size → xs[i]! ≤ xs[j]!

end TS
