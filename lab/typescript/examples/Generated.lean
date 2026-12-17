import JS.Verify

namespace Generated

verify_ts "generated/copy.ts"
verify_ts "generated/reverse.ts"
verify_ts "generated/sum.ts"
verify_ts "generated/max.ts"
verify_ts "generated/count.ts"
verify_ts "generated/isEmpty.ts"
verify_ts "generated/append.ts"
verify_ts "generated/merge.ts"

verify_ts "generated/accumulators.ts"
verify_ts "generated/assignments.ts"
verify_ts "generated/counterFor.ts"
verify_ts "generated/sumForOf.ts"
verify_ts "generated/booleanArrays.ts"
verify_ts "generated/stringArrays.ts"
verify_ts "generated/stringUnits.ts"

verify_ts "generated/stringMethods.ts"
verify_ts "generated/records.ts"
verify_ts "generated/inPlace.ts"
verify_ts "generated/mutual.ts"
verify_ts "generated/nested.ts"
verify_ts "generated/forOfCopy.ts"
verify_ts "generated/bag.ts"
verify_ts "generated/walker.ts"
verify_ts "generated/conditions.ts"
verify_ts "generated/callbacks.ts"
verify_ts "generated/pairs.ts"
verify_ts "generated/initializers.ts"
verify_ts "generated/randomClass.ts"

/-- The length predicates compute the parity of the length, by induction on it. -/
theorem evenLength_oddLength (n : Nat) : ∀ xs : Array JS.Number, xs.size = n →
    evenLength xs = some (decide (n % 2 = 0)) ∧ oddLength xs = some (decide (n % 2 = 1)) := by
  induction n with
  | zero =>
    intro xs h
    constructor
    · unfold evenLength; simp only [ts_model, evenLength.body]; ts_exec []
      all_goals ts_auto [] []
    · unfold oddLength; simp only [ts_model, oddLength.body]; ts_exec []
      all_goals ts_auto [] []
  | succ n ih =>
    intro xs h
    have ht := ih (xs.extract 1 xs.size) (by simp [h])
    constructor
    · unfold evenLength; simp only [ts_model, evenLength.body]; ts_exec []
      all_goals ts_auto [] []
    · unfold oddLength; simp only [ts_model, oddLength.body]; ts_exec []
      all_goals ts_auto [] []

/-- `ts_auto` does not induct over mutual recursion: the residual postcondition of `evenLength`, from the parity of the length. -/
theorem evenLength.ensures_1 := by
  intro r hr
  have h := evenLength_oddLength xs.size xs rfl
  rw [h.1] at hr
  cases hr
  rw [h.2]
  simp only [Option.some.injEq, decide_eq_true_eq]
  omega

open JS.Shallow in
theorem forOfCopy.loop_1.preserved := by
  simp only [forOfCopy.loop_1.frame, forOfCopy.loop_1.invariant] at hframe hinv
  obtain ⟨hxs, _hs, _⟩ := hframe
  obtain ⟨hi, hout⟩ := hinv
  constructor
  · exact hi
  unfold SM.ForOfStep forOfCopy.loop_1.array
  by_cases hlt : iteration < sOuter.xs.size
  · simp only [hlt, ↓reduceDIte]
    have hixs : iteration < xs.size := by simpa [hxs] using hlt
    have hiCap : iteration < 4294967295 := by omega
    simp (disch := omega) [ts_model, forOfCopy.loop_1.set, forOfCopy.loop_1.body, forOfCopy.loop_1.frame,
      forOfCopy.loop_1.invariant, SM.seq, SM.bind, SM.step, SM.skip,
      JS.Shallow.pushA, hout, hxs, hiCap]
    all_goals omega
  · simp only [hlt, ↓reduceDIte]

verify_ts "generated/moduleArrows.ts"
verify_ts "generated/stringMore.ts"
verify_ts "generated/unaryNumbers.ts"
verify_ts "generated/emptyState.ts"

example : substringBounds (.ofString "abcdef") (.ofNat 4) (.ofNat 1) = some (.ofString "bcd") := by unfold substringBounds; decide
example : substringBounds (.ofString "") (.ofNat 4) (.ofNat 1) = some (.ofString "") := by unfold substringBounds; decide
example : sliceNegative (.ofString "abcd") = some (.ofString "cd") := by unfold sliceNegative; decide
set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2048 in
example : nestedString (.ofString "XHELLO") (.ofString "ell") = some true := by unfold nestedString; simp only [ts_model, nestedString.body]; decide +kernel
set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2048 in
example : mixedString (.ofString "ABC") = some (.ofString "aBC") := by unfold mixedString; decide
example : lowerString (.ofString "é") = none := by unfold lowerString; decide
example : negateNumber .posZero = some .negZero := by unfold negateNumber; decide
example : negateNumber .negZero = some .posZero := by unfold negateNumber; decide
example : negativeZero = some .negZero := by unfold negativeZero; decide
example : negativeFraction = some (JS.Number.mk 0xbfe0000000000000) := by unfold negativeFraction; decide
example : globalNaN = some .nan := by unfold globalNaN; decide
example : arrowCountDown 3 = some 0 := by
  rw [arrowCountDown]
  simp only [ts_model, arrowCountDown.body, arrowCountDown.measure]
  rw [arrowCountDown]
  simp only [ts_model, arrowCountDown.body, arrowCountDown.measure]
  rw [arrowCountDown]
  simp only [ts_model, arrowCountDown.body, arrowCountDown.measure]
  rw [arrowCountDown]
  rfl
example : emptyState = some () := by unfold emptyState; rfl
example : emptyArrow = some () := by unfold emptyArrow; rfl

namespace ExportedArrows
verify_ts "generated/moduleExports.ts"
end ExportedArrows
verify_ts "generated/moduleExportsClient.ts"
verify_ts "generated/stringLoops.ts"

example (n : JS.Number) : callRenamedArrow n = some n := by
  unfold callRenamedArrow
  simp only [ts_model, callRenamedArrow.body, ExportedArrows.exportedArrow, ExportedArrows.exportedArrow.body]
  rfl
example : sliceBounds (.ofString "abcdef") (JS.Number.mk 0x3ff8000000000000) (JS.Number.mk 0x4012000000000000) = some (.ofString "bcd") := by unfold sliceBounds; decide +kernel
example : sliceBounds (.ofString "abcdef") .nan .posInf = some (.ofString "abcdef") := by unfold sliceBounds; decide +kernel
example : stringIterations (.ofString "abc") = some 3 := by
  unfold stringIterations
  decide +kernel
example : taggedStringIterations (.ofString "abc") = some 3 := by
  unfold taggedStringIterations
  decide +kernel

end Generated
