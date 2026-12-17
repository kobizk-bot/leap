import TS.Spec
import TS.Examples.BinarySearch

/-!
# Binary search is correct

For an array short enough that `lo + hi` stays a safe integer, `binarySearch` returns a value; an
index it returns holds the target, and on a sorted array `-1` means the target does not occur.
-/

namespace TS.Examples

open TS Std.Do

theorem Sorted.ne_right {xs : Array Int} (hs : Sorted xs) {m : Int} {k : Nat} (h0 : 0 ≤ m)
    (hm : m.toNat < xs.size) (ht : t < xs[m.toNat]) (hk : k < xs.size) (hmk : m ≤ k) :
    xs[k]! ≠ t := by
  have := hs m.toNat k (by omega) hk
  rw [getElem!_pos xs m.toNat hm] at this
  omega

theorem Sorted.ne_left {xs : Array Int} (hs : Sorted xs) {m : Int} {k : Nat} (h0 : 0 ≤ m)
    (hm : m.toNat < xs.size) (ht : ¬t < xs[m.toNat]) (hne : ¬xs[m.toNat] = t) (hkm : k ≤ m) :
    xs[k]! ≠ t := by
  have := hs k m.toNat (by omega) hm
  rw [getElem!_pos xs m.toNat hm] at this
  omega

-- `mvcgen` rather than its successor `vcgen`, which fails here on the missing constant
-- `Std.WP.Triple.intro`.
set_option linter.deprecated.syntax false in
theorem binarySearch_spec (array : Array Int) (target : Int) (hsize : 2 * array.size ≤ maxSafe) :
    ⦃⌜True⌝⦄ binarySearch array target
    ⦃⇓ r => ⌜(0 ≤ r → array[r.toNat]? = some target) ∧ (Sorted array → r = -1 → target ∉ array)⌝⦄ := by
  mvcgen [binarySearch] invariants
  · ⟨fun s => 0 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 + 1 ∧ s.2.2 < array.size ∧
        (Sorted array → ∀ k : Nat, k < array.size → (k < s.2.1 ∨ s.2.2 < k) → array[k]! ≠ target),
     fun s => (s.2.2 + 1 - s.2.1).toNat⟩
  all_goals simp +zetaDelta only [maxSafe, length, WP.pure, PostCond.noThrow, SPred.down_pure] at *
  case vc4 =>
    rename_i b _ _ _ _ hinv _ _ hlt _
    obtain ⟨h0, h1, h2, hs⟩ := hinv
    refine ⟨⟨by omega, by omega, by omega, fun hsorted k hk hor => ?_⟩, by omega⟩
    by_cases hk' : (k : Int) < b.2.1 ∨ b.2.2 < k
    · exact hs hsorted k hk hk'
    · exact Sorted.ne_right hsorted (by omega) (by omega) hlt hk (by omega)
  case vc5 =>
    rename_i b _ _ _ _ hinv _ hne hlt _
    obtain ⟨h0, h1, h2, hs⟩ := hinv
    refine ⟨⟨by omega, by omega, by omega, fun hsorted k hk hor => ?_⟩, by omega⟩
    by_cases hk' : (k : Int) < b.2.1 ∨ b.2.2 < k
    · exact hs hsorted k hk hk'
    · exact Sorted.ne_left hsorted (by omega) (by omega) hlt hne (by omega)
  all_goals first | omega | grind [Array.mem_iff_getElem]

/-- `binarySearch` returns a value, never `stuck` and always terminating. -/
theorem binarySearch_correct (array : Array Int) (target : Int) (hsize : 2 * array.size ≤ maxSafe) :
    ∃ r, binarySearch array target = pure r ∧
      (0 ≤ r → array[r.toNat]? = some target) ∧ (Sorted array → r = -1 → target ∉ array) :=
  returns_of_triple (binarySearch_spec array target hsize)

end TS.Examples
