import JS.Verify

namespace TheAlgorithms

verify_ts "../thealgorithms/hamming_distance.ts"

open JS.Shallow in
theorem hammingDistance.single (c d : UInt16) :
    hammingDistance ⟨[c]⟩ ⟨[d]⟩ = some (.ret (if c = d then 0 else 1)) := by
  by_cases h : c = d
  all_goals
    simp only [hammingDistance, hammingDistance.body, ts_model]
    simp [ts_model, SM.skip, JS.JSString.length, h]
    rw [SM.forLoop_eq]
    simp [ts_model, SM.afterBody, h]
    rw [SM.forLoop_eq]
    simp [ts_model]

open JS.Shallow in
theorem hammingDistance.length_mismatch (a b : JS.JSString)
    (ha : a.length ≤ 2^53) (hb : b.length ≤ 2^53) (hne : a.length ≠ b.length) :
    hammingDistance a b = some .throw := by
  have hlen : (a.length : Int) ≠ b.length := by exact_mod_cast hne
  simp only [hammingDistance, hammingDistance.body, ts_model]
  simp [ha, hb, hlen, SM.ret]

end TheAlgorithms
