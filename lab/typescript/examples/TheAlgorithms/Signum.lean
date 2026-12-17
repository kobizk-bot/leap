import JS.Verify

namespace TheAlgorithms

verify_ts "../thealgorithms/signum.ts"

open JS.Number in
theorem signum.safe_integer (n : Int) (hn : n.natAbs ≤ 2^53) :
    signum (.ofInt n) = some (.ofInt (if n = 0 then 0 else if 0 < n then 1 else -1)) := by
  have heq : equal (ofInt n) .posZero = decide (n = 0) := by
    simpa only [ofInt_zero] using equal_ofInt n 0 hn (by decide)
  have hpos : lessThan .posZero (ofInt n) = some (decide (0 < n)) := by
    simpa only [ofInt_zero, JS.Shallow.decide_intDecLt] using lessThan_ofInt 0 n (by decide) hn
  have hneg : lessThan (ofInt n) .posZero = some (decide (n < 0)) := by
    simpa only [ofInt_zero, JS.Shallow.decide_intDecLt] using lessThan_ofInt n 0 hn (by decide)
  by_cases hz : n = 0
  · subst n
    unfold signum
    decide +kernel
  unfold signum
  simp only [ts_model, signum.body]
  by_cases hp : 0 < n
  · simp [heq, hpos, hz, hp, JS.Shallow.SM.skip, JS.Shallow.SM.ret]
  have hnegative : n < 0 := by omega
  simp [heq, hpos, hneg, hz, hp, hnegative, JS.Shallow.SM.skip, JS.Shallow.SM.ret]

theorem signum.nan (n : JS.Number) (hn : n.isNaN = true) : signum n = some .nan := by
  unfold signum
  simp only [ts_model, signum.body]
  simp [JS.Number.equal, JS.Number.lessThan, hn, JS.Shallow.SM.skip]
  rfl

end TheAlgorithms
