import JS.Verify
import JS.Verify.Lib

/-!
# `compact`

`compact` keeps the elements whose truthiness `if (item)` holds. The postcondition states the result as the filter by `x !== 0 && !Number.isNaN(x)`; `truthy_contract` identifies that with `truthyN`, and the loop invariant's step extends the filter of the prefix.
-/

namespace EsToolkit

verify_ts "../estoolkit/compact.ts"

open JS.Shallow

/-- The contract's truthiness of a number, `x !== 0 && !Number.isNaN(x)`. -/
theorem truthy_contract (x : JS.Number) :
    decide (JS.Number.equal x (JS.Number.ofNat 0) = false ∧ (!x.isNaN) = true) = truthyN x := by
  rw [truthyN_eq, show JS.Number.ofNat 0 = JS.Number.posZero by decide]

theorem compact.loop_1.preserved := by
  simp only [SM.ForStep, compact.loop_1.cond, compact.loop_1.body, compact.loop_1.measure,
    compact.loop_1.frame, compact.loop_1.invariant, compact.loop_1.update] at *
  ts_exec []
  all_goals
    have hidx : s.i.toNat < s.arr.size := by omega
    have hr : s.result = (s.arr.extract 0 s.i.toNat).filter _ := ‹_›
    have hsz : s.result.size ≤ s.i.toNat := by rw [hr]; exact Nat.le_trans Array.size_filter_le (by simp; omega)
  all_goals first
    | omega
    | (refine ⟨⟨⟨‹_›, by omega, by omega, by omega⟩, by omega, ?_⟩, by omega⟩
       rw [show (s.i + 1).toNat = s.i.toNat + 1 by omega, filter_extract_succ _ _ hidx, ← hr, truthy_contract]
       simp_all)

end EsToolkit
