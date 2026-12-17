import JS.Verify
import JS.Verify.Lib

/-!
# `dropWhile`

`dropWhile` finds the first index whose element the predicate rejects with `findIndex` and an arrow function that captures the array, and returns the suffix from there. The postconditions say that the result is a suffix, that the predicate accepts every dropped element and rejects the first kept one; their proofs case on `findIndexI_spec`.
-/

namespace EsToolkit

verify_ts "../estoolkit/dropWhile.ts"

open JS.Shallow

theorem dropWhile.ensures_2 := by
  intro r hr j hj
  unfold dropWhile at hr; simp only [ts_model, dropWhile.body] at *
  ts_exec []
  all_goals
    have hs := findIndexI_spec arr (fun x k => !canContinueDropping (x, JS.Number.ofNat k, arr))
    generalize findIndexI arr (fun x k => !canContinueDropping (x, JS.Number.ofNat k, arr)) = K at *
    rcases hs with ⟨rfl, hall⟩ | ⟨k, rfl, hlt, -, hall⟩
    all_goals try simp only [Array.size_extract, Nat.min_self] at *
  all_goals first
    | omega
    | (have hjs : j < arr.size := by omega
       have := hall j (by omega)
       simp only [getElem!_pos arr j hjs] at *
       simpa using this)

theorem dropWhile.ensures_3 := by
  intro r hr
  unfold dropWhile at hr; simp only [ts_model, dropWhile.body] at *
  ts_exec []
  all_goals
    have hs := findIndexI_spec arr (fun x k => !canContinueDropping (x, JS.Number.ofNat k, arr))
    generalize findIndexI arr (fun x k => !canContinueDropping (x, JS.Number.ofNat k, arr)) = K at *
    rcases hs with ⟨rfl, -⟩ | ⟨k, rfl, hlt, hsel, -⟩
    all_goals try simp only [Array.size_extract, Nat.min_self] at *
  all_goals first
    | omega
    | (left; simp_all; done)
    | (right
       have hk : ((arr.size : Int) - ((arr.size - k : Nat) : Int)) = k := by omega
       rw [Int.toNat_natCast, hk, Number.ofInt_eq_ofNat_toNat (by omega), Int.toNat_natCast]
       simpa using hsel)

end EsToolkit
