import EsToolkit.Sum

/-!
# `mean`

`mean.ts` imports `sum` from `sum.ts`, which `EsToolkit.Sum` verifies. `verify_ts` generates the model of `mean`, which calls `sum`'s model, its link, which uses `sum_link` for the call of the imported binding, and the obligations of its contract, the documented `NaN` for an empty array, whose proof uses `sum_spec`.
-/

namespace EsToolkit

verify_ts "../estoolkit/mean.ts"

theorem mean.ensures_1 := by
  intro r hr
  unfold mean at hr; simp only [ts_model, mean.body] at *
  ts_exec [sum_spec]
  · exact .inl h_sum_1_case
  · by_cases h : nums.size = 0
    · exact .inr (by rw [h]; exact JS.Number.isNaN_div_zero h_sum_1_case)
    · exact .inl h

open JS JS.Logic JS.Shallow in
/-- A call of the deep `mean`, from a world whose closure environment binds `mean` and the imported `sum`, with the environment of `sum.ts`, on an empty array returns NaN, and keeps every cell of the caller. -/
theorem mean_empty {realm s : State} {menv smenv : EnvLoc} {meanL sumL numsL : Loc}
    (hw : World s) (hr : World realm) (hx : Extends realm s) (henv : mean_Env s menv realm meanL smenv sumL)
    (ha : (Shape.toS (#[] : Array JS.Number)).Holds s numsL) (hl : realm.objs.size ≤ numsL) :
    ∃ r : JS.Number, r.isNaN = true ∧ Total (callFunction · (.object meanL) .undefined [.object numsL])
      (CallPost s realm [] [] (fun v st' => Ret.rel s [numsL] r v st') False s.host) s := by
  obtain ⟨r, hm, hn⟩ := mean_spec #[] (by decide)
  exact ⟨r, by simpa using hn, mean_link hm s numsL hw hr hx henv ha hl⟩

end EsToolkit
