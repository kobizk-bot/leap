import JS.Verify
import JS.Verify.Lib

/-!
# `difference`

`verify_ts` generates the model of es-toolkit's `difference`, whose arrow function captures the second array and calls `includes` on it, the arrow's certificate, the link of the call of `filter`, and the obligations of its contract: the result is the stable subsequence of the elements of the first array that the second does not include.
-/

namespace EsToolkit

verify_ts "../estoolkit/difference.ts"

open JS.Shallow

theorem difference.ensures_4 := by
  intro r hr i hi
  rw [difference.ensures_1 firstArr secondArr hok_0 hok_1 r hr]
  by_cases hin : includesA secondArr firstArr[i] = true
  · exact .inl hin
  · exact .inr (includesA_of_mem (Array.mem_filter.2 ⟨Array.getElem_mem hi, by simpa using hin⟩))

end EsToolkit
