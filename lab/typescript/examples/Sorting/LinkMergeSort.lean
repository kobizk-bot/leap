import Sorting.Merge

open JS.Verify.Lib

namespace Sorting.Merge

open JS JS.Logic JS.Shallow

/-- A call of the deep `mergeSort` on an array of at most `2^32 - 1` elements without NaN returns an array holding a sorted permutation of it. -/
theorem mergeSort_sorts {realm s : State} {menv : EnvLoc} {fromL sortedL mergeL msL mo xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (hr : World realm) (hx : Extends realm s) (henv : mergeSort_Env s menv realm fromL sortedL mergeL msL mo)
    (ha : (Shape.toS xs).Holds s xsL) (hl : realm.objs.size ≤ xsL) (hok : xs.size ≤ 4294967295) (hn : NoNaN xs) :
    ∃ ys, Sorted ys ∧ ys.toList.Perm xs.toList ∧
      Total (callFunction · (.object msL) .undefined [.object xsL])
        (CallPost s realm [] [] (fun v st' => Ret.rel s [xsL] ys v st') False s.host) s := by
  obtain ⟨r, hm, hp, hs, _⟩ := mergeSort_spec xs hok
  exact ⟨r, (isSorted_sorted r).mp (hs (noNaN_contract_iff.mpr hn)), hp, mergeSort_link hm s xsL hw hr hx henv ha hl⟩

end Sorting.Merge
