import Sorting.Insertion

open JS.Verify.Lib

namespace Sorting.Insertion

open JS JS.Logic JS.Shallow

/-- A call of the deep `sort`, from a world whose closure environment binds `sort` and the imported `insert`, with the environment of `insert.ts`, on an array of at most `2^32 - 1` elements without NaN returns an array holding a sorted permutation of it. -/
theorem sort_sorts {realm s : State} {menv imenv : EnvLoc} {sortL fromL sortedL insL xsL : Loc} {xs : Array JS.Number}
    (hw : World s) (hr : World realm) (hx : Extends realm s) (henv : sort_Env s menv realm sortL imenv fromL sortedL insL)
    (ha : (Shape.toS xs).Holds s xsL) (hl : realm.objs.size ≤ xsL) (hok : xs.size ≤ 4294967295) (hn : NoNaN xs) :
    ∃ ys, Sorted ys ∧ ys.toList.Perm xs.toList ∧
      Total (callFunction · (.object sortL) .undefined [.object xsL])
        (CallPost s realm [] [] (fun v st' => Ret.rel s [xsL] ys v st') False s.host) s := by
  obtain ⟨r, hm, hp, hs, _⟩ := sort_spec xs hok
  exact ⟨r, (isSorted_sorted r).mp (hs (noNaN_contract_iff.mpr hn)), hp, sort_link hm s xsL hw hr hx henv ha hl⟩

end Sorting.Insertion
