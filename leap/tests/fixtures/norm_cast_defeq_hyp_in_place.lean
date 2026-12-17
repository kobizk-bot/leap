module
public import Mathlib.Data.Int.Cast.Lemmas
public section

/-! `norm_cast at *` changes a hypothesis whose new type is definitionally equal (`n ≠ 0` to `¬n = 0`) in place
(`applySimpResultToLocalDecl`'s `replaceLocalDeclDefEq`), so a later hypothesis of the same name still shadows it
(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema`'s `rw_mod_cast`). -/

example (n k : Nat) (hn : n ≠ 0) (hk : k = n) : n = k := by
  have hn : k = n := hk
  norm_cast at *
  exact hn.symm
