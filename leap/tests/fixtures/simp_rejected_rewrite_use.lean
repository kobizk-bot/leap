module

public import CompPoly.Data.Bytes.Bias

@[expose] public section

/-! `simp` tries `RewriteBox.mk_unbox` on `RewriteBox.mk h` and rejects the rewrite, whose result has an unassigned
metavariable: the theorem still counts as used, so its module is a private dependency of the proof. -/

theorem rewriteBoxUse (p : Prop) (h : p) (f : RewriteBox p → Nat) (n : Nat) (e : f (RewriteBox.mk h) = n) :
    f (RewriteBox.mk h) = n := by
  simp [e]
