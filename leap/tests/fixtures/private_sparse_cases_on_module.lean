module

/-! In a `module` file, `sparseCasesOnCacheExt` keys on `!env.isExporting`: private matchers share a
private `_sparseCasesOn`, and exported (`@[expose] public`) matchers create and share a separate exported one. -/

namespace SparseCasesOnModule

public inductive BigForm where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
  | conv (x y : Nat)
  | cong (x y : Nat)

private def PrivA (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => x = k → y = 0 → False
  | _ => True

private def PrivB (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => x = 0 → y = k → False
  | _ => True

@[expose] public def PubA (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => x = k → y = k → False
  | _ => True

@[expose] public def PubB (k : Nat) : BigForm → Prop
  | .conv x y | .cong x y => y = k → x = k → False
  | _ => True

end SparseCasesOnModule
