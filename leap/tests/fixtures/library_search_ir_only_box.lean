module

public section

/-! A module its root's build imports for its IR alone (`library_search_ir_only_root`): a structure and a lemma
whose key `exact?`'s query matches. -/

structure IrOnlyBox where
  val : Nat

theorem IrOnlyBox.val_add_zero (b : IrOnlyBox) : b.val + 0 = b.val := rfl
