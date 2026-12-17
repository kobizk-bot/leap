/-! An `Elab.step` trace prints a missing expected type as `ToMessageData (Option Expr)` does: `<not-available>`. -/

/--
info: Nat.zero : Nat
---
trace: [Elab.step] ✅️ expected type: <not-available>, term
    (Nat.zero)
  [Elab.step] ✅️ expected type: <not-available>, term
      Nat.zero
    [Elab.step.result] Nat.zero
  [Elab.step.result] Nat.zero
-/
#guard_msgs in
set_option trace.Elab.step true in
#check (Nat.zero)
