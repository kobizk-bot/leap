module
public section

/-! Under `Elab.async`, the frontend's default, Lean reports the messages of the steps it runs in tasks after the
command's own messages: a theorem's body with its `addDecl`, and a definition's `addDecl`. Attributes apply on the
main branch, so their errors come first. -/

/--
error: The declaration `asyncSnapshotsThm` should not be an instance as its return type `1 = 1` is not a type class.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[instance] theorem asyncSnapshotsThm : 1 = 1 := sorry

/--
error: The declaration `asyncSnapshotsDef` should not be an instance as its return type `Bool` is not a type class.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[instance] def asyncSnapshotsDef : Bool := sorry

set_option Elab.async false in
/--
warning: declaration uses `sorry`
---
error: The declaration `syncDef` should not be an instance as its return type `Bool` is not a type class.
-/
#guard_msgs in
@[instance] def syncDef : Bool := sorry

/--
error: unsolved goals
⊢ Bool
---
error: type of theorem `asyncSnapshotsNotProp` is not a proposition
  Bool
-/
#guard_msgs in
theorem asyncSnapshotsNotProp : Bool := by skip
