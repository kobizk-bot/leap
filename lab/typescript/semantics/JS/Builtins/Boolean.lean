import JS.Builtins.Global

namespace JS.Builtins.Boolean
/-- thisBooleanValue (§20.3.3); Boolean wrappers are outside the subset. -/
def thisBooleanValue (v : Value) : M Bool := do
  match v with
  | .bool b => return b
  | .object l =>
    if l = (← intrinsics).booleanPrototype then return false
    throwError .type "Boolean method called on incompatible receiver"
  | _ => throwError .type "Boolean method called on incompatible receiver"

/-- Boolean (§20.3.1.1) and its prototype methods (§20.3.3.2–3). -/
def builtins : List Builtin := [
  { name := "Boolean", call := fun _ _ _ args => pure (.bool (toBoolean (arg args 0))),
    construct := some (fun _ _ _ _ => unsupported "Boolean wrapper objects") },
  { name := "Boolean.prototype.toString", call := fun _ _ this _ => do
      return .string (JSString.ofString (if ← thisBooleanValue this then "true" else "false")) },
  { name := "Boolean.prototype.valueOf", call := fun _ _ this _ => do
      return .bool (← thisBooleanValue this) }]

/-- Boolean constructor and prototype properties (§20.3). -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).booleanPrototype
  Global.bindGlobal global "Boolean" (.object (← makeConstructor "Boolean" "Boolean" 1 proto))
  defineMethod proto "toString" "Boolean.prototype.toString" 0
  defineMethod proto "valueOf" "Boolean.prototype.valueOf" 0
end JS.Builtins.Boolean
