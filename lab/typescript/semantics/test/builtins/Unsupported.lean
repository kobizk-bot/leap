import JS

open JS

private def noCall : CallFn := fun _ _ _ => throw (.throw .undefined)

private def ctor (name : String) : M Value := do
  getBinding (← get).globalEnv name

private def unsupportedCases : List (String × M Value) := [
  ("Number boxing", Builtins.Object.constructor noCall .undefined [.number (.ofNat 1)]),
  ("Boolean boxing", Builtins.Object.valueOf noCall (.bool true) []),
  ("unmodelled intrinsic freezing", do
    Builtins.Object.setIntegrityLevel true noCall .undefined [.object (← intrinsics).objectPrototype]),
  ("bound functions", do
    Builtins.Function.bind noCall (.object (← intrinsics).functionPrototype) []),
  ("function source text", do
    Builtins.Function.toString noCall (.object (← intrinsics).functionPrototype) []),
  ("dynamic function source", Builtins.Function.constructor noCall .undefined []),
  ("custom species", do
    let a ← allocArray []
    let c ← allocOrdinary
    createDataPropertyOrThrow noCall c (.ofWellKnown .species) (← ctor "Object")
    createDataPropertyOrThrow noCall a (.ofString "constructor") (.object c)
    Builtins.Array.slice noCall (.object a) []),
  ("custom Array.from construction", do
    let items ← allocArray []
    Builtins.Array.fromArray noCall (← ctor "Object") [.object items]),
  ("custom Array.of construction", do
    Builtins.Array.of noCall (← ctor "Object") []),
  ("Number wrapper as @@toStringTag receiver", do
    let getter ← allocOrdinary
    defineOwnBuiltin (← intrinsics).numberPrototype (.ofWellKnown .toStringTag)
      (.accessor (.object getter) .undefined false true)
    Builtins.Object.toString noCall (.number (.ofNat 1)) []),
  ("iterator helpers", do
    getV noCall (.object (← intrinsics).iteratorPrototype) (.ofString "map")),
  ("Error stack reads", do
    let error ← (Builtins.Error.constructor "Error").call noCall .undefined []
    getV noCall error (.ofString "stack")),
  ("Error stack descriptors", do
    let error ← (Builtins.Error.constructor "Error").call noCall .undefined []
    Builtins.Object.ownTest false noCall error [.string (.ofString "stack")]),
  ("unmodelled deletion", do
    Builtins.Object.deletePropertyOrThrow (← intrinsics).functionPrototype (.ofString "caller")
    pure .undefined),
  ("infinite cyclic flattening", do
    let a ← allocArray []
    createDataPropertyOrThrow noCall a (.ofNat 0) (.object a)
    Builtins.Array.flat false (callFunction 1000) (.object a) [.number .posInf])]

private def typeErrorCases : List (String × M Value) := [
  ("non-callable bind receiver", Builtins.Function.bind noCall .null []),
  ("primitive apply argument list", do
    Builtins.Function.apply noCall (.object (← intrinsics).functionPrototype)
      [.null, .string (.ofString "")]),
  ("null fromEntries iterable", Builtins.Object.fromEntries noCall .undefined [.null]),
  ("null species constructor", do
    let a ← allocArray []
    createDataPropertyOrThrow noCall a (.ofString "constructor") .null
    Builtins.Array.slice noCall (.object a) []),
  ("non-callable map callback", do
    let a ← allocArray []
    Builtins.Array.iterate "map" noCall (.object a) [.number (.ofNat 3)])]

def main : IO Unit := do
  for (label, computation) in unsupportedCases do
    match (computation.run initialState).run.1 with
    | .error (.unsupported _) => pure ()
    | _ => throw (IO.userError s!"{label}: expected unsupported")
  for (label, computation) in typeErrorCases do
    let (outcome, state) := (computation.run initialState).run
    match outcome with
    | .error (.throw (.object l)) =>
      unless (state.obj? l).any (fun o => o.proto == some state.intrinsics.typeErrorPrototype) do
        throw (IO.userError s!"{label}: expected TypeError")
    | _ => throw (IO.userError s!"{label}: expected TypeError")
  IO.println s!"{unsupportedCases.length} unsupported boundaries and {typeErrorCases.length} TypeErrors checked"
