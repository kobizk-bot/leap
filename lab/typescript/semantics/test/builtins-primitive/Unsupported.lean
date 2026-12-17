import JS.Realm

open JS

/-- Call a primitive builtin in a fresh realm, using the interpreter for conversions. -/
def invokePrimitive (name : String) (this : Value) (args : List Value) : M Value := do
  let some builtin := findBuiltin name | unsupported "unknown test builtin"
  builtin.call (JS.callFunction 10000) this args

/-- The implementation-approximated, locale-sensitive and Unicode operations have no modeled result. -/
def unsupportedCases : List (M Value) := [
  invokePrimitive "Math.sin" .undefined [.number (.ofNat 1)],
  invokePrimitive "Math.cbrt" .undefined [.number (.ofNat 8)],
  invokePrimitive "Math.hypot" .undefined [.number (.ofNat 3), .number (.ofNat 4)],
  invokePrimitive "Math.atan2" .undefined [.number .posZero, .number .negZero],
  invokePrimitive "Math.random" .undefined [],
  invokePrimitive "Number.prototype.toString" (.number (.ofRat (1/2))) [.number (.ofNat 2)],
  invokePrimitive "Number.prototype.toLocaleString" (.number (.ofNat 1)) [],
  invokePrimitive "String.prototype.toUpperCase" (.string ⟨[0xe9]⟩) [],
  invokePrimitive "String.prototype.toLowerCase" (.string ⟨[0x100]⟩) [],
  invokePrimitive "String.prototype.localeCompare" (.string (JSString.ofString "a"))
    [.string (JSString.ofString "b")],
  (do JS.construct 10000 (← getBinding (← get).globalEnv "Number") [] (← getBinding (← get).globalEnv "Number")),
  (do JS.construct 10000 (← getBinding (← get).globalEnv "Boolean") [] (← getBinding (← get).globalEnv "Boolean"))]

def checkUnsupported : IO Unit := do
  for computation in unsupportedCases do
    match (computation.run initialState).run.fst with
    | .error (.unsupported _) => pure ()
    | _ => throw (IO.userError "Expected unsupported primitive operation")

#eval checkUnsupported
