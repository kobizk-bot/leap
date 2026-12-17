import JS.Builtins.Global

namespace JS.Builtins.Symbol

open JSString (ofString)

/-- ThisSymbolValue (§20.4.3.4.1). -/
def thisSymbolValue (v : Value) : M SymbolId := do
  match v with
  | .symbol s => pure s
  | .object l =>
    match (← getObj l).kind with
    | .symbolWrapper s => pure s
    | _ => throwError .type "Symbol method called on incompatible receiver"
  | _ => throwError .type "Symbol method called on incompatible receiver"

/-- Symbol (§20.4.1.1) called as a function. -/
def symbol (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let description ← match arg args 0 with
    | .undefined => pure none
    | d => some <$> toJSString call d
  pure (.symbol (← allocSymbol description))

/-- Symbol.for (§20.4.2.2). -/
def symbolFor (call : CallFn) (_ : Value) (args : List Value) : M Value := do
  let stringKey ← toJSString call (arg args 0)
  if let some sym := (← get).symbolRegistry.lookup stringKey then return .symbol sym
  let sym ← allocSymbol (some stringKey)
  modify fun s => { s with symbolRegistry := s.symbolRegistry ++ [(stringKey, sym)] }
  pure (.symbol sym)

/-- Symbol.keyFor (§20.4.2.6) with KeyForSymbol (§20.4.5.1). -/
def keyFor (_ : CallFn) (_ : Value) (args : List Value) : M Value := do
  let .symbol sym := arg args 0 | throwError .type "Symbol.keyFor requires a symbol"
  match (← get).symbolRegistry.find? (·.2 == sym) with
  | some (key, _) => pure (.string key)
  | none => pure .undefined

def builtins : List Builtin := [
  { name := "Symbol", call := fun _ => symbol,
    construct := some fun _ _ _ _ => throwError .type "Symbol is not a constructor" },
  { name := "Symbol.for", call := fun _ => symbolFor },
  { name := "Symbol.keyFor", call := fun _ => keyFor },
  -- §20.4.3.2.
  { name := "get Symbol.prototype.description", call := fun _ _ this _ => do
      match ← symbolDescription (← thisSymbolValue this) with
      | some d => pure (.string d)
      | none => pure .undefined },
  -- §20.4.3.3.
  { name := "Symbol.prototype.toString", call := fun _ _ this _ => do
      pure (.string (← symbolDescriptiveString (← thisSymbolValue this))) },
  -- §20.4.3.4.
  { name := "Symbol.prototype.valueOf", call := fun _ _ this _ => do
      pure (.symbol (← thisSymbolValue this)) },
  -- §20.4.3.5.
  { name := "Symbol.prototype[@@toPrimitive]", call := fun _ _ this _ => do
      pure (.symbol (← thisSymbolValue this)) }]

/-- The Symbol constructor and prototype (§20.4.2, §20.4.3), with the well-known symbols. -/
def install (global : EnvLoc) : M Unit := do
  let proto := (← intrinsics).symbolPrototype
  let ctor ← makeConstructor "Symbol" "Symbol" 0 proto
  Global.bindGlobal global "Symbol" (.object ctor)
  defineMethod ctor "for" "Symbol.for" 1
  defineMethod ctor "keyFor" "Symbol.keyFor" 1
  for sym in WellKnownSymbol.all do defineConstant ctor sym.name (.symbol sym.id)
  defineGetter proto (ofString "description") "description" "get Symbol.prototype.description"
  defineMethod proto "toString" "Symbol.prototype.toString" 0
  defineMethod proto "valueOf" "Symbol.prototype.valueOf" 0
  defineOwnBuiltin proto (.ofWellKnown .toPrimitive)
    (.data (← makeSymbolMethod "Symbol.prototype[@@toPrimitive]" .toPrimitive 1) false false true)
  defineToStringTag proto "Symbol"

end JS.Builtins.Symbol
