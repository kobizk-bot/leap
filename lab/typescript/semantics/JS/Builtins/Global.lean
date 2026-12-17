import JS.Builtins.Registry

namespace JS.Builtins.Global
open JSString (ofString)

/-- A mutable initialized declarative global binding (§9.1.1.1). -/
def bindGlobal (global : EnvLoc) (name : String) (value : Value) : M Unit := do
  let env ← getEnv global
  setEnv global { env with vars := env.vars ++ [(name, { value := some value, mutable := true })] }

def digit (c : UInt16) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48 else if 65 ≤ n && n ≤ 90 then n - 55
  else if 97 ≤ n && n ≤ 122 then n - 87 else 36

/-- parseInt (§19.2.5), including radix conversion before digit scanning. -/
def parseInt (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let s ← toJSString call (arg args 0)
  let mut chars := s.units.dropWhile JSString.isWhiteSpaceOrLineTerminator
  let negative := chars.head? == some 45
  if negative || chars.head? == some 43 then chars := chars.drop 1
  let ri := (← toNumber call (arg args 1)).toInt32Int
  if ri != 0 && (ri < 2 || ri > 36) then return .number .nan
  let mut radix := if ri = 0 then 10 else ri.toNat
  if (ri = 0 || ri = 16) && chars.head? == some 48 &&
      (chars[1]? == some 120 || chars[1]? == some 88) then
    chars := chars.drop 2
    radix := 16
  let digits := chars.takeWhile (fun c => digit c < radix)
  if digits.isEmpty then return .number .nan
  let n := digits.foldl (fun n c => n * radix + digit c) 0
  return .number (if negative then (JS.Number.ofNat n).neg else JS.Number.ofNat n)

/-- parseFloat (§19.2.4), the longest StrDecimalLiteral scanned. -/
def parseFloat (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let s ← toJSString call (arg args 0)
  let mut body := s.units.dropWhile JSString.isWhiteSpaceOrLineTerminator
  let mut scanned : List UInt16 := []
  if body.head? == some 43 || body.head? == some 45 then
    scanned := body.take 1
    body := body.drop 1
  if body.take 8 == (ofString "Infinity").units then
    return .number (JS.Number.stringToNumber ⟨scanned ++ body.take 8⟩)
  let whole := body.takeWhile (fun c => c.toNat ≥ 48 && c.toNat ≤ 57)
  scanned := scanned ++ whole
  body := body.drop whole.length
  let mut count := whole.length
  if body.head? == some 46 then
    let fraction := (body.drop 1).takeWhile (fun c => c.toNat ≥ 48 && c.toNat ≤ 57)
    scanned := scanned ++ [46] ++ fraction
    count := count + fraction.length
    body := body.drop (fraction.length + 1)
  if count = 0 then return .number .nan
  if body.head? == some 101 || body.head? == some 69 then
    let mut exp := body.drop 1
    let mut sign : List UInt16 := []
    if exp.head? == some 43 || exp.head? == some 45 then
      sign := exp.take 1
      exp := exp.drop 1
    let digits := exp.takeWhile (fun c => c.toNat ≥ 48 && c.toNat ≤ 57)
    unless digits.isEmpty do scanned := scanned ++ body.take 1 ++ sign ++ digits
  return .number (JS.Number.stringToNumber ⟨scanned⟩)

/-- isNaN and isFinite (§19.2.2–3). -/
def predicate (finite : Bool) (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let n ← toNumber call (arg args 0)
  return .bool (if finite then n.isFinite else n.isNaN)

def builtins : List Builtin := [
  { name := "parseInt", call := fun _ => parseInt }, { name := "parseFloat", call := fun _ => parseFloat },
  { name := "isNaN", call := fun _ => predicate false }, { name := "isFinite", call := fun _ => predicate true }]

/-- Global function properties (§19.2). -/
def install (global : EnvLoc) : M Unit := do
  for (name, length) in [("parseInt", 2), ("parseFloat", 1), ("isNaN", 1), ("isFinite", 1)] do
    unless ((← getEnv global).vars.lookup name).isSome do
      bindGlobal global name (.object (← makeBuiltinFunction name name length))
end JS.Builtins.Global
