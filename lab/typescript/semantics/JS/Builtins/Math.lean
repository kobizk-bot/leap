import JS.Builtins.Number

namespace JS.Builtins.Math

/-- Math.abs/floor/ceil/round/trunc/sign (§21.3.2), including signed zero and ties toward +∞. -/
def exactUnary (name : String) (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let x ← toNumber call (arg args 0)
  let result := match name with
    | "abs" => x.abs
    | "floor" => x.floor
    | "ceil" => x.ceil
    | "trunc" => x.trunc
    | "sign" => x.sign
    | _ => x.round
  return .number result

/-- Math.max/min (§21.3.2.25–26) convert all arguments before testing for NaN. -/
def extremum (maximum : Bool) (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let mut numbers : List JS.Number := []
  for v in args do numbers := numbers ++ [← toNumber call v]
  let mut result := if maximum then JS.Number.negInf else JS.Number.posInf
  for x in numbers do
    if x.isNaN then return .number .nan
    if JS.Number.lessThan (if maximum then result else x) (if maximum then x else result) == some true then
      result := x
    else if x.isZero && result.isZero && (if maximum then !x.isNegative else x.isNegative) then result := x
  return .number result

/-- Math.pow (§21.3.2.27), with implementation-approximated results represented by unsupported. -/
def pow (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let x ← toNumber call (arg args 0)
  let y ← toNumber call (arg args 1)
  match JS.Number.exponentiate x y with
  | some n => return .number n
  | none => unsupported "implementation-approximated Math.pow"

/-- Math.sqrt (§21.3.2.33). -/
def sqrt (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  pure (.number (JS.Number.sqrt (← toNumber call (arg args 0))))

/-- Exact exceptional cases of the transcendental functions (§21.3.2). Every remaining result is implementation-approximated. -/
def transcendental (name : String) (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let x ← toNumber call (arg args 0)
  if x.isNaN then return .number .nan
  let negative := x.isNegative
  let zero := x.isZero
  let inf := !x.isFinite
  let one := JS.Number.equal x (.ofNat 1)
  let minusOne := JS.Number.equal x (.ofInt (-1))
  let outside := JS.Number.lessThan x (.ofInt (-1)) == some true || JS.Number.lessThan (.ofNat 1) x == some true
  let result : Option JS.Number := match name with
    | "cbrt" | "asinh" => if zero || inf then some x else none
    | "exp" => if zero then some (.ofNat 1) else if inf then some (if negative then .posZero else .posInf) else none
    | "expm1" => if zero then some x else if inf then some (if negative then .ofInt (-1) else .posInf) else none
    | "log" | "log2" | "log10" =>
      if zero then some .negInf else if negative then some .nan else if inf then some .posInf
      else if one then some .posZero else none
    | "log1p" => if zero then some x else if minusOne then some .negInf
      else if JS.Number.lessThan x (.ofInt (-1)) == some true then some .nan
      else if inf then some .posInf else none
    | "sin" | "tan" => if inf then some .nan else if zero then some x else none
    | "cos" => if inf then some .nan else if zero then some (.ofNat 1) else none
    | "asin" => if outside then some .nan else if zero then some x else none
    | "acos" => if outside then some .nan else if one then some .posZero else none
    | "atan" => if zero then some x else none
    | "sinh" => if zero || inf then some x else none
    | "cosh" => if inf then some .posInf else if zero then some (.ofNat 1) else none
    | "tanh" => if zero then some x else if inf then some (if negative then .ofInt (-1) else .ofNat 1) else none
    | "acosh" => if JS.Number.lessThan x (.ofNat 1) == some true then some .nan
      else if one then some .posZero else if inf then some .posInf else none
    | "atanh" => if outside then some .nan else if zero then some x
      else if one then some .posInf else if minusOne then some .negInf else none
    | _ => none
  match result with
  | some n => return .number n
  | none => unsupported ("implementation-approximated Math." ++ name)

/-- Math.hypot (§21.3.2.19), with infinity taking priority over NaN after all conversions. -/
def hypot (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let mut nums : List JS.Number := []
  for v in args do nums := nums ++ [← toNumber call v]
  if nums.any (fun x => !x.isFinite && !x.isNaN) then return .number .posInf
  if nums.any JS.Number.isNaN then return .number .nan
  if nums.all JS.Number.isZero then return .number .posZero
  unsupported "implementation-approximated Math.hypot"

/-- Math.atan2 (§21.3.2.8): pi-dependent results are implementation-approximated. -/
def atan2 (call : CallFn) (_this : Value) (args : List Value) : M Value := do
  let y ← toNumber call (arg args 0)
  let x ← toNumber call (arg args 1)
  if x.isNaN || y.isNaN then return .number .nan
  if y.isZero && !x.isNegative then return .number y
  if y.isFinite && !x.isFinite && !x.isNegative then
    return .number (if y.isNegative then .negZero else .posZero)
  unsupported "implementation-approximated Math.atan2"

/-- `Math.random` consumes one sample from the host's oracle. -/
def random : M Value := do
  let s ← get
  let sample := s.host.randomOracle s.host.randomCursor
  set { s with host := { s.host with randomCursor := s.host.randomCursor + 1 } }
  return .number sample.value

/-- The random result and next host state for every oracle and cursor. -/
theorem random_run (s : State) :
    random s = (.ok (.number (s.host.randomOracle s.host.randomCursor).value),
      { s with host := { s.host with randomCursor := s.host.randomCursor + 1 } }) := rfl

def transcendentals : List String := ["cbrt", "exp", "expm1", "log", "log1p", "log2", "log10",
  "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh"]

def builtins : List Builtin :=
  (["abs", "floor", "ceil", "round", "trunc", "sign"].map fun name =>
    { name := "Math." ++ name, call := fun _ => exactUnary name }) ++
  (transcendentals.map fun name => { name := "Math." ++ name, call := fun _ => transcendental name }) ++
  [{ name := "Math.max", call := fun _ => extremum true }, { name := "Math.min", call := fun _ => extremum false },
   { name := "Math.pow", call := fun _ => pow }, { name := "Math.hypot", call := fun _ => hypot },
   { name := "Math.atan2", call := fun _ => atan2 }, { name := "Math.sqrt", call := fun _ => sqrt },
   { name := "Math.random", call := fun _ _ _ _ => random }]

/-- Math (§21.3). The constants are the correctly rounded binary64 values, with bit patterns obtained from Node. -/
def install (global : EnvLoc) : M Unit := do
  let obj ← allocOrdinary
  Global.bindGlobal global "Math" (.object obj)
  for (name, bits) in [("PI",0x400921fb54442d18), ("E",0x4005bf0a8b145769), ("LN2",0x3fe62e42fefa39ef),
      ("LN10",0x40026bb1bbb55516), ("LOG2E",0x3ff71547652b82fe), ("LOG10E",0x3fdbcb7b1526e50e),
      ("SQRT2",0x3ff6a09e667f3bcd), ("SQRT1_2",0x3fe6a09e667f3bcd)] do
    defineConstant obj name (.number ⟨bits⟩)
  for name in ["abs", "floor", "ceil", "round", "trunc", "sign", "sqrt"] ++ transcendentals do
    defineMethod obj name ("Math." ++ name) 1
  for name in ["max", "min", "pow", "hypot", "atan2"] do defineMethod obj name ("Math." ++ name) 2
  defineMethod obj "random" "Math.random" 0
  defineToStringTag obj "Math"
end JS.Builtins.Math
