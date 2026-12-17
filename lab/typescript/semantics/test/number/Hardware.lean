import JS.Number

open JS JS.Number

private def equivalent (x : Number) (bits : UInt64) : Bool :=
  x.bits == bits || (x.isNaN && (Number.mk bits).isNaN)

private def checkBinary (name : String) (op : Number → Number → Number)
    (hardware : Float → Float → Float) (a b : UInt64) : IO Unit := do
  let actual := op ⟨a⟩ ⟨b⟩
  let expected := (hardware (Float.ofBits a) (Float.ofBits b)).toBits
  unless equivalent actual expected do
    throw (IO.userError s!"{name}: {a}, {b}: got {actual.bits}, expected {expected}")

private def checkPair (a b : UInt64) : IO Unit := do
  checkBinary "add" add (· + ·) a b
  checkBinary "sub" sub (· - ·) a b
  checkBinary "mul" mul (· * ·) a b
  checkBinary "div" div (· / ·) a b

private def checkSqrt (a : UInt64) : IO Bool := do
  let x := sqrt ⟨a⟩
  unless equivalent x (Float.sqrt (Float.ofBits a)).toBits do
    throw (IO.userError s!"sqrt: {a}: got {x.bits}")
  return true

private def checkRoundTrip (a : UInt64) : IO Unit := do
  let x := Number.mk a
  match x.toRat? with
  | none => pure ()
  | some r =>
    let expected := if x.isZero then 0 else a
    unless (ofRat r).bits == expected do
      throw (IO.userError s!"rational round-trip {a}")

private def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

private def edges : Array UInt64 := #[
  0, 0x8000000000000000, 1, 2, 3, 0x8000000000000001,
  0xfffffffffffff, 0x10000000000000, 0x10000000000001,
  0x800fffffffffffff, 0x8010000000000000,
  0x3ca0000000000000, 0x3cb0000000000000, 0x3fe0000000000000,
  0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001,
  0x3ff0000000000002, 0x3ff8000000000000, 0x4000000000000000, 0xbff0000000000000,
  0x433fffffffffffff, 0x4340000000000000, 0x4340000000000001,
  0x7c80000000000000, 0x7c90000000000000, 0xfc90000000000000,
  0x7fdfffffffffffff, 0x7fe0000000000000, 0x7feffffffffffffe,
  0x7fefffffffffffff, 0xffefffffffffffff,
  0x7ff0000000000000, 0xfff0000000000000,
  0x7ff0000000000001, 0x7ff8000000000000, 0xfff8000000000042]

def main : IO Unit := do
  let mut sqrtCount := 0
  for a in edges do
    checkRoundTrip a
    if ← checkSqrt a then sqrtCount := sqrtCount + 1
    for b in edges do checkPair a b
  let mut state : UInt64 := 0x9e3779b97f4a7c15
  for _ in [:100000] do
    state := next state
    let a := state
    state := next state
    checkPair a state
    checkRoundTrip a
    if ← checkSqrt a then sqrtCount := sqrtCount + 1
    if ← checkSqrt (a ||| 0x8000000000000000) then sqrtCount := sqrtCount + 1
  IO.println s!"hardware: {100000 + edges.size * edges.size} cases per binary operation (100000 random); sqrt: {sqrtCount} results checked"
