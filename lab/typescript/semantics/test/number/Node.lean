import JS.Number

open JS JS.Number

private def nat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"invalid natural: {s}")

private def units (s : String) : IO JSString := do
  if s.isEmpty then return ⟨[]⟩
  return ⟨← s.splitOn "," |>.mapM (fun t => return UInt16.ofNat (← nat t))⟩

private def equivalent (x y : Number) : Bool :=
  x.bits == y.bits || (x.isNaN && y.isNaN)

private def check (line : String) : IO Unit := do
  let [op, a, b, expected] := line.splitOn "\t"
    | throw (IO.userError "invalid vector")
  if op == "parse" || op == "literal" then
    let input ← units a
    let actual := if op == "parse" then stringToNumber input else ofNumericLiteral input
    unless equivalent actual ⟨UInt64.ofNat (← nat expected)⟩ do
      throw (IO.userError s!"{op} {a}: got {actual.bits}, expected {expected}")
    return
  let x := Number.mk (UInt64.ofNat (← nat a))
  if op == "string" then
    unless toJSString x == (← units expected) do
      throw (IO.userError s!"string {a}: got {(toJSString x).units}, expected {expected}")
    return
  let y := Number.mk (UInt64.ofNat (← nat b))
  let actual ← match op with
    | "pow" => pure (exponentiate x y)
    | "int32" => pure (some (toInt32 x))
    | "uint32" => pure (some (toUint32 x))
    | "round" => pure (some (round x))
    | "floor" => pure (some (floor x))
    | "ceil" => pure (some (ceil x))
    | "trunc" => pure (some (trunc x))
    | "abs" => pure (some (abs x))
    | "sign" => pure (some (sign x))
    | "not" => pure (some (bitwiseNOT x))
    | "rem" => pure (some (rem x y))
    | "shl" => pure (some (leftShift x y))
    | "shr" => pure (some (signedRightShift x y))
    | "ushr" => pure (some (unsignedRightShift x y))
    | "and" => pure (some (bitwiseAND x y))
    | "or" => pure (some (bitwiseOR x y))
    | "xor" => pure (some (bitwiseXOR x y))
    | "max" => pure (some (max x y))
    | "min" => pure (some (min x y))
    | _ => throw (IO.userError s!"unknown operation: {op}")
  if expected == "-" then
    unless actual.isNone do throw (IO.userError s!"{op} {a} {b}: expected approximation")
  else
    let e := Number.mk (UInt64.ofNat (← nat expected))
    unless actual.any (equivalent · e) do
      throw (IO.userError s!"{op} {a} {b}: got {repr actual}, expected {repr e}")

def main : IO Unit := do
  let lines := (← IO.FS.readFile "test/number/vectors.tsv").splitOn "\n" |>.filter (!·.isEmpty)
  for line in lines do check line
  IO.println s!"Node: {lines.length} vectors passed"
