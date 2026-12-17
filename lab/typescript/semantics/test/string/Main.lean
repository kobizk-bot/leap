import JS.String
import Lean

open JS Lean

private def field {α : Type} [FromJson α] (j : Json) (name : String) : Except String α :=
  j.getObjValAs? α name

private def stringField (j : Json) (name : String) : Except String JSString := do
  let ns : List Nat ← field j name
  if ns.all (· < 65536) then
    return ⟨ns.map UInt16.ofNat⟩
  else throw s!"{name}: code unit outside UInt16"

private def check [BEq α] [Repr α] (label : String) (actual expected : α) : Except String Nat :=
  if actual == expected then pure 1 else throw s!"{label}: got {repr actual}, expected {repr expected}"

private def checkUnits (label : String) (actual : JSString) (j : Json) : Except String Nat := do
  check label (actual.units.map UInt16.toNat) (← field j label)

private def runVector (j : Json) : Except String Nat := do
  let kind : String ← field j "kind"
  match kind with
  | "encode" => checkUnits "expected" (JSString.ofString (← field j "text")) j
  | "ofNat" =>
    let text : String ← field j "n"
    let some n := text.toNat? | throw "invalid natural number"
    checkUnits "expected" (JSString.ofNat n) j
  | "decode" => check "decode" (← stringField j "s").toString (← field j "expected")
  | "codePoints" => check "codePoints" (← stringField j "s").stringToCodePoints (← field j "expected")
  | "codePointAt" =>
    let actual := (← stringField j "s").codePointAt (← field j "position")
    let expected ← j.getObjVal? "expected"
    match expected with
    | .null => check "codePointAt" actual none
    | _ => check "codePointAt" actual (some ⟨← field expected "codePoint",
        ← field expected "codeUnitCount", ← field expected "isUnpairedSurrogate"⟩)
  | "codeUnitAt" =>
    check "codeUnitAt" ((← stringField j "s").codeUnitAt? (← field j "position") |>.map UInt16.toNat)
      (← field j "expected")
  | "substring" =>
    checkUnits "expected" ((← stringField j "s").substring (← field j "start") (← field j "stop")) j
  | "compare" =>
    check "lessThan" ((← stringField j "s").lessThan (← stringField j "t")) (← field j "expected")
  | "search" =>
    let s ← stringField j "s"
    let search ← stringField j "search"
    let position : Nat ← field j "position"
    let a ← check "indexOf" (s.indexOf search position) (← field j "indexOf")
    let b ← check "lastIndexOf" (s.lastIndexOf search position) (← field j "lastIndexOf")
    let c ← check "includes" (s.includes search position) (← field j "includes")
    let d ← check "startsWith" (s.startsWith search position) (← field j "startsWith")
    let e ← check "endsWith" (s.endsWith search position) (← field j "endsWith")
    return a + b + c + d + e
  | "whitespace" =>
    let expected : List Nat ← field j "expected"
    (List.range 65536).foldlM (init := 0) fun count n => do
      let k ← check s!"whitespace U+{n}" (JSString.isWhiteSpaceOrLineTerminator (UInt16.ofNat n))
        (expected.contains n)
      return count + k
  | "trim" =>
    let s ← stringField j "s"
    let a ← checkUnits "trim" s.trim j
    let b ← checkUnits "trimStart" s.trimStart j
    let c ← checkUnits "trimEnd" s.trimEnd j
    return a + b + c
  | "arrayIndex" => check "arrayIndex" (← stringField j "s").isArrayIndex? (← field j "expected")
  | "append" =>
    let s ← stringField j "s"
    let t ← stringField j "t"
    let a ← checkUnits "expected" (s ++ t) j
    let b ← check "append length" (s ++ t).length (s.length + t.length)
    return a + b
  | _ => throw s!"unknown vector kind: {kind}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: lake env lean --run test/string/Main.lean VECTORS.jsonl")
  IO.FS.withFile path .read fun handle => do
    let mut vectors := 0
    let mut assertions := 0
    repeat
      let line ← handle.getLine
      if line.isEmpty then break
      vectors := vectors + 1
      match Json.parse line >>= runVector with
      | .ok count => assertions := assertions + count
      | .error message => throw (IO.userError s!"vector {vectors}: {message}")
    IO.println s!"Passed {vectors} vectors, {assertions} assertions."
