import CompPoly.OutParamCoeMPrelude
import Lean.Meta.Basic

open Lean Meta

def borrowAddWithCoeM (n : Nat) : UInt8 := UInt8.ofNat (HAdd.hAdd n 7)

#eval show MetaM Unit from do
  let check (nm : Name) (expected : Bool) : MetaM Unit := do
    let some val := (← getConstInfo nm).value? | throwError "missing value for {nm}"
    let some add := val.find? (·.isAppOfArity ``HAdd.hAdd 6) | throwError "missing HAdd.hAdd in {nm}"
    let actual := add.getAppArgs[2]!.isMData
    if actual != expected then
      throwError "{nm}: expected borrowed MData = {expected}, got {actual} ({repr add.getAppArgs[2]!})"
  check ``borrowAdd true
  check ``borrowAddWithCoeM false
