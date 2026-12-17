import Lean.Elab.Command

#eval show IO Unit from do
  let (_, b) := ((1 : Nat), (2 : Nat))
  unless b > 0 do throw <| IO.userError "x"

#eval show IO Unit from do
  if #[some (1 : Nat)].any (fun | some _ => false | _ => true) then
    throw <| IO.userError "y"
