import LeapMeta
open Lean Compiler.LCNF

private def sample (scope : Name) (n : Nat) (returnParam : Bool) (type : Expr) : Decl .pure :=
  let param : FVarId := ⟨.num scope 3⟩
  let localId : FVarId := ⟨.num scope 7⟩
  { name := `sample, levelParams := [], type := .forallE .anonymous type type .default
    params := #[⟨param, `x, type, false⟩], inlineAttr? := none
    value := .code <| .let ⟨localId, `v, type, .lit (.nat n)⟩ (.return (if returnParam then param else localId)) }

run_meta do
  let nat := mkConst ``Nat
  let a := sample `_uniq 3 false nat
  let b := sample `_leap_uniq 3 false nat
  unless ← Leap.sameLCNFDecl a b do throwError "inconsistent binder renaming"
  for other in #[sample `_uniq 4 false nat, sample `_uniq 3 true nat,
      sample `_uniq 3 false (mkConst ``UInt32), { b with recursive := true }] do
    if ← Leap.sameLCNFDecl a other then throwError "different LCNF declarations compared equal"
