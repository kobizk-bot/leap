/-
Stock Lean 4.36 reference check for `tests/unit/model_tests.rs` and
`tests/unit/parse/query.rs`. Run with:
  elan run leanprover/lean4:v4.36.0 lean --run kernel/tests/stock-defeq-lambdas.lean
`tests/unit/parse/query.rs` matches this file on every tested pair in both
orders, including `etaIll` vs `BoundaryFamily`, domain mismatch, two-level
lambda against neutral, and a neutral whose type unfolds to a `Π`.
-/
import Lean
open Lean

def main : IO Unit := do
  let mut env ← mkEmptyEnvironment
  let type0 := Expr.sort Level.one
  let a := Expr.const `BoundaryA []
  let b := Expr.const `BoundaryB []
  let az := Expr.const `BoundaryZero []
  let ao := Expr.const `BoundaryOne []
  let family := Expr.const `BoundaryFamily []
  let familyType := Expr.forallE `x a type0 .default
  let aToA := Expr.forallE `x a a .default
  let aToAToA := Expr.forallE `x a aToA .default
  let gAx := Expr.const `BoundaryG []
  let h2Ax := Expr.const `BoundaryH2 []
  for (n, ty) in [
    (`BoundaryA, type0),
    (`BoundaryB, type0),
    (`BoundaryZero, a),
    (`BoundaryOne, a),
    (`BoundaryFamily, familyType),
    (`BoundaryG, aToA),
    (`BoundaryH2, aToAToA)
  ] do
    let decl := Declaration.axiomDecl { name := n, levelParams := [], type := ty, isUnsafe := false }
    match env.addDeclCore 0 0 decl none with
    | .ok e => env := e
    | .error _ => throw <| IO.userError s!"addDecl failed for {n}"

  -- Definition alias `BoundaryAlias := BoundaryA → Type` and neutral `BoundaryFAlias : BoundaryAlias`.
  let aliasDecl := Declaration.defnDecl {
    name := `BoundaryAlias
    levelParams := []
    type := Expr.sort (Level.succ Level.one)
    value := familyType
    hints := .regular 1
    safety := .safe
  }
  match env.addDeclCore 0 0 aliasDecl none with
  | .ok e => env := e
  | .error _ => throw <| IO.userError "addDecl failed for BoundaryAlias"
  let fAliasDecl := Declaration.axiomDecl {
    name := `BoundaryFAlias
    levelParams := []
    type := Expr.const `BoundaryAlias []
    isUnsafe := false
  }
  match env.addDeclCore 0 0 fAliasDecl none with
  | .ok e => env := e
  | .error _ => throw <| IO.userError "addDecl failed for BoundaryFAlias"
  let fAlias := Expr.const `BoundaryFAlias []

  -- Pair 1 and nested pair 2 (matching `model_tests.rs` and `parse/query.rs`).
  let fibre := Expr.app family (Expr.bvar 0)
  let inner := Expr.lam `y fibre ao .default
  let left := Expr.lam `x a (Expr.app inner az) .default
  let right := Expr.lam `x a ao .default
  let nestedLeft := Expr.lam `z a left .default
  let nestedRight := Expr.lam `z a right .default

  -- Eta-variant control: `fun x : BoundaryA => (fun _ : F x => F x) BoundaryZero` vs `F`.
  let etaInner := Expr.lam `_ fibre (Expr.app family (Expr.bvar 1)) .default
  let etaIll := Expr.lam `x a (Expr.app etaInner az) .default
  let etaCtrl := Expr.lam `x a fibre .default

  -- Additional eta checks: domain mismatch, two-level lambda vs neutral, whnf-to-Pi neutral.
  let etaDomMismatch := Expr.lam `_ b az .default
  let etaTwoLevel := Expr.lam `x a (Expr.lam `y a (Expr.app (Expr.app h2Ax (Expr.bvar 1)) (Expr.bvar 0)) .default) .default
  let etaWhnfPi := Expr.lam `x a (Expr.app fAlias (Expr.bvar 0)) .default

  let expectCheck (label : String) (e : Expr) (wantOk : Bool) : IO Unit := do
    let gotOk := match Kernel.check env {} e with | .ok _ => true | .error _ => false
    if gotOk != wantOk then
      throw <| IO.userError s!"check {label}: expected ok={wantOk}, got ok={gotOk}"
  let expectDefEq (label : String) (e1 e2 : Expr) (want : Bool) : IO Unit := do
    match Kernel.isDefEq env {} e1 e2 with
    | .ok b =>
      if b != want then
        throw <| IO.userError s!"isDefEq {label}: expected {want}, got {b}"
    | .error _ =>
      throw <| IO.userError s!"isDefEq {label}: unexpected kernel error"

  expectCheck "right" right true
  expectCheck "left" left false
  expectCheck "nestedRight" nestedRight true
  expectCheck "nestedLeft" nestedLeft false
  expectDefEq "left vs right" left right true
  expectDefEq "right vs left" right left true
  expectDefEq "nestedLeft vs nestedRight" nestedLeft nestedRight true
  expectDefEq "nestedRight vs nestedLeft" nestedRight nestedLeft true

  expectCheck "etaCtrl" etaCtrl true
  expectCheck "etaIll" etaIll false
  expectDefEq "etaCtrl vs F" etaCtrl family true
  expectDefEq "F vs etaCtrl" family etaCtrl true
  expectDefEq "etaIll vs F" etaIll family true
  expectDefEq "F vs etaIll" family etaIll true

  expectCheck "etaDomMismatch" etaDomMismatch true
  expectDefEq "etaDomMismatch vs G" etaDomMismatch gAx false
  expectDefEq "G vs etaDomMismatch" gAx etaDomMismatch false
  expectCheck "etaTwoLevel" etaTwoLevel true
  expectDefEq "etaTwoLevel vs H2" etaTwoLevel h2Ax true
  expectDefEq "H2 vs etaTwoLevel" h2Ax etaTwoLevel true
  expectCheck "etaWhnfPi" etaWhnfPi true
  expectDefEq "etaWhnfPi vs FAlias" etaWhnfPi fAlias true
  expectDefEq "FAlias vs etaWhnfPi" fAlias etaWhnfPi true
  IO.println "stock-defeq-lambdas: all assertions passed"
