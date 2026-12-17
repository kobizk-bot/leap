import Lean.Compiler.LCNF.StructProjCases
import Lean.Compiler.LCNF.Simp
import Lean.Compiler.LCNF.ToLCNF
import Lean.Compiler.LCNF.ToImpure
import Lean.Compiler.LCNF.Simp.ConstantFold
import Lean.Elab.Command

open Lean Compiler LCNF

run_meta do
  let nat := mkConst ``Nat
  let initial ← getOtherDeclBaseType ``Nat []
  unless (← baseTypeExt.find? ``Nat) == some initial do
    throwError "the computed base type was not published"
  unless (← toMonoType nat) == nat do
    throwError "unexpected initial mono type"
  withoutModifyingEnv do
    baseTypeExt.insert ``Nat erasedExpr
    unless (← getOtherDeclBaseType ``Nat []) == erasedExpr do
      throwError "the base-type lookup ignored the local entry"
    unless (← toMonoType nat) == erasedExpr do
      throwError "mono conversion ignored the local base type"
  unless (← getOtherDeclBaseType ``Nat []) == initial && (← toMonoType nat) == nat do
    throwError "the temporary base type escaped its environment"

structure CompilerFixtureBox where
  number : Nat
  flag : Bool

run_meta do
  let box := mkConst ``CompilerFixtureBox
  let nat := mkConst ``Nat
  withoutModifyingEnv do
    -- Swapping field types makes a lookup through baseTypeExt observably different.
    baseTypeExt.insert ``CompilerFixtureBox.mk <| .forallE `number (mkConst ``Bool)
      (.forallE `flag nat box .default) .default
    CompilerM.run (phase := .mono) do
      let p ← mkParam (pu := .pure) `box box false
      let field ← mkLetDecl `number nat (.proj ``CompilerFixtureBox 0 p.fvarId)
      let decl : Decl .pure := {
        name := `projectFixture, levelParams := [], type := .forallE `box box nat .default
        params := #[p], inlineAttr? := none, value := .code (.let field (.return field.fvarId)) }
      let before ← getNGen
      let result ← (StructProjCases.visitDecl decl).run
      unless (← getNGen).idx == before.idx + 4 do
        throwError "expected fresh names for both constructor binders and both field parameters"
      let .code (.cases cases) := result.value | throwError "expected case split"
      let #[.alt _ fields _] := cases.alts | throwError "expected structure fields"
      unless fields.map (·.type) == #[nat, mkConst ``Bool] do
        throwError "case fields did not come from the constructor's declaration"

run_meta do
  let nat := mkConst ``Nat
  let arrow := Expr.forallE `n nat nat .default
  for (ty, draws) in [(nat, 0), (arrow, 1), (.forallE `x nat arrow .default, 2)] do
    let before ← getNGen
    let result ← toLCNFType ty
    unless result == ty && (← getNGen).idx == before.idx + draws do
      throwError "unexpected LCNF type or fresh names for {ty}"

inductive CompilerFixtureIndexed (f : Nat → Nat) where | make
inductive CompilerFixtureFamily (f : Type → Type) where | make

run_meta do
  for (induct, arg, expectedArg, draws) in
      [(``CompilerFixtureIndexed, mkConst ``Nat.succ, anyExpr, 2),
       (``CompilerFixtureFamily, mkConst ``List [.zero], mkConst ``List [.zero], 1)] do
    let before ← getNGen
    let result ← toLCNFType (mkApp (mkConst induct) arg)
    unless result == mkApp (mkConst induct) expectedArg && (← getNGen).idx == before.idx + draws do
      throwError "unexpected LCNF argument or fresh names for {induct}"

@[noinline] def Nat.compilerFixtureConst (_ : Nat) : Nat := 17

def compilerFixtureConstFolder : Simp.ConstantFold.Folder := fun _ => return some (.lit (.nat 17))

run_meta do
  Simp.ConstantFold.registerFolder ``Nat.compilerFixtureConst ``compilerFixtureConstFolder
  let nat := mkConst ``Nat
  CompilerM.run (phase := .base) do
    let p ← mkParam (pu := .pure) `n nat false
    let result ← mkLetDecl `r nat (.const ``Nat.compilerFixtureConst [] #[.fvar p.fvarId])
    let decl : Decl .pure := {
      name := `compilerFixtureUseFolder, levelParams := [], type := .forallE `n nat nat .default
      params := #[p], inlineAttr? := none, value := .code (.let result (.return result.fvarId)) }
    let simplified ← decl.simp {}
    let .code (.let folded (.return id)) := simplified.value | throwError "expected a folded result"
    unless folded.fvarId == id && folded.value == .lit (.nat 17) do
      throwError "the registered constant folder did not run on the parameter"

run_meta withoutModifyingEnv do
  CompilerM.run (phase := .mono) do
    let nat := mkConst ``Nat
    let p ← mkParam (pu := .pure) `n nat false
    let decl : Decl .pure := {
      name := `compilerFixturePhases, levelParams := [], type := .forallE `n nat nat .default
      params := #[p], inlineAttr? := none, value := .code (.return p.fvarId) }
    let pass := Lean.Compiler.LCNF.toImpure
    let .isTrue h := decEq pass.phase.toPurity .pure | throwError "expected pure input"
    discard <| pass.run (h.symm ▸ #[decl])
    let some original ← findParam? (pu := .pure) p.fvarId | throwError "missing pure parameter"
    let some runtime ← findParam? (pu := .impure) p.fvarId | throwError "missing impure parameter"
    unless original.type == nat && runtime.type != nat do
      throwError "the pure and impure local contexts did not retain their own parameter types"

run_meta do
  let nat := mkConst ``Nat
  let body := Expr.letE .anonymous nat (.bvar 0) (.bvar 0) false
  let value := Expr.lam .anonymous nat body .default
  CompilerM.run (phase := .base) do
    let code ← toLCNF value (.forallE .anonymous nat nat .default)
    let .fun f (.return _) := code | throwError "expected a local function"
    let #[p] := f.params | throwError "expected one parameter"
    let .let d (.return id) := f.value | throwError "expected a local let"
    unless p.binderName.getPrefix == `_y && d.binderName.getPrefix == `_x && d.fvarId == id do
      throwError "anonymous source binders need fresh compiler names"

inductive CompilerFixturePayload where
  | payload : Nat → CompilerFixturePayload

run_meta withoutModifyingEnv do
  let name := ``CompilerFixturePayload.payload
  let value := Expr.lam `n (mkConst ``Nat) (mkApp (mkConst name) (.bvar 0)) .default
  let type ← Meta.inferType value
  let lower := CompilerM.run do
    let before ← getNGen
    discard <| toLCNF value type
    return (← getNGen).idx - before.idx
  modifyEnv fun env => baseTypeExt.toEnvExtension.setState env ([], {})
  let cold ← lower
  unless (← baseTypeExt.find? name).isSome do
    throwError "the constructor's base type was not cached"
  let warm ← lower
  unless cold == warm + 1 do
    throwError "lowering lost the fresh name used to compute the constructor's base type"

opaque compilerPredicateArguments (_ : Prop) (_ : Nat → Prop) (_ : Type) : Nat := 7

run_meta do
  let nat := mkConst ``Nat
  let pred := Expr.lam `n nat (mkConst ``True) .default
  let value := mkApp3 (mkConst ``compilerPredicateArguments) (mkConst ``True) pred nat
  CompilerM.run do
    let .let d (.return _) ← toLCNF value nat | throwError "expected a single call"
    let .const _ _ #[.erased, .erased, .type type] := d.value
      | throwError "expected erased predicate arguments and a retained data type"
    unless type == nat do throwError "expected Nat as the data type"

run_meta do
  let nat := mkConst ``Nat
  let arrow (name : Name) := Expr.forallE name nat nat .default
  let fType := arrow `first
  let gType := arrow `second
  let body := mkApp (.bvar 0) (mkApp (.bvar 1) (mkNatLit 0))
  let value := Expr.lam `f fType (.lam `g gType body .default) .default
  let type ← Meta.inferType value
  CompilerM.run do
    let .fun fn _ ← toLCNF value type | throwError "expected a function"
    let #[f, g] := fn.params | throwError "expected two parameters"
    let .forallE first .. := f.type | throwError "expected a function for f"
    let .forallE second .. := g.type | throwError "expected a function for g"
    unless first == second do throwError "equivalent cached parameter types carried different binder names: {first}, {second}"

run_meta withoutModifyingEnv do
  let bool := mkConst ``Bool
  let redex := mkApp (.lam `ty (.sort (.succ .zero)) (.bvar 0) .default) bool
  baseTypeExt.insert ``Bool.true redex
  CompilerM.run do
    let .let d (.return _) ← toLCNF (mkConst ``Bool.true) bool | throwError "expected a constructor call"
    unless d.type == bool do throwError "the constructor's result type has a head beta redex"
