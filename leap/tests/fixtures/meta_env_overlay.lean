import Lean

open Lean Meta Elab Tactic

namespace MetaEnvOverlay

class Tag (α : Type) where
  val : Nat

@[instance_reducible] def tagNat : Tag Nat := ⟨1⟩
@[instance_reducible] def tagBool : Tag Bool := ⟨2⟩
@[instance_reducible] def tagString : Tag String := ⟨3⟩

def g (n : Nat) : Nat := n
axiom g_eq (n : Nat) [Tag Nat] : g n = n

def gBool (b : Bool) : Bool := b
axiom gBool_eq (b : Bool) [Tag Bool] : gBool b = b

def gStr (s : String) : String := s
axiom gStr_eq (s : String) [Tag String] : gStr s = s

def simpWithConst (thmName : Name) (e : Expr) : MetaM Expr := do
  let thms ← ({} : SimpTheorems).addConst thmName
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx).1.expr

def simpDefault (e : Expr) : MetaM Expr := do
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx).1.expr

-- 1. `addInstance` (global, local, and inside `withoutModifyingEnv`) seen by `Lean.Meta.simp` in the same command.
run_meta do
  withoutModifyingEnv do
    addInstance ``tagNat .global 1000
    let s1 ← synthInstance? (mkApp (mkConst ``Tag) (mkConst ``Nat))
    let r1 ← simpWithConst ``g_eq (mkApp (mkConst ``g) (mkNatLit 3))
    logInfo m!"1a global inst: synth={s1.isSome}, simp={r1}"
  let s2 ← synthInstance? (mkApp (mkConst ``Tag) (mkConst ``Nat))
  let r2 ← simpWithConst ``g_eq (mkApp (mkConst ``g) (mkNatLit 3))
  logInfo m!"1b after rollback: synth={s2.isSome}, simp={r2}"
  withoutModifyingEnv do
    addInstance ``tagBool .local 1000
    let r3 ← simpWithConst ``gBool_eq (mkApp (mkConst ``gBool) (mkConst ``Bool.true))
    logInfo m!"1c local inst: simp={r3}"

-- Global instance persists into the next command too.
run_meta do
  addInstance ``tagNat .global 1000
  let r1 ← simpWithConst ``g_eq (mkApp (mkConst ``g) (mkNatLit 7))
  logInfo m!"1d same cmd: {r1}"

run_meta do
  let r2 ← simpWithConst ``g_eq (mkApp (mkConst ``g) (mkNatLit 7))
  let r3 ← withoutModifyingEnv do
    Attribute.erase ``tagNat `instance
    simpWithConst ``g_eq (mkApp (mkConst ``g) (mkNatLit 7))
  logInfo m!"1e next cmd: {r2}, after erase: {r3}"
  -- `addDecl` + `addInstance` in the same command seen by `Lean.Meta.simp`.
  withoutModifyingEnv do
    let declName := `MetaEnvOverlay.dynTagStr
    addDecl <| .defnDecl {
      name := declName
      levelParams := []
      type := mkApp (mkConst ``Tag) (mkConst ``String)
      value := mkApp2 (mkConst ``Tag.mk) (mkConst ``String) (mkNatLit 9)
      hints := .abbrev
      safety := .safe
    }
    setReducibleAttribute declName
    addInstance declName .global 1000
    let r4 ← simpWithConst ``gStr_eq (mkApp (mkConst ``gStr) (mkStrLit "dyn"))
    logInfo m!"1f addDecl+addInstance+simp: {r4}"

-- 2. `addSimpTheorem` (global & local) and `simpExtension` erasure (theorem & unfold def) in the same command.
def h (n : Nat) : Nat := n + 1
axiom h_eq (n : Nat) : h n = n

@[simp] def unfoldMe (n : Nat) : Nat := n + 2
@[simp] axiom preSimp (n : Nat) : h (n + 5) = 0

run_meta do
  withoutModifyingEnv do
    addSimpTheorem simpExtension ``h_eq (post := true) (inv := false) .global 1000
    let r1 ← simpDefault (mkApp (mkConst ``h) (mkNatLit 4))
    logInfo m!"2a addSimpTheorem global: {r1}"
  withoutModifyingEnv do
    addSimpTheorem simpExtension ``h_eq (post := true) (inv := false) .local 1000
    let r2 ← simpDefault (mkApp (mkConst ``h) (mkNatLit 4))
    logInfo m!"2b addSimpTheorem local: {r2}"
  withoutModifyingEnv do
    let ePre := mkApp (mkConst ``h) (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 5))
    let rBefore ← simpDefault ePre
    modifyEnv fun env => simpExtension.modifyState env (fun s => s.eraseCore (.decl ``preSimp true false))
    let rAfter ← simpDefault ePre
    let uBefore ← simpDefault (mkApp (mkConst ``unfoldMe) (mkNatLit 3))
    modifyEnv fun env => simpExtension.modifyState env (fun s => s.eraseCore (.decl ``unfoldMe true false))
    let uAfter ← simpDefault (mkApp (mkConst ``unfoldMe) (mkNatLit 3))
    logInfo m!"2c erase thm: before={rBefore}, after={rAfter}; erase unfold: before={uBefore}, after={uAfter}"

-- 3. `setReducibleAttribute` / `setIrreducibleAttribute` seen by `whnf`, `whnfR`, `isDefEq`, `inferType`, `isProp`, `simp`.
def semiDef : Nat := 42
def semiPropSort : Type := Prop
axiom pVal : semiPropSort
@[reducible] def redDef : Nat := 99
def semiFn : Type := Nat → Nat
axiom fnVal : semiFn

run_meta do
  withoutModifyingEnv do
    let e := mkConst ``semiDef
    let w0 ← whnfR e
    setReducibleAttribute ``semiDef
    let w1 ← whnfR e
    let d1 ← withReducible <| isDefEq e (mkNatLit 42)
    logInfo m!"3a setReducible: whnfR before={w0}, after={w1}, defEqR={d1}"
  withoutModifyingEnv do
    let e := mkConst ``redDef
    let w0 ← whnf e
    setIrreducibleAttribute ``redDef
    let w1 ← whnf e
    let d1 ← isDefEq e (mkNatLit 99)
    logInfo m!"3b setIrreducible: whnf before={w0}, after={w1}, defEq={d1}"
  withoutModifyingEnv do
    let p0 ← isProp (mkConst ``pVal)
    setIrreducibleAttribute ``semiPropSort
    let p1 ← isProp (mkConst ``pVal)
    let tyOk0 ← try let _ ← inferType (mkApp (mkConst ``fnVal) (mkNatLit 0)); pure true catch _ => pure false
    setIrreducibleAttribute ``semiFn
    let tyOk1 ← try let _ ← inferType (mkApp (mkConst ``fnVal) (mkNatLit 0)); pure true catch _ => pure false
    logInfo m!"3c isProp: before={p0}, after={p1}; inferType: before={tyOk0}, after={tyOk1}"
  withoutModifyingEnv do
    -- Local and global reducibility changes on an imported constant (`whnf_unchanged` fast path).
    let impExpr := mkApp (mkConst ``Bool.not) (mkConst ``Bool.true)
    let wImpR0 ← whnfR impExpr
    withOptions (fun o => o.setBool `allowUnsafeReducibility true) do
      Attribute.add ``Bool.not `reducible (← `(attr| reducible)) .local
    resetCache
    let wImpLocal ← whnfR impExpr
    setIrreducibleAttribute ``Bool.not
    let wImpIrr ← whnf impExpr
    logInfo m!"3d imported red: before={wImpR0}, localRed={wImpLocal}, irr={wImpIrr}"

-- 4. `addUnificationHint` seen by `isDefEq` in the same command.
structure Magma where
  carrier : Type
  op : carrier → carrier → carrier

def natMagma : Magma := ⟨Nat, Nat.add⟩
def magmaHint (m : Magma) : Prop := m = natMagma → m.carrier = Nat

run_meta do
  withoutModifyingEnv do
    let m ← mkFreshExprMVar (some (mkConst ``Magma))
    let lhs := mkProj ``Magma 0 m
    let rhs := mkConst ``Nat
    let before ← withoutModifyingState <| isDefEq lhs rhs
    addUnificationHint ``magmaHint .local
    let after ← withoutModifyingState <| isDefEq lhs rhs
    logInfo m!"4 unificationHint (local): before={before}, after={after}"

-- 5. `addDefaultInstance` seen by `Term.elabTerm` + `synthesizeSyntheticMVarsNoPostponing` in the same command.
class HasDefault (α : Type) where
  d : α

@[instance_reducible] def defNatInst : HasDefault Nat := ⟨7⟩
instance : HasDefault Bool := ⟨false⟩

run_meta do
  withoutModifyingEnv do
    addInstance ``defNatInst .global 100
    addDefaultInstance ``defNatInst 1000
    let (ty, val) ← Elab.Term.TermElabM.run' do
      let e ← Elab.Term.elabTerm (← `(HasDefault.d)) none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      return (← inferType e, e)
    logInfo m!"5 defaultInstance: ty={ty}, val={val}"

-- 6. Nested `Simp.Methods` callback calling `addInstance` before nested `Simp.simp` (`continue_run`).
run_meta do
  withoutModifyingEnv do
    let thms ← ({} : SimpTheorems).addConst ``gStr_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``gStr) (mkStrLit "hi")
    let baseMethods := Simp.mkDefaultMethodsCore #[]
    let methods : Simp.Methods := { baseMethods with
      pre := fun e => do
        if e.isAppOf ``gStr then
          if (← synthInstance? (mkApp (mkConst ``Tag) (mkConst ``String))).isNone then
            addInstance ``tagString .global 1000
            let r ← Simp.simp e
            return .done r
        return .continue
    }
    let (res, _) ← Simp.main target ctx (methods := methods)
    logInfo m!"6 nested callback addInstance: {res.expr}"

-- 7. `simpExtension` erasure, `addSimpCongrTheorem`, and `@[symm]` via `evalTactic` in the same command.
opaque condWrap (p : Prop) (f : p → Nat) : Nat
axiom condWrap_congr {p p' : Prop} (hp : p = p') {f : p → Nat} {f' : p' → Nat}
    (hf : ∀ h : p', f (hp ▸ h) = f' h) : condWrap p f = condWrap p' f'

def myRel (a b : Nat) : Prop := a = b
theorem myRel_symm {a b : Nat} (h : myRel a b) : myRel b a := h.symm

def runTacticOnGoal (goalTy : Expr) (tac : TSyntax `tactic) : TermElabM Bool := do
  let m ← mkFreshExprMVar goalTy
  try
    let leftover ← Tactic.run m.mvarId! (evalTactic tac)
    return leftover.isEmpty
  catch _ =>
    return false

run_meta do
  -- 7a: `simpExtension` erasure seen by `evalTactic (by simp)`
  withoutModifyingEnv do
    let goalTy ← mkEq (mkApp (mkConst ``unfoldMe) (mkNatLit 3)) (mkNatLit 5)
    let beforeErase ← Elab.Term.TermElabM.run' <| runTacticOnGoal goalTy (← `(tactic| simp))
    modifyEnv fun env => simpExtension.modifyState env (fun s => s.eraseCore (.decl ``unfoldMe true false))
    let afterErase ← Elab.Term.TermElabM.run' <| runTacticOnGoal goalTy (← `(tactic| simp))
    logInfo m!"7a evalTactic simp erase: before={beforeErase}, after={afterErase}"
  -- 7b: `@[symm]` added in same command seen by `evalTactic (by symm; exact h)`
  withoutModifyingEnv do
    withLocalDeclD `h (mkApp2 (mkConst ``myRel) (mkNatLit 1) (mkNatLit 2)) fun _ => do
      let goalTy := mkApp2 (mkConst ``myRel) (mkNatLit 2) (mkNatLit 1)
      let tac ← `(tactic| (symm; exact $(mkIdent `h)))
      let beforeSymm ← Elab.Term.TermElabM.run' <| runTacticOnGoal goalTy tac
      Attribute.add ``myRel_symm `symm (← `(attr| symm)) .global
      let afterSymm ← Elab.Term.TermElabM.run' <| runTacticOnGoal goalTy tac
      logInfo m!"7b evalTactic symm: before={beforeSymm}, after={afterSymm}"
  -- 7c: `addSimpCongrTheorem` (local) added in same command seen by `Lean.Meta.simp` and `evalTactic (by simp)`
  withoutModifyingEnv do
    addSimpTheorem simpExtension ``h_eq (post := true) (inv := false) .global 1000
    let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp (mkConst ``h) (mkNatLit 2)) (mkNatLit 2)
    let f := mkLambda `hp .default p (mkApp (mkConst ``h) (mkNatLit 3))
    let lhs := mkApp2 (mkConst ``condWrap) p f
    let rBefore ← simpDefault lhs
    addSimpCongrTheorem ``condWrap_congr .local 1000
    let rAfter ← simpDefault lhs
    let m ← mkFreshExprMVar (← mkEq lhs (mkConst ``semiDef))
    let rem ← Elab.Term.TermElabM.run' <| Tactic.run m.mvarId! (evalTactic (← `(tactic| conv => lhs; simp)))
    let convAfter ← match rem with
      | [g] => g.getType
      | _ => pure lhs
    logInfo m!"7c congr: before={rBefore}, after={rAfter}, convLhs={convAfter}"

-- 7d: Lean tactic calling `evalTactic` on `open ScopedProcNS in simp` where `ScopedProcNS` has a scoped simproc.
opaque spTarget (n : Nat) : Nat
axiom spTarget_eq : spTarget 0 = 42
namespace ScopedProcNS
scoped simproc [simp] spTargetProc (spTarget 0) := fun _ =>
  return .done { expr := mkNatLit 42, proof? := some (mkConst ``spTarget_eq) }
end ScopedProcNS

run_meta do
  withoutModifyingEnv do
    let lhs := mkApp (mkConst ``spTarget) (mkNatLit 0)
    let goalTy ← mkEq lhs (mkNatLit 42)
    let withoutOpen ← Elab.Term.TermElabM.run' <| runTacticOnGoal goalTy (← `(tactic| simp))
    let withOpen ← Elab.Term.TermElabM.run' <| runTacticOnGoal goalTy (← `(tactic| open ScopedProcNS in simp))
    logInfo m!"7d evalTactic open scoped simproc: without={withoutOpen}, with={withOpen}"

-- 7e: One `elabCommand` call on a block that declares an `@[symm]` lemma and then uses `symm` on it.
def myRel2 (a b : Nat) : Prop := a = b

elab "run_symm_block" : command => do
  let n1 := mkIdent `myRel2_symm
  let n2 := mkIdent `myRel2_use
  let c1 ← `(command| @[symm] theorem $n1 {a b : Nat} (h : myRel2 a b) : myRel2 b a := h.symm)
  let c2 ← `(command| theorem $n2 {a b : Nat} (h : myRel2 a b) : myRel2 b a := by symm; exact h)
  Elab.Command.elabCommand (mkNullNode #[c1, c2])

run_symm_block
#check @myRel2_use

end MetaEnvOverlay
