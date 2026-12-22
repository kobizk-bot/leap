import Lean

open Lean Meta Elab Tactic

namespace MetaEnvOverlay

class Tag (α : Type) where
  val : Nat

@[reducible] def tagNat : Tag Nat := ⟨1⟩
@[reducible] def tagBool : Tag Bool := ⟨2⟩
@[reducible] def tagString : Tag String := ⟨3⟩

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
  let ctx ← Simp.mkContext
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
  logInfo m!"1e next cmd: {r2}"

-- 2. `addSimpTheorem` (global & local) and `simpExtension.erase` (theorem & unfold def) in the same command.
def h (n : Nat) : Nat := n + 1
axiom h_eq (n : Nat) : h n = n

@[simp] axiom keep_or_erase (n : Nat) : n + 10 = n + 10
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
    let before1 ← simpDefault (mkApp (mkConst ``preSimp) (mkNatLit 1))
    let ePre := mkApp (mkConst ``h) (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 5))
    let rBefore ← simpDefault ePre
    simpExtension.erase (.decl ``preSimp true false)
    let rAfter ← simpDefault ePre
    let uBefore ← simpDefault (mkApp (mkConst ``unfoldMe) (mkNatLit 3))
    simpExtension.erase (.decl ``unfoldMe true false)
    let uAfter ← simpDefault (mkApp (mkConst ``unfoldMe) (mkNatLit 3))
    let _ := before1
    logInfo m!"2c erase thm: before={rBefore}, after={rAfter}; erase unfold: before={uBefore}, after={uAfter}"

-- 3. `setReducibleAttribute` / `setIrreducibleAttribute` seen by `whnf`, `whnfR`, `isDefEq`, `inferType`, `isProp`, `simp`.
def semiDef : Nat := 42
def semiProp : Prop := True
@[reducible] def redDef : Nat := 99

def wrapSemi (x : semiDef = 42) : Nat := 0
axiom semiProof : semiProp

run_meta do
  withoutModifyingEnv do
    let e := mkConst ``semiDef
    let w0 ← whnfR e
    setReducibleAttribute ``semiDef
    let w1 ← whnfR e
    let d1 ← withReducible <| isDefEq e (mkNatLit 42)
    let s1 ← simpDefault e
    logInfo m!"3a setReducible: whnfR before={w0}, after={w1}, defEqR={d1}, simp={s1}"
  withoutModifyingEnv do
    let e := mkConst ``redDef
    let w0 ← whnf e
    setIrreducibleAttribute ``redDef
    let w1 ← whnf e
    let d1 ← isDefEq e (mkNatLit 99)
    logInfo m!"3b setIrreducible: whnf before={w0}, after={w1}, defEq={d1}"
  withoutModifyingEnv do
    let p0 ← isProp (mkConst ``semiProp)
    setIrreducibleAttribute ``semiProp
    let p1 ← isProp (mkConst ``semiProp)
    logInfo m!"3c isProp: before={p0}, after={p1}"

-- 4. `addUnificationHint` seen by `isDefEq` and `Lean.Meta.simp` in the same command.
structure Box where
  x : Nat

def boxAdd (a b : Box) : Box := ⟨a.x + b.x⟩
def boxZero : Box := ⟨0⟩
def myHint (a : Box) (n : Nat) : UnificationHint :=
  { pattern := boxAdd a boxZero =?= Box.mk n
    constraints := [a =?= Box.mk n] }

def boxFun (b : Box) : Nat := b.x
axiom boxFun_eq (n : Nat) : boxFun (Box.mk n) = n

run_meta do
  withoutModifyingEnv do
    let lhs := mkApp2 (mkConst ``boxAdd) (mkApp (mkConst ``Box.mk) (mkNatLit 5)) (mkConst ``boxZero)
    let m ← mkFreshExprMVar (some (mkConst ``Nat))
    let rhs := mkApp (mkConst ``Box.mk) m
    let before ← withoutModifyingState <| isDefEq lhs rhs
    addUnificationHint ``myHint .global
    let after ← withoutModifyingState <| isDefEq lhs rhs
    logInfo m!"4 unificationHint: before={before}, after={after}"

-- 5. `addDefaultInstance` seen by `synthInstance?` in the same command.
class HasDefault (α : Type) where
  d : α

instance : HasDefault Nat := ⟨0⟩
instance : HasDefault Bool := ⟨false⟩
def defNatInst : HasDefault Nat := ⟨7⟩

run_meta do
  withoutModifyingEnv do
    addInstance ``defNatInst .global 100
    addDefaultInstance ``defNatInst 1000
    let m ← mkFreshExprMVar (some (mkSort 1))
    let r ← synthInstance? (mkApp (mkConst ``HasDefault) m)
    let mVal ← instantiateMVars m
    logInfo m!"5 defaultInstance: ok={r.isSome}, ty={mVal}"

-- 6. Nested `Simp.Methods` callback calling `addInstance` before nested `Simp.simp` (`continue_run`).
run_meta do
  withoutModifyingEnv do
    let thms ← ({} : SimpTheorems).addConst ``gStr_eq
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let target := mkApp (mkConst ``gStr) (mkStrLit "hi")
    let methods : Simp.Methods := {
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

-- 7. `addCongrTheorem` and `evalTactic` (`by simp` and `by symm`) in the same command.
def pairWrap (a b : Nat) : Nat := a + b
theorem pairWrap_congr {a a' b b' : Nat} (ha : a = a') (hb : b = b') :
    pairWrap a b = pairWrap a' b' := by
  subst ha; subst hb; rfl

def myRel (a b : Nat) : Prop := a = b
theorem myRel_symm {a b : Nat} (h : myRel a b) : myRel b a := h.symm

def runTacticOnGoal (goalTy : Expr) (tac : TSyntax `tactic) : TermElabM Bool := do
  let m ← mkFreshExprMVar goalTy
  try
    let leftover ← Tactic.run m.mvarId! (evalTactic tac)
    return leftover.isEmpty
  catch _ =>
    return false

elab "check_tactic_overlays" : command => Command.liftTermElabM do
  withoutModifyingEnv do
    -- `simpExtension.erase` seen by `evalTactic (by simp)`
    let goalTy ← mkEq (mkApp (mkConst ``unfoldMe) (mkNatLit 3)) (mkNatLit 5)
    let beforeErase ← runTacticOnGoal goalTy (← `(tactic| simp))
    simpExtension.erase (.decl ``unfoldMe true false)
    let afterErase ← runTacticOnGoal goalTy (← `(tactic| simp))
    logInfo m!"7a evalTactic simp erase: before={beforeErase}, after={afterErase}"
  withoutModifyingEnv do
    -- `@[symm]` added in same command seen by `evalTactic (by symm; exact h)`
    withLocalDeclD `h (mkApp2 (mkConst ``myRel) (mkNatLit 1) (mkNatLit 2)) fun h => do
      let goalTy := mkApp2 (mkConst ``myRel) (mkNatLit 2) (mkNatLit 1)
      let beforeSymm ← runTacticOnGoal goalTy (← `(tactic| symm; exact h))
      Symm.symmExt.add (.decl ``myRel_symm) .global
      let afterSymm ← runTacticOnGoal goalTy (← `(tactic| symm; exact h))
      logInfo m!"7b evalTactic symm: before={beforeSymm}, after={afterSymm}"

check_tactic_overlays

end MetaEnvOverlay
