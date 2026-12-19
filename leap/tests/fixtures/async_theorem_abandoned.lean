module
public meta import Lean.Elab.Tactic.BuiltinTactic
import all Lean.ExtraModUses
public meta import Lean.Util.CollectAxioms
public section

/-! An asynchronous theorem whose proof never reaches `commitConst` (a type that is not a proposition; universe
parameters its signature lacks; a runtime error) keeps its committed signature and its attributes: `#check` shows it,
`findConstVal?` gives it, `find?` gives `mkFallbackConstInfo`, and the kernel has no declaration, so `collectAxioms`
finds none and a later proof using it fails there, its error before the next command's messages. -/

open Lean

theorem asyncAbandonedType : Nat := 7

#check asyncAbandonedType

run_meta do
  let env ← getEnv
  let some sig := env.findConstVal? ``asyncAbandonedType | logInfo "no signature"
  logInfo m!"signature {sig.levelParams} {sig.type}"
  let some (.thmInfo t) := env.find? ``asyncAbandonedType | logInfo "no theorem"
  logInfo m!"theorem {t.levelParams} {t.type} {t.value}"
  logInfo m!"axioms {← collectAxioms ``asyncAbandonedType}"
  let some a := (env.findTask ``asyncAbandonedType).get | logInfo "no task"
  logInfo m!"task {a.sig.get.type} {repr a.kind} {a.toConstantInfo.type}"
  logInfo m!"kernel {env.constants.contains ``asyncAbandonedType}"

universe u

theorem asyncAbandonedLevels : True := (fun (_ : Type u) => True.intro) (ULift.{u} Unit)

#check asyncAbandonedLevels

open Lean Elab Term in
elab "depthAtMissing" : term => throwMaxRecDepthAt .missing

theorem asyncAbandonedRuntime : True := depthAtMissing

#check asyncAbandonedRuntime

@[deprecated "bad" (since := "2025-01-01")] theorem asyncAbandonedDeprecated : Nat := 7

#check (asyncAbandonedDeprecated)

@[elab_as_elim] theorem asyncAbandonedElim : Nat := 7

@[scoped coe_decl] theorem asyncAbandonedScoped : Nat := 7

theorem asyncAbandonedSignature.{v} : True := by
  let _ := Type v
  trivial

run_meta do
  let env ← getEnv
  let some sig := env.findConstVal? ``asyncAbandonedSignature | logInfo "no signature"
  logInfo m!"signature {sig.levelParams} {sig.type}"
  let some (.thmInfo t) := env.find? ``asyncAbandonedSignature | logInfo "no theorem"
  logInfo m!"theorem {t.levelParams} {t.type} {t.value}"

theorem asyncAbandonedUse : asyncAbandonedType = asyncAbandonedType := rfl

-- The linters wait for the kernel's refusals: a refused declaration's `defProp` and unused variables are not reported.
def asyncAbandonedDefRefused : asyncAbandonedType = asyncAbandonedType := rfl

def asyncAbandonedDefChecked : (1 : Nat) = 1 := rfl

theorem asyncAbandonedLinted (h : True) : True := by
  run_tac Lean.logWarning "proof warning"
  exact asyncAbandonedLevels

#check Nat

-- Without `Elab.async`, linters run in place, before the proof's kernel check: they report its unused variable.
set_option Elab.async false

set_option Elab.async true in
theorem asyncAbandonedLintedInPlace (h : True) : True := asyncAbandonedLevels

def asyncAbandonedDefInPlace : asyncAbandonedType = asyncAbandonedType := rfl
