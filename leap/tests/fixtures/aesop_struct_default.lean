module
public import Aesop
public meta import Lean.Elab.Declaration
@[expose] public section

/-! A structure's default field filled by `aesop` over the instance's locals, elaborated natively and by Lean's
`elabDeclaration` as Lean code (Mathlib's `suppress_compilation`). Lean's declaration elaborator binds the definition's
own local (`withAuxDecl`, with its full name, and no local instance); the goal Lean code gets back from the native
tactic runner has it with that name, so `instantiateMVars` on the goal keeps its local context, and instance search in
the body does not find the instance being defined. -/

open Lean Elab Command

class Nrm (E : Type) where
  nrm : E → Nat

class Dst (E : Type) where
  dst : E → E → Nat

class NrmDst (E : Type) extends Nrm E, Dst E where
  dst := fun x y => nrm x + nrm y
  dst_eq : ∀ x y, dst x y = nrm x + nrm y := by aesop

structure Hom (E F : Type) where
  toFun : E → F

variable {E F G : Type} [Nrm E] [Nrm F] [Nrm G] (f g : Hom E F) (h : Hom F G)

namespace Hom

instance instNrm : Nrm (Hom E F) := ⟨fun _ => 0⟩

@[aesop norm unfold]
def dstOf (_ : Nrm E) (_ : Nrm F) : Hom E F → Hom E F → Nat := fun x y => Nrm.nrm x + Nrm.nrm y

instance instDst : Dst (Hom E F) := ⟨dstOf ‹_› ‹_›⟩

instance instNrmDst : NrmDst (Hom E F) where

set_option hygiene false in
run_cmd elabDeclaration (← `(instance instNrmDstLean : NrmDst (Hom E F) where))

set_option hygiene false in
run_cmd elabDeclaration (← `(def nrmSelf (x : Hom E F) : Nat := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).instantiateMVars
  exact Nrm.nrm x))

example (x : Hom E F) : nrmSelf x = 0 := rfl

class Normable (α : Type) where
  bound : Nat

instance instNormable [Nrm E] : Normable E := ⟨0⟩

set_option hygiene false in
run_cmd elabDeclaration (← `(instance instNormableHom : Normable (Hom E F) := by infer_instance))

example : (instNormableHom : Normable (Hom E F)).bound = 0 := rfl

end Hom
