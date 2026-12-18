import Layered.Nbe.Motives
import Layered.Nbe.Sound.MetaleanHelpers
import Metalean.Typing.InstLevel

/-!
# Concrete Non-Vacuity Witness for `WorldAgreesC`

Constructs a concrete physical world `witnessWorld`, generation context `witnessGen`,
footprint root `witnessKeys`, and logical world `witnessLogicalWorld` for the three-declaration
trace:
1. `axiom P : Prop` (ID `1#u32`)
2. `def idProp (x : Prop) : Prop := x` (ID `2#u32`)
3. `def D : Prop := idProp P` (ID `3#u32`)

and proves `witness_worldAgreesC : WorldAgreesC witnessWorld witnessGen witnessKeys witnessLogicalWorld`
(plus `witness_D_defeq_P : env3[.nil] ⊢ D ≡ P : Prop`) with zero `sorry` and zero
custom axioms, discharging the non-vacuity requirement on `WorldAgreesC`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings)

namespace Layered.Nbe.Witness

/-! ### 1. Metalean Environment `E₃` (`PUnit`, `axiom P : Prop`, `def idProp`, `def D`) -/

abbrev sig0 : Sigs := Metalean.Checker.Value.punitSigs
abbrev sig1 : Sigs := sig0.snoc (.const .axiom 0)
abbrev sig2 : Sigs := sig1.snoc (.const .def 0)
abbrev sig3 : Sigs := sig2.snoc (.const .def 0)

abbrev env0 : Env sig0 := Metalean.Checker.Value.punitEnv

def env1 : Env sig1 := env0.snoc (.axiom (.sort .zero))

def idPropTy (ζ : Sigs) : Expr ζ 0 0 := .forallE (.sort .zero) (.sort .zero)
def idPropVal (ζ : Sigs) : Expr ζ 0 0 := .lam (.sort .zero) (.var ⟨0, by decide⟩)

def env2 : Env sig2 := env1.snoc (.def (idPropTy sig1) (idPropVal sig1))

def headP1 : Head sig1 (.const .axiom 0) := Head.here
def headP2 : Head sig2 (.const .axiom 0) := Head.there headP1
def headP3 : Head sig3 (.const .axiom 0) := Head.there headP2

def headId2 : Head sig2 (.const .def 0) := Head.here
def headId3 : Head sig3 (.const .def 0) := Head.there headId2

def headD3 : Head sig3 (.const .def 0) := Head.here

abbrev ls0 : Fin 0 → Level 0 := fun i => i.elim0

def dVal2 : Expr sig2 0 0 := .app (.const headId2 ls0) (.const headP2 ls0)
def dVal3 : Expr sig3 0 0 := .app (.const headId3 ls0) (.const headP3 ls0)

def env3 : Env sig3 := env2.snoc (.def (.sort .zero) dVal2)

def pre03 : env0.as ⟶ env3.as :=
  Env.Prefix.step (.step (.step .refl))

theorem env0_wf : EnvWF env0 := Metalean.Checker.Value.punitEnv_wf

theorem env1_wf : EnvWF env1 :=
  .snoc env0_wf (.axiom ⟨Level.zero.succ, .sortDF⟩)

theorem env2_wf : EnvWF env2 := by
  refine .snoc env1_wf (.def ?_ ?_)
  · exact ⟨Level.zero.succ.imax Level.zero.succ, .forallEDF .sortDF .sortDF .sortDF⟩
  · have hv := Defeq.var (E := env1)
      (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig1 0 0 0).snoc (.sort .zero))
      (v := (⟨0, by decide⟩ : Var 1)) .sortDF
    exact .lamDF .sortDF .sortDF .sortDF hv hv

private theorem env2_idProp_ty : env2[(Metalean.Ctx.nil : Metalean.Ctx sig2 0 0 0)] ⊢
    .const headId2 ls0 : idPropTy sig2 := by
  have hty : Expr.wkClosed (n := 0) ((env2.get headId2).constType{ls0}) = idPropTy sig2 := rfl
  have hc := Defeq.constDF (E := env2) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig2 0 0 0))
    (η := headId2) (ls := ls0) (l := Level.zero.succ.imax Level.zero.succ)
    (by rw [hty]; exact .forallEDF .sortDF .sortDF .sortDF)
  rwa [hty] at hc

private theorem env2_P_ty : env2[(Metalean.Ctx.nil : Metalean.Ctx sig2 0 0 0)] ⊢
    .const headP2 ls0 : .sort .zero := by
  have hty : Expr.wkClosed (n := 0) ((env2.get headP2).constType{ls0}) = .sort .zero := rfl
  have hc := Defeq.constDF (E := env2) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig2 0 0 0))
    (η := headP2) (ls := ls0) (l := Level.zero.succ) (by rw [hty]; exact .sortDF)
  rwa [hty] at hc

theorem env3_wf : EnvWF env3 := by
  refine .snoc env2_wf (.def ⟨Level.zero.succ, .sortDF⟩ ?_)
  exact Defeq.appDF .sortDF .sortDF env2_idProp_ty env2_P_ty .sortDF

private theorem env3_P_constType :
    Expr.wkClosed (n := 0) ((env3.get headP3).constType{ls0}) = .sort .zero := rfl

private theorem env3_idProp_constType :
    Expr.wkClosed (n := 0) ((env3.get headId3).constType{ls0}) = idPropTy sig3 := rfl

private theorem env3_idProp_defValue :
    Expr.wkClosed (n := 0) ((env3.get headId3).defValue{ls0}) = idPropVal sig3 := rfl

private theorem env3_D_constType :
    Expr.wkClosed (n := 0) ((env3.get headD3).constType{ls0}) = .sort .zero := rfl

private theorem env3_D_defValue :
    Expr.wkClosed (n := 0) ((env3.get headD3).defValue{ls0}) = dVal3 := by
  exact congrArg₂ Expr.app (congrArg (Expr.const headId3) (funext fun i => i.elim0))
    (congrArg (Expr.const headP3) (funext fun i => i.elim0))

private theorem env3_P_ty : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
    .const headP3 ls0 : .sort .zero := by
  have hc := Defeq.constDF (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
    (η := headP3) (ls := ls0) (l := Level.zero.succ) (by rw [env3_P_constType]; exact .sortDF)
  rwa [env3_P_constType] at hc

private theorem env3_idProp_ty : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
    .const headId3 ls0 : idPropTy sig3 := by
  have hc := Defeq.constDF (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
    (η := headId3) (ls := ls0) (l := Level.zero.succ.imax Level.zero.succ)
    (by rw [env3_idProp_constType]; exact .forallEDF .sortDF .sortDF .sortDF)
  rwa [env3_idProp_constType] at hc

private theorem env3_D_ty : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
    .const headD3 ls0 : .sort .zero := by
  have hc := Defeq.constDF (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
    (η := headD3) (ls := ls0) (l := Level.zero.succ) (by rw [env3_D_constType]; exact .sortDF)
  rwa [env3_D_constType] at hc

private theorem env3_idProp_val_ty : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
    idPropVal sig3 : idPropTy sig3 := by
  have hv := Defeq.var (E := env3)
    (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0).snoc (.sort .zero))
    (v := (⟨0, by decide⟩ : Var 1)) .sortDF
  exact .lamDF .sortDF .sortDF .sortDF hv hv

private theorem env3_dVal_ty : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
    dVal3 : .sort .zero :=
  Defeq.appDF .sortDF .sortDF env3_idProp_ty env3_P_ty .sortDF

/-! ### 2. Physical World, Generation Context, and `BindingTable` -/

def occP : Occurrence := ⟨0, 0, 0⟩
def occId : Occurrence := ⟨0, 1, 0⟩
def occD : Occurrence := ⟨0, 2, 0⟩

def witnessNodes : Nat → Option expr_ast.Node
  | 0 => some (.«Sort» 0#u32)
  | 1 => some (.Bound 0#u32)
  | 2 => some (.Pi 0#u32 0#u32)
  | 3 => some (.Lam 0#u32 1#u32)
  | 4 => some (.Const 1#u32 none)
  | 5 => some (.Const 2#u32 none)
  | 6 => some (.App 5#u32 4#u32)
  | _ => none

def witnessSrcLevels : Nat → Option level_ast.Univ
  | 0 => some .Zero
  | _ => none

def witnessLevels (l : Std.U32) : Option Lvl :=
  if l = 0#u32 then some .zero else none

def declP : DeclInfo :=
  { params := List.nil, ty := 0#u32, kind := .Axiom, unsafe_ := false, partial_ := false }

def declId : DeclInfo :=
  { params := List.nil, ty := 2#u32, kind := .Definition 3#u32 (.Regular 1#u32),
    unsafe_ := false, partial_ := false }

def declD : DeclInfo :=
  { params := List.nil, ty := 0#u32, kind := .Definition 6#u32 (.Regular 2#u32),
    unsafe_ := false, partial_ := false }

def witnessDecl (n : Std.U32) : Option DeclInfo :=
  if n = 1#u32 then some declP
  else if n = 2#u32 then some declId
  else if n = 3#u32 then some declD
  else none

def emptyKnown : nbe.Known :=
  { nat := none, nat_zero := none, nat_succ := none, string := none, string_of_list := none,
    char_ := none, char_of_nat := none, list := none, list_nil := none, list_cons := none,
    bool_true := none, bool_false := none, eager_reduce := none, and := none }

def witnessWorld : World where
  node e := witnessNodes e.val
  srcLevel l := witnessSrcLevels l.val
  level := witnessLevels
  decl := witnessDecl
  known := emptyKnown
  natOp _ := none
  authorized _ := False

def witnessGen : GenContextC where
  resolve _ := none
  domainOnly _ _ := rfl
  injective _ _ _ h := by cases h

def witnessKeys (n : Std.U32) : Prop := n = 1#u32 ∨ n = 2#u32 ∨ n = 3#u32

def witnessCoord (o : Occurrence) : Option (RoleCoord (ζ := sig3)) :=
  if o = occP then some (.const .axiom 0 headP3)
  else if o = occId then some (.const .def 0 headId3)
  else if o = occD then some (.const .def 0 headD3)
  else none

private theorem witnessCoord_cases {o : Occurrence} {rc : RoleCoord (ζ := sig3)}
    (h : witnessCoord o = some rc) :
    (o = occP ∧ rc = .const .axiom 0 headP3) ∨
    (o = occId ∧ rc = .const .def 0 headId3) ∨
    (o = occD ∧ rc = .const .def 0 headD3) := by
  unfold witnessCoord at h
  by_cases hp : o = occP
  · rw [ite_eq_left hp] at h; exact Or.inl ⟨hp, Option.some.inj h.symm⟩
  · rw [ite_eq_right hp] at h
    by_cases hi : o = occId
    · rw [ite_eq_left hi] at h; exact Or.inr (Or.inl ⟨hi, Option.some.inj h.symm⟩)
    · rw [ite_eq_right hi] at h
      by_cases hd : o = occD
      · rw [ite_eq_left hd] at h; exact Or.inr (Or.inr ⟨hd, Option.some.inj h.symm⟩)
      · rw [ite_eq_right hd] at h; cases h

def witnessBinding : BindingTable env3 pre03 where
  resolve n :=
    if n = 1#u32 then some occP
    else if n = 2#u32 then some occId
    else if n = 3#u32 then some occD
    else none
  coord := witnessCoord
  indDecor _ := none
  coordInj o₁ o₂ rc h₁ h₂ := by
    rcases witnessCoord_cases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases witnessCoord_cases h₂ with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    all_goals first
      | rfl
      | (have hidx := congrArg RoleCoord.entryIndex heq
         simp [RoleCoord.entryIndex, headP3, headP2, headP1, headId3, headId2, headD3,
           Head.position, sig0, sig1, sig2, Metalean.Checker.Value.punitSigs, Sigs.length] at hidx)
  seedPriv o rc h := by
    have hpos : ((Head.here : Head sig0 (.inductive Metalean.Checker.Value.PUnit.sig)).map
        pre03.sigs).position = 0 := by decide
    rw [hpos]
    rcases witnessCoord_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [RoleCoord.entryIndex, headP3, headP2, headP1, headId3, headId2, headD3,
        Head.position, sig0, sig1, sig2, Metalean.Checker.Value.punitSigs, Sigs.length]
  support _ := none

def witnessLogicalWorld : LogicalWorld where
  ζ := sig3
  E := env3
  hE := env3_wf
  pre := pre03
  B := witnessBinding
  nodes := witnessNodes
  srcLevels := witnessSrcLevels
  ps := List.nil
  hnodup := .nil
  unsafe_ := false
  partial_ := false

/-! ### 3. Concrete Non-Vacuity Proof of `WorldAgreesC` -/

private theorem denoteCoord_const_nil {ℓ : Nat} {k : ConstKind} (η : Head sig3 (.const k 0)) :
    denoteCoord env3 witnessBinding (.const k 0 η) (List.nil : List (Level ℓ)) =
      some (.const η fun i => i.elim0) := by
  simp only [denoteCoord, Leap.EndStatement.listToFinFun, List.length_nil, ↓reduceDIte,
    Option.map_some, Option.some.injEq]
  congr 1; funext i; exact i.elim0

private theorem denote_prop :
    ExprDenotes env3 .all witnessBinding witnessNodes witnessSrcLevels List.nil .nil .nil
      (fun _ => none) 0#u32 (.sort .zero) :=
  .sort rfl ⟨.zero, .zero rfl, rfl⟩

private theorem projTele_prop :
    ExprProjTeleOK env3 witnessBinding witnessNodes 0#u32 (.sort .zero : Expr sig3 0 0) :=
  .sort rfl

private theorem denote_idPropTy :
    ExprDenotes env3 .all witnessBinding witnessNodes witnessSrcLevels List.nil .nil .nil
      (fun _ => none) 2#u32 (idPropTy sig3) :=
  .pi rfl denote_prop (.sort rfl ⟨.zero, .zero rfl, rfl⟩)

private theorem projTele_idPropTy :
    ExprProjTeleOK env3 witnessBinding witnessNodes 2#u32 (idPropTy sig3) :=
  .pi rfl projTele_prop (.sort rfl)

private theorem denote_idPropVal :
    ExprDenotes env3 .all witnessBinding witnessNodes witnessSrcLevels List.nil .nil .nil
      (fun _ => none) 3#u32 (idPropVal sig3) :=
  .lam rfl denote_prop (.bound (by decide : (0#u32).val < 1) rfl)

private theorem projTele_idPropVal :
    ExprProjTeleOK env3 witnessBinding witnessNodes 3#u32 (idPropVal sig3) :=
  .lam rfl projTele_prop (.bound rfl)

private theorem denote_dVal :
    ExprDenotes env3 .all witnessBinding witnessNodes witnessSrcLevels List.nil .nil .nil
      (fun _ => none) 6#u32 dVal3 := by
  have h5 : ExprDenotes env3 .all witnessBinding witnessNodes witnessSrcLevels List.nil .nil .nil
      (fun _ => none) 5#u32 (.const headId3 ls0) :=
    .const rfl (occ := occId) (rc := .const .def 0 headId3)
      (by simp [witnessBinding]) (by simp [witnessBinding, witnessCoord, occP, occId, occD])
      (ls := List.nil) (by simp [Leap.EndStatement.UniverseArgs.toList])
      (denoteCoord_const_nil headId3)
  have h4 : ExprDenotes env3 .all witnessBinding witnessNodes witnessSrcLevels List.nil .nil .nil
      (fun _ => none) 4#u32 (.const headP3 ls0) :=
    .const rfl (occ := occP) (rc := .const .axiom 0 headP3)
      (by simp [witnessBinding]) (by simp [witnessBinding, witnessCoord, occP, occId, occD])
      (ls := List.nil) (by simp [Leap.EndStatement.UniverseArgs.toList])
      (denoteCoord_const_nil headP3)
  exact .app rfl h5 h4

private theorem projTele_dVal :
    ExprProjTeleOK env3 witnessBinding witnessNodes 6#u32 dVal3 :=
  .app rfl (.const rfl) (.const rfl)

private theorem inst_empty_levels {k : ConstKind} {ℓ : Nat} (η : Head sig3 (.const k 0))
    (lf : Param 0 → Level ℓ) :
    (Expr.const (n := 0) η ls0).instL lf = .const η (fun i => i.elim0) :=
  congrArg (Expr.const η) (funext fun i => i.elim0)

private theorem rowReads_P : RowReadsAsC witnessLogicalWorld declP occP := by
  refine ⟨.const .axiom 0 headP3, .nil, .sort .zero, Level.zero.succ,
    by simp [witnessLogicalWorld, witnessBinding, witnessCoord, occP, occId, occD],
    denote_prop, projTele_prop, .sortDF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    have hnil : ls = List.nil := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨.const headP3 (fun i => i.elim0), denoteCoord_const_nil headP3, ?_⟩
    let lf : Param declP.params.length → Level ℓ := fun i => ([] : List (Level ℓ))[i.val]'(by omega)
    have hinst := env3_P_ty.instLevel lf
    exact inst_empty_levels headP3 lf ▸ hinst
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ hk; cases hk
  · intro _ hk; cases hk

private theorem rowReads_idProp : RowReadsAsC witnessLogicalWorld declId occId := by
  refine ⟨.const .def 0 headId3, .nil, idPropTy sig3, Level.zero.succ.imax Level.zero.succ,
    by simp [witnessLogicalWorld, witnessBinding, witnessCoord, occP, occId, occD],
    denote_idPropTy, projTele_idPropTy, .forallEDF .sortDF .sortDF .sortDF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    have hnil : ls = List.nil := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨.const headId3 (fun i => i.elim0), denoteCoord_const_nil headId3, ?_⟩
    let lf : Param declId.params.length → Level ℓ := fun i => ([] : List (Level ℓ))[i.val]'(by omega)
    have hinst := env3_idProp_ty.instLevel lf
    exact inst_empty_levels headId3 lf ▸ hinst
  · intro val hints hk _
    cases hk
    refine ⟨idPropVal sig3, denote_idPropVal, projTele_idPropVal, env3_idProp_val_ty, ?_⟩
    intro ℓ ls hlen t lsFun hden
    have hnil : ls = List.nil := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    dsimp only [witnessLogicalWorld] at hden
    rw [denoteCoord_const_nil headId3] at hden
    cases hden
    have hdelta := Defeq.delta (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
      (η := headId3) (ls := ls0) (u := Level.zero.succ.imax Level.zero.succ)
      (by rw [env3_idProp_constType]; exact .forallEDF .sortDF .sortDF .sortDF)
      (by rw [env3_idProp_constType, env3_idProp_defValue]; exact env3_idProp_val_ty)
    rw [env3_idProp_constType, env3_idProp_defValue] at hdelta
    have hinst := hdelta.instLevel lsFun
    exact inst_empty_levels headId3 lsFun ▸ hinst
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ hk; cases hk
  · intro _ hk; cases hk

private theorem rowReads_D : RowReadsAsC witnessLogicalWorld declD occD := by
  refine ⟨.const .def 0 headD3, .nil, .sort .zero, Level.zero.succ,
    by simp [witnessLogicalWorld, witnessBinding, witnessCoord, occP, occId, occD],
    denote_prop, projTele_prop, .sortDF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    have hnil : ls = List.nil := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨.const headD3 (fun i => i.elim0), denoteCoord_const_nil headD3, ?_⟩
    let lf : Param declD.params.length → Level ℓ := fun i => ([] : List (Level ℓ))[i.val]'(by omega)
    have hinst := env3_D_ty.instLevel lf
    exact inst_empty_levels headD3 lf ▸ hinst
  · intro val hints hk _
    cases hk
    refine ⟨dVal3, denote_dVal, projTele_dVal, env3_dVal_ty, ?_⟩
    intro ℓ ls hlen t lsFun hden
    have hnil : ls = List.nil := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    dsimp only [witnessLogicalWorld] at hden
    rw [denoteCoord_const_nil headD3] at hden
    cases hden
    have hdelta := Defeq.delta (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
      (η := headD3) (ls := ls0) (u := Level.zero.succ)
      (by rw [env3_D_constType]; exact .sortDF)
      (by rw [env3_D_constType, env3_D_defValue]; exact env3_dVal_ty)
    rw [env3_D_constType, env3_D_defValue] at hdelta
    have hinst := hdelta.instLevel lsFun
    exact inst_empty_levels headD3 lsFun ▸ hinst
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- Concrete non-vacuity witness: `witnessLogicalWorld` inhabits `WorldAgreesC` for the
three-declaration trace (`axiom P : Prop`, `def idProp (x : Prop) : Prop := x`, `def D : Prop := idProp P`). -/
theorem witness_worldAgreesC :
    WorldAgreesC witnessWorld witnessGen witnessKeys witnessLogicalWorld where
  declSound := by
    intro n d occ hdecl hres
    unfold witnessWorld witnessDecl at hdecl
    by_cases h1 : n = 1#u32
    · subst h1; simp only [↓reduceIte, Option.some.injEq] at hdecl; subst hdecl
      simp [witnessLogicalWorld, witnessBinding] at hres; subst hres; exact rowReads_P
    · by_cases h2 : n = 2#u32
      · subst h2; simp only [h1, ↓reduceIte, Option.some.injEq] at hdecl; subst hdecl
        simp [witnessLogicalWorld, witnessBinding] at hres; subst hres; exact rowReads_idProp
      · by_cases h3 : n = 3#u32
        · subst h3; simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hdecl; subst hdecl
          simp [witnessLogicalWorld, witnessBinding] at hres; subst hres; exact rowReads_D
        · simp [h1, h2, h3] at hdecl
  resolveSafe := by
    intro n occ hres
    simp only [witnessLogicalWorld, witnessBinding] at hres
    by_cases h1 : n = 1#u32
    · exact ⟨declP, by simp [witnessWorld, witnessDecl, h1], rfl, rfl⟩
    · by_cases h2 : n = 2#u32
      · exact ⟨declId, by simp [witnessWorld, witnessDecl, h2], rfl, rfl⟩
      · by_cases h3 : n = 3#u32
        · exact ⟨declD, by simp [witnessWorld, witnessDecl, h3], rfl, rfl⟩
        · simp [h1, h2, h3] at hres
  resolvesSafeFoot := by
    intro n d _ hdecl _
    unfold witnessWorld witnessDecl at hdecl
    by_cases h1 : n = 1#u32
    · exact ⟨occP, by simp [witnessLogicalWorld, witnessBinding, h1]⟩
    · by_cases h2 : n = 2#u32
      · exact ⟨occId, by simp [witnessLogicalWorld, witnessBinding, h2]⟩
      · by_cases h3 : n = 3#u32
        · exact ⟨occD, by simp [witnessLogicalWorld, witnessBinding, h3]⟩
        · simp [h1, h2, h3] at hdecl
  spellingsAgree := fun _ _ => rfl
  knownMatch :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  nodesAgree := fun _ _ h => h
  nodesAgreeInv := fun _ _ h => h
  ctorCoordKind := by
    intro n d occ ι η sSort c _ _ hco
    simp only [witnessLogicalWorld, witnessBinding, witnessCoord] at hco
    split at hco
    · cases hco
    · split at hco
      · cases hco
      · split at hco
        · cases hco
        · cases hco
  srcLevelsAgree := fun _ _ h => h
  levelsAgree := by
    intro l u h
    unfold witnessWorld witnessLevels at h
    by_cases h0 : l = 0#u32
    · subst h0; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact .zero rfl
    · simp [h0] at h
  reservedBuiltins :=
    ⟨(fun _ _ h => by cases h),
     (fun _ _ h => by cases h),
     (fun _ _ h => by cases h),
     (fun _ _ h => by cases h)⟩
  nativeSound := fun _ _ _ _ _ _ _ _ _ hauth => hauth.elim
  propProjMotiveOK := by
    intro ι η dec _ sSort c hi ℓ ls g hlv0 _
    cases η with
    | there η2 =>
      cases η2 with
      | there η1 =>
        cases η1 with
        | there η0 =>
          cases η0 with
          | here =>
            exfalso
            have h1 : (Level.param (⟨0, by decide⟩ : Param 1)).eval (fun _ => 1) =
                (Level.zero : Level 1).eval (fun _ => 1) := by
              have hblk : (env3.get (Head.there (Head.there (Head.there Head.here)))).block.level =
                  Level.param ⟨0, by decide⟩ := rfl
              change (env3.get (Head.there (Head.there (Head.there Head.here)))).block.level = Level.zero at hlv0
              rw [← hblk, hlv0]
            simp at h1
          | there η' => cases η'

/-- Sanity check in `witnessLogicalWorld`: `D ≡ P : Prop` holds in `env3`. -/
theorem witness_D_defeq_P :
    env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
      .const headD3 ls0 ≡ .const headP3 ls0 : .sort .zero := by
  have hD_unfold : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
      .const headD3 ls0 ≡ dVal3 : .sort .zero := by
    have hdelta := Defeq.delta (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
      (η := headD3) (ls := ls0) (u := Level.zero.succ)
      (by rw [env3_D_constType]; exact .sortDF) (by rw [env3_D_constType, env3_D_defValue]; exact env3_dVal_ty)
    rwa [env3_D_constType, env3_D_defValue] at hdelta
  have hId_unfold : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
      .const headId3 ls0 ≡ idPropVal sig3 : idPropTy sig3 := by
    have hdelta := Defeq.delta (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
      (η := headId3) (ls := ls0) (u := Level.zero.succ.imax Level.zero.succ)
      (by rw [env3_idProp_constType]; exact .forallEDF .sortDF .sortDF .sortDF)
      (by rw [env3_idProp_constType, env3_idProp_defValue]; exact env3_idProp_val_ty)
    rwa [env3_idProp_constType, env3_idProp_defValue] at hdelta
  have hApp := Defeq.appDF .sortDF .sortDF hId_unfold env3_P_ty .sortDF
  have hBeta : env3[(Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0)] ⊢
      .app (idPropVal sig3) (.const headP3 ls0) ≡ .const headP3 ls0 : .sort .zero := by
    have hv := Defeq.var (E := env3)
      (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0).snoc (.sort .zero))
      (v := (⟨0, by decide⟩ : Var 1)) .sortDF
    have hvarInst : (Expr.var (⟨0, by decide⟩ : Var 1)).inst (.const headP3 ls0) =
        .const headP3 ls0 := by
      simp [Expr.inst, Expr.subst_var, Subst.extend, Fin.snoc]
    have hb := Defeq.beta (E := env3) (Γ := (Metalean.Ctx.nil : Metalean.Ctx sig3 0 0 0))
      (t := .sort .zero) (t' := .sort .zero) (e' := .var (⟨0, by decide⟩ : Var 1))
      (e := .const headP3 ls0) .sortDF .sortDF hv env3_P_ty .sortDF
      (by rw [hvarInst]; exact env3_P_ty)
    rwa [hvarInst] at hb
  exact hD_unfold.trans (hApp.trans hBeta)

/-! ### 4. Concrete Non-Vacuity Witness for `LocalsOK` (Binder + Non-`Prop` Let + Duplicate `lid`) -/





end Layered.Nbe.Witness
