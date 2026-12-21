import Layered.Nbe.Sound.ProjectionAndEtaRules
import Layered.Nbe.Sound.EvalAndDomRules
import Layered.Nbe.Sound.BinderAndFullRules
import Layered.Nbe.Sound.RescopedAndCheckRules

/-!
# Soundness Preservation — Batch 1b: Source Inference, Value Typing, Spines, and Telescope Rules

Proves `SoundnessMotive` preservation for 31 rules of `Derives`:
- Source inference (13): `inferBound`, `inferFree`, `inferSort` (`.io`), `inferStr`, `appIOUses`,
  `appIOAvoids`, `appFullAvoids`, `appFullLamClosed`, `inferAgree`, `lamIO`, `inferPi`, `letIO`,
  `letFull`.
- Value typing & spines (14): `vSortIO`, `vSortFull`, `vNat`, `vStr`, `vLamIO`, `vLamFull`,
  `vPiIO`, `vPiFull`, `vLamTypeFull`, `vNeutral`, `vtypeVariant`, `spineNil`, `spineAppIO`,
  `spineAppFull`.
- Proof-only & signature telescopes (4): `fieldsEnd`, `teleHere`, `teleNext`, `sigArg`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_toLeft substEquiv_lift)

namespace Layered.Nbe.Sound

/-! ### 1. Shared Helpers (`TagRel` Invariance, `Agree`/`Restricts`, `Avoids`) -/

private theorem tagRel_symm {fits : Std.U32 → nbe.Class → Prop} {k : TagKind} {x y : k.Code}
    (h : TagRel fits k x y) : TagRel fits k y x := by
  induction h with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const h1 h2 => exact .const h2 h1
  | proj _ ih => exact .proj ih
  | stuck _ ih => exact .stuck ih
  | letVal _ _ ih1 ih2 => exact .letVal ih1 ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

private abbrev TagRelCellP (fits : Std.U32 → nbe.Class → Prop) : (k : TagKind) → k.Code → k.Code → Prop
  | .val | .head | .spine => fun _ _ => True
  | .env => fun (σ₁ σ₂ : CEnv) => σ₁.substOpt = σ₂.substOpt ∧
      ∀ (i : Nat), (σ₁.cell i = none ∧ σ₂.cell i = none) ∨
        ∃ v₁ v₂, σ₁.cell i = some v₁ ∧ σ₂.cell i = some v₂ ∧ TagRel fits .val v₁ v₂
  | .cells => fun (cs₁ cs₂ : List (Option CVal)) =>
      ∀ (i : Nat), ((cs₁[i]?).join = none ∧ (cs₂[i]?).join = none) ∨
        ∃ v₁ v₂, (cs₁[i]?).join = some v₁ ∧ (cs₂[i]?).join = some v₂ ∧ TagRel fits .val v₁ v₂

private theorem tagRel_cell_aux {fits : Std.U32 → nbe.Class → Prop} {k : TagKind} {x y : k.Code}
    (h : TagRel fits k x y) : TagRelCellP fits k x y := by
  induction h with
  | env _ ih => exact ⟨rfl, ih⟩
  | cellsNil => intro i; left; exact ⟨rfl, rfl⟩
  | none _ ih =>
    intro i
    cases i with
    | zero => left; exact ⟨rfl, rfl⟩
    | succ i' => exact ih i'
  | some ha _ _ ih =>
    intro i
    cases i with
    | zero => right; exact ⟨_, _, rfl, rfl, ha⟩
    | succ i' => exact ih i'
  | _ => trivial

private theorem tagRel_cell {fits : Std.U32 → nbe.Class → Prop} {σ₁ σ₂ : CEnv}
    (h : TagRel fits .env σ₁ σ₂) :
    σ₁.substOpt = σ₂.substOpt ∧
    (∀ i, (σ₁.cell i = none ∧ σ₂.cell i = none) ∨
      ∃ v₁ v₂, σ₁.cell i = some v₁ ∧ σ₂.cell i = some v₂ ∧ TagRel fits .val v₁ v₂) :=
  tagRel_cell_aux h

private abbrev TagRelNamesP (node : Std.U32 → Option expr_ast.Node) : (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => ∀ c, CValNames node x c → CValNames node y c
  | .head => fun (x y : CHead) => ∀ c, CHeadNames node x c → CHeadNames node y c
  | .spine => fun (xs ys : List CVal) => ∀ c, (∃ a ∈ xs, CValNames node a c) → ∃ b ∈ ys, CValNames node b c
  | .env => fun (σ₁ σ₂ : CEnv) => ∀ c, CEnvNames node σ₁ c → CEnvNames node σ₂ c
  | .cells => fun (cs₁ cs₂ : List (Option CVal)) =>
      ∀ c, (∃ a, some a ∈ cs₁ ∧ CValNames node a c) → ∃ b, some b ∈ cs₂ ∧ CValNames node b c

private theorem tagRel_names {node : Std.U32 → Option expr_ast.Node}
    {fits : Std.U32 → nbe.Class → Prop} {k : TagKind} {x y : k.Code}
    (h : TagRel fits k x y) : TagRelNamesP node k x y := by
  induction h with
  | neutral _ _ ih1 ih2 =>
    intro c hc
    cases hc with
    | neuHead hh => exact .neuHead (ih1 c hh)
    | neuSpine hm ha =>
      obtain ⟨b, hbm, hbc⟩ := ih2 c ⟨_, hm, ha⟩
      exact .neuSpine hbm hbc
  | lam _ ih =>
    intro c hc
    cases hc with
    | lamDom hd => exact .lamDom hd
    | lamEnv he => exact .lamEnv (ih c he)
    | lamBody hb => exact .lamBody hb
  | pi _ ih =>
    intro c hc
    cases hc with
    | piDom hd => exact .piDom hd
    | piEnv he => exact .piEnv (ih c he)
    | piBody hb => exact .piBody hb
  | lamType _ _ ih1 ih2 =>
    intro c hc
    cases hc with
    | lamTypeDom hd => exact .lamTypeDom (ih1 c hd)
    | lamTypeEnv he => exact .lamTypeEnv (ih2 c he)
    | lamTypeBody hb => exact .lamTypeBody hb
  | sort | nat | str | unused => exact fun _ hc => hc
  | rigid _ ih => intro c hc; cases hc with | rigid h => exact .rigid (ih c h)
  | loc _ ih =>
    intro c hc
    cases hc with
    | locTy h => exact .locTy (ih c h)
    | locVal h => exact .locVal h
  | const _ _ => intro c hc; cases hc; exact .const
  | proj _ ih =>
    intro c hc
    cases hc with
    | projOwner => exact .projOwner
    | projRecv h => exact .projRecv (ih c h)
  | stuck _ ih =>
    intro c hc
    cases hc with
    | stuck h => exact .stuck (ih c h)
  | letVal _ _ ihv iht =>
    intro c hc
    cases hc with
    | letVal h => exact .letVal (ihv c h)
    | letTy h => exact .letTy (iht c h)
  | nil => intro c ⟨_, hm, _⟩; cases hm
  | cons _ _ ih1 ih2 =>
    intro c ⟨a, hm, ha⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨_, List.mem_cons_self, ih1 c ha⟩
    · obtain ⟨b, hbm, hbc⟩ := ih2 c ⟨a, hm', ha⟩
      exact ⟨b, List.mem_cons_of_mem _ hbm, hbc⟩
  | env _ ih =>
    intro c hc
    cases hc with
    | cell hm ha =>
      obtain ⟨b, hbm, hbc⟩ := ih c ⟨_, hm, ha⟩
      exact .cell hbm hbc
  | cellsNil => intro c ⟨_, hm, _⟩; cases hm
  | none _ ih =>
    intro c ⟨a, hm, ha⟩
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · obtain ⟨b, hbm, hbc⟩ := ih c ⟨a, hm', ha⟩
      exact ⟨b, List.mem_cons_of_mem _ hbm, hbc⟩
  | some _ _ ih1 ih2 =>
    intro c ⟨a, hm, ha⟩
    rcases List.mem_cons.mp hm with h | hm'
    · cases h; exact ⟨_, List.mem_cons_self, ih1 c ha⟩
    · obtain ⟨b, hbm, hbc⟩ := ih2 c ⟨a, hm', ha⟩
      exact ⟨b, List.mem_cons_of_mem _ hbm, hbc⟩

private abbrev TagRelBelowP (d : Nat) : (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => x.Below d → y.Below d
  | .head => fun (x y : CHead) => x.Below d → y.Below d
  | .spine => fun (xs ys : List CVal) => (∀ a ∈ xs, a.Below d) → ∀ b ∈ ys, b.Below d
  | .env => fun (σ₁ σ₂ : CEnv) => σ₁.Below d → σ₂.Below d
  | .cells => fun (cs₁ cs₂ : List (Option CVal)) =>
      (∀ a, some a ∈ cs₁ → a.Below d) → ∀ b, some b ∈ cs₂ → b.Below d

private theorem tagRel_below {d : Nat} {fits : Std.U32 → nbe.Class → Prop} {k : TagKind}
    {x y : k.Code} (h : TagRel fits k x y) : TagRelBelowP d k x y := by
  induction h with
  | neutral _ _ ih1 ih2 =>
    intro hb; cases hb with | neutral hh hs => exact .neutral (ih1 hh) (ih2 hs)
  | lam _ ih => intro hb; cases hb with | lam hσ => exact .lam (ih hσ)
  | pi _ ih => intro hb; cases hb with | pi hσ => exact .pi (ih hσ)
  | lamType _ _ ih1 ih2 =>
    intro hb; cases hb with | lamType hd hσ => exact .lamType (ih1 hd) (ih2 hσ)
  | sort | nat | str | unused => exact id
  | rigid _ ih => intro hb; cases hb with | rigid hlt ht => exact .rigid hlt (ih ht)
  | loc _ ih => intro hb; cases hb with | loc ht => exact .loc (ih ht)
  | const _ _ => intro _; exact .const
  | proj _ ih => intro hb; cases hb with | proj hr => exact .proj (ih hr)
  | stuck _ ih => intro hb; cases hb with | stuck hf => exact .stuck (ih hf)
  | letVal _ _ ihv iht => intro hb; cases hb with | letVal hv ht => exact .letVal (ihv hv) (iht ht)
  | nil => intro _ _ hm; cases hm
  | cons _ _ ih1 ih2 =>
    intro hs b hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ih1 (hs _ List.mem_cons_self)
    · exact ih2 (fun a ha => hs a (List.mem_cons_of_mem _ ha)) b hm'
  | env _ ih => intro hb; cases hb with | mk hcs => exact .mk (ih hcs)
  | cellsNil => intro _ _ hm; cases hm
  | none _ ih =>
    intro hs b hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · exact ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) b hm'
  | some _ _ ih1 ih2 =>
    intro hs b hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h; exact ih1 (hs _ List.mem_cons_self)
    · exact ih2 (fun a ha => hs a (List.mem_cons_of_mem _ ha)) b hm'

private abbrev TagRelRepP (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
    (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => ∀ e, RepC W L Γ ρ x e → RepC W L Γ ρ y e
  | .head => fun (x y : CHead) => ∀ e, CHeadRep W L Γ ρ x e → CHeadRep W L Γ ρ y e
  | .spine => fun (xs ys : List CVal) => xs.length = ys.length ∧
      ∀ (i : Nat) (hi1 : i < xs.length) (hi2 : i < ys.length) (e : Expr L.ζ L.ps.length n),
        RepC W L Γ ρ (xs[i]'hi1) e → RepC W L Γ ρ (ys[i]'hi2) e
  | .env => fun (σ₁ σ₂ : CEnv) => σ₁.substOpt = σ₂.substOpt ∧
      ∀ i, (σ₁.cell i = none ∧ σ₂.cell i = none) ∨
        ∃ v₁ v₂, σ₁.cell i = some v₁ ∧ σ₂.cell i = some v₂ ∧
          ∀ e, RepC W L Γ ρ v₁ e → RepC W L Γ ρ v₂ e
  | .cells => fun (cs₁ cs₂ : List (Option CVal)) =>
      ∀ (i : Nat), ((cs₁[i]?).join = none ∧ (cs₂[i]?).join = none) ∨
        ∃ v₁ v₂, (cs₁[i]?).join = some v₁ ∧ (cs₂[i]?).join = some v₂ ∧
          ∀ e, RepC W L Γ ρ v₁ e → RepC W L Γ ρ v₂ e

private theorem tagRel_repC {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {fits : Std.U32 → nbe.Class → Prop} {k : TagKind} {x y : k.Code}
    (h : TagRel fits k x y) : TagRelRepP W L Γ ρ k x y := by
  induction h with
  | neutral _ _ ih1 ih2 =>
    intro e hr
    cases hr with
    | neutral hh hlen ha =>
      refine .neutral (ih1 _ hh) (ih2.1.symm.trans hlen) (fun i hi => ?_)
      have hi1 : i < _ := ih2.1 ▸ hi
      exact ih2.2 i hi1 hi _ (ha i hi1)
  | @lam dom body σ₁ σ₂ _ ih =>
    intro e hr
    cases hr with
    | @lam _ _ _ ps₀ hnd₀ len _ _ _ ls sub _ _ vals hsub hET hfm hcb hcell hvals hdDen hdpt hbDen hbpt =>
      have hsub' : SubstDenotesC ps₀ L.ps σ₂.subst ls := by
        simpa [CEnv.subst, ← ih.1] using hsub
      have hEx : ∀ idx : Fin len, ∃ v', (∀ v, σ₁.cell idx.val = some v → σ₂.cell idx.val = some v' ∧ ∀ e, RepC W L Γ ρ v e → RepC W L Γ ρ v' e) := by
        intro idx
        rcases ih.2 idx.val with ⟨h1, _⟩ | ⟨v₁, v₂, h1, h2, hrep⟩
        · exact ⟨vals idx, fun v hv => by rw [h1] at hv; cases hv⟩
        · exact ⟨v₂, fun v hv => by rw [h1] at hv; cases hv; exact ⟨h2, hrep⟩⟩
      choose vals' hvals' using hEx
      refine RepC.lam vals' hsub' hET hfm
        (fun j v hv => by
          rcases ih.2 j with ⟨_, h2⟩ | ⟨v₁, _, h1, h2, _⟩
          · rw [h2] at hv; cases hv
          · exact hcb j v₁ h1)
        (fun i hi hs => (hvals' ⟨i, hi⟩ _ (hcell i hi hs)).1)
        (fun i hi hs => (hvals' ⟨i, hi⟩ _ (hcell i hi hs)).2 _ (hvals i hi hs))
        hdDen hdpt hbDen hbpt
  | @pi dom body σ₁ σ₂ _ ih =>
    intro e hr
    cases hr with
    | @pi _ _ _ ps₀ hnd₀ len _ _ _ ls sub _ _ vals hsub hET hfm hcb hcell hvals hdDen hdpt hbDen hbpt =>
      have hsub' : SubstDenotesC ps₀ L.ps σ₂.subst ls := by
        simpa [CEnv.subst, ← ih.1] using hsub
      have hEx : ∀ idx : Fin len, ∃ v', (∀ v, σ₁.cell idx.val = some v → σ₂.cell idx.val = some v' ∧ ∀ e, RepC W L Γ ρ v e → RepC W L Γ ρ v' e) := by
        intro idx
        rcases ih.2 idx.val with ⟨h1, _⟩ | ⟨v₁, v₂, h1, h2, hrep⟩
        · exact ⟨vals idx, fun v hv => by rw [h1] at hv; cases hv⟩
        · exact ⟨v₂, fun v hv => by rw [h1] at hv; cases hv; exact ⟨h2, hrep⟩⟩
      choose vals' hvals' using hEx
      refine RepC.pi vals' hsub' hET hfm
        (fun j v hv => by
          rcases ih.2 j with ⟨_, h2⟩ | ⟨v₁, _, h1, h2, _⟩
          · rw [h2] at hv; cases hv
          · exact hcb j v₁ h1)
        (fun i hi hs => (hvals' ⟨i, hi⟩ _ (hcell i hi hs)).1)
        (fun i hi hs => (hvals' ⟨i, hi⟩ _ (hcell i hi hs)).2 _ (hvals i hi hs))
        hdDen hdpt hbDen hbpt
  | @lamType dom dom' σ₁ σ₂ body _ _ ih1 ih2 =>
    intro e hr
    cases hr with
    | @lamType _ _ _ ps₀ hnd₀ len _ _ _ ls sub _ _ _ vals hD hsub hET hfm hcb hcell hvals hbDen hbpt hbTy =>
      have hsub' : SubstDenotesC ps₀ L.ps σ₂.subst ls := by
        simpa [CEnv.subst, ← ih2.1] using hsub
      have hEx : ∀ idx : Fin len, ∃ v', (∀ v, σ₁.cell idx.val = some v → σ₂.cell idx.val = some v' ∧ ∀ e, RepC W L Γ ρ v e → RepC W L Γ ρ v' e) := by
        intro idx
        rcases ih2.2 idx.val with ⟨h1, _⟩ | ⟨v₁, v₂, h1, h2, hrep⟩
        · exact ⟨vals idx, fun v hv => by rw [h1] at hv; cases hv⟩
        · exact ⟨v₂, fun v hv => by rw [h1] at hv; cases hv; exact ⟨h2, hrep⟩⟩
      choose vals' hvals' using hEx
      refine RepC.lamType vals' (ih1 _ hD) hsub' hET hfm
        (fun j v hv => by
          rcases ih2.2 j with ⟨_, h2⟩ | ⟨v₁, _, h1, h2, _⟩
          · rw [h2] at hv; cases hv
          · exact hcb j v₁ h1)
        (fun i hi hs => (hvals' ⟨i, hi⟩ _ (hcell i hi hs)).1)
        (fun i hi hs => (hvals' ⟨i, hi⟩ _ (hcell i hi hs)).2 _ (hvals i hi hs))
        hbDen hbpt hbTy
  | sort | nat | str | unused => exact fun _ hr => hr
  | rigid _ ih => intro e hr; cases hr with | rigid h1 h2 => exact .rigid h1 (ih _ h2)
  | loc _ ih => intro e hr; cases hr with | loc h1 h2 h3 => exact .loc h1 (ih _ h2) h3
  | const _ _ => intro e hr; cases hr with | const h1 h2 h3 h4 => exact .const h1 h2 h3 h4
  | proj _ ih =>
    intro e hr
    cases hr with
    | proj h1 h2 h3 h4 hlt h5 hr h6 h7 h8 h9 =>
      exact .proj h1 h2 h3 h4 hlt h5 (ih _ hr) h6 h7 h8 h9
  | stuck _ ih =>
    intro e hr
    cases hr with
    | stuck hf => exact .stuck (ih _ hf)
  | letVal _ _ ihv iht =>
    intro e hr
    cases hr with
    | letVal hv ht heT => exact .letVal (ihv _ hv) (iht _ ht) heT
  | nil => exact ⟨rfl, fun _ hi => by cases hi⟩
  | @cons a a' rest rest' _ _ ih1 ih2 =>
    refine ⟨congrArg Nat.succ ih2.1, fun i hi1 hi2 e hr => ?_⟩
    cases i with
    | zero => exact ih1 e hr
    | succ i' => exact ih2.2 i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2) e hr
  | env _ ih => exact ⟨rfl, ih⟩
  | cellsNil => intro i; left; exact ⟨rfl, rfl⟩
  | none _ ih =>
    intro i
    cases i with
    | zero => left; exact ⟨rfl, rfl⟩
    | succ i' => exact ih i'
  | some _ _ ih1 ih2 =>
    intro i
    cases i with
    | zero => right; exact ⟨_, _, rfl, rfl, ih1⟩
    | succ i' => exact ih2 i'

private theorem tagRel_cEnvRepOn {W : World} {L : LogicalWorld} {n k : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {fits : Std.U32 → nbe.Class → Prop} {σ₁ σ₂ : CEnv}
    {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop}
    (ht : TagRel fits .env σ₁ σ₂)
    (hrep : CEnvRepOn W L Γ ρ σ₁ ps₀ hnd₀ k ls sub sup) :
    CEnvRepOn W L Γ ρ σ₂ ps₀ hnd₀ k ls sub sup := by
  have htr : TagRelRepP W L Γ ρ .env σ₁ σ₂ := tagRel_repC ht
  refine ⟨by simpa [CEnv.subst, ← htr.1] using hrep.1, hrep.2.1, ?_, ?_⟩
  · intro j v hv
    rcases htr.2 j with ⟨_, h2⟩ | ⟨v₁, _, h1, h2, _⟩
    · rw [h2] at hv; cases hv
    · exact hrep.2.2.1 j v₁ h1
  · intro i hi hs
    obtain ⟨v₁, h1, hr1⟩ := hrep.2.2.2 i hi hs
    rcases htr.2 i with ⟨hn, _⟩ | ⟨v₁', v₂, h1', h2', hrep'⟩
    · rw [hn] at h1; cases h1
    · rw [h1] at h1'; cases h1'
      exact ⟨v₂, h2', hrep' _ hr1⟩

private abbrev TagRelScopedP (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
    (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => ValScoped W L Γ ρ x → ValScoped W L Γ ρ y
  | .head => fun (x y : CHead) => HeadScoped W L Γ ρ x → HeadScoped W L Γ ρ y
  | .spine => fun (xs ys : List CVal) => xs.length = ys.length ∧
      ((∀ (i : Nat) (hi : i < xs.length), ValScoped W L Γ ρ (xs[i]'hi)) →
        ∀ (i : Nat) (hi : i < ys.length), ValScoped W L Γ ρ (ys[i]'hi))
  | .env => fun _ _ => True
  | .cells => fun _ _ => True

private theorem tagRel_valScoped {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {fits : Std.U32 → nbe.Class → Prop} {k : TagKind} {x y : k.Code}
    (h : TagRel fits k x y) : TagRelScopedP W L Γ ρ k x y := by
  induction h with
  | neutral _ _ ih1 ih2 =>
    intro hs
    cases hs with
    | neutral hh ha => exact .neutral (ih1 hh) (ih2.2 ha)
  | lam ht _ =>
    intro hs
    cases hs with
    | lam hns hctx hsub hfm hrep =>
      have htr := tagRel_cell ht
      exact .lam (by simpa [CEnv.noSubst, ← htr.1] using hns) hctx hsub hfm (tagRel_cEnvRepOn ht hrep)
  | pi ht _ =>
    intro hs
    cases hs with
    | pi hns hctx hsub hfm hrep =>
      have htr := tagRel_cell ht
      exact .pi (by simpa [CEnv.noSubst, ← htr.1] using hns) hctx hsub hfm (tagRel_cEnvRepOn ht hrep)
  | lamType hd ht ih1 _ =>
    intro hs
    cases hs with
    | lamType hdom hD hDsort hns hfm hrep hbDen hbpt hbTy =>
      have htr := tagRel_cell ht
      exact .lamType (ih1 hdom) (tagRel_repC hd _ hD) hDsort
        (by simpa [CEnv.noSubst, ← htr.1] using hns) hfm (tagRel_cEnvRepOn ht hrep) hbDen hbpt hbTy
  | sort | nat | str | unused => exact id
  | rigid hd _ =>
    intro hs
    cases hs with
    | rigid hβ hty => exact .rigid hβ (tagRel_repC hd _ hty)
  | loc hd _ =>
    intro hs
    cases hs with
    | loc hγ hty heT => exact .loc hγ (tagRel_repC hd _ hty) heT
  | const _ _ => intro hs; cases hs with | const hu => exact .const hu
  | proj _ ih => intro hs; cases hs with | proj hr => exact .proj (ih hr)
  | stuck _ ih => intro hs; cases hs with | stuck hf => exact .stuck (ih hf)
  | letVal hv ht _ _ =>
    intro hs
    cases hs with
    | letVal hrv hrt heT => exact .letVal (tagRel_repC hv _ hrv) (tagRel_repC ht _ hrt) heT
  | nil => exact ⟨rfl, fun _ _ hi => by cases hi⟩
  | @cons a a' rest rest' _ _ ih1 ih2 =>
    refine ⟨congrArg Nat.succ ih2.1, fun hs i hi => ?_⟩
    cases i with
    | zero => exact ih1 (hs 0 (Nat.zero_lt_succ _))
    | succ i' =>
      exact ih2.2 (fun j hj => hs (j + 1) (Nat.succ_lt_succ hj)) i' (Nat.lt_of_succ_lt_succ hi)
  | env _ _ | cellsNil | none _ _ | some _ _ _ _ => trivial

private theorem cEnvBelow_cell {k : Nat} {σ : CEnv} (hσ : σ.Below k) {i : Nat} {v : CVal}
    (hc : σ.cell i = some v) : v.Below k := by
  cases hσ with
  | @mk s cells hcells =>
    simp only [CEnv.cell, CEnv.cells] at hc
    cases hget : cells[i]? with
    | none => simp [hget] at hc
    | some opt => simp [hget] at hc; subst hc; exact hcells v (List.mem_of_getElem? hget)

theorem cEnvRepOn_frame {W : World} {L : LogicalWorld} {n k d : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ₁ ρ₂ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop}
    (hσB : σ.Below d) (hloc : ρ₁.loc = ρ₂.loc) (hβ : ∀ lvl < d, ρ₁.rigid lvl = ρ₂.rigid lvl)
    (h : CEnvRepOn W L Γ ρ₁ σ ps₀ hnd₀ k ls sub sup) :
    CEnvRepOn W L Γ ρ₂ σ ps₀ hnd₀ k ls sub sup :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi hs =>
    let ⟨v, hc, hr⟩ := h.2.2.2 i hi hs
    ⟨v, hc, repC_frame L d Γ ρ₁ ρ₂ v _ (cEnvBelow_cell hσB hc) hloc hβ hr⟩⟩

theorem cEnvRepOn_wk_extendRigid {W : World} {L : LogicalWorld} {n k lvl : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {D : Expr L.ζ L.ps.length n}
    {ρ : VarMap L.ζ L.ps.length n} {σ : CEnv} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    {sup : Nat → Prop}
    (hσB : σ.Below lvl)
    (h : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub sup) :
    CEnvRepOn W L (Γ.snoc D) (ρ.extendRigid lvl) σ ps₀ hnd₀ k ls (fun v => (sub v).wk) sup :=
  ⟨h.1, fun w => let ⟨T, hT⟩ := h.2.1 w; ⟨T.wk, hT.wk D⟩, h.2.2.1, fun i hi hs =>
    let ⟨v, hc, hr⟩ := h.2.2.2 i hi hs
    ⟨v, hc, RepC.wk_extendRigid (cEnvBelow_cell hσB hc) hr⟩⟩

theorem subst_wk_extend_last {ζ : Sigs} {ℓ len n : Nat}
    (sub : Subst ζ ℓ len n) :
    Subst.extend (fun v => (sub v).wk) (Expr.var (Fin.last n)) = sub.lift := by
  funext v; cases v using Fin.lastCases with
  | last => simp [Subst.extend_last, Subst.lift_last]
  | cast w => simp [Subst.extend_castSucc, Subst.lift_castSucc]

private theorem avoids_app_left {W : World} {e f a : Std.U32} {i : Nat}
    (hnd : W.node e = some (.App f a)) (h : Avoids W e i) : Avoids W f i := by
  cases h with | app h1 hf _ => rw [hnd] at h1; cases h1; exact hf | _ => simp_all

private theorem avoids_app_right {W : World} {e f a : Std.U32} {i : Nat}
    (hnd : W.node e = some (.App f a)) (h : Avoids W e i) : Avoids W a i := by
  cases h with | app h1 _ ha => rw [hnd] at h1; cases h1; exact ha | _ => simp_all

private theorem avoids_lam_dom' {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W d i := by
  cases h with | lam h1 hd _ => rw [hnd] at h1; cases h1; exact hd | _ => simp_all

private theorem avoids_lam_body' {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Lam d b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with | lam h1 _ hb => rw [hnd] at h1; cases h1; exact hb | _ => simp_all

theorem avoids_pi_dom' {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Pi d b)) (h : Avoids W e i) : Avoids W d i := by
  cases h with | pi h1 hd _ => rw [hnd] at h1; cases h1; exact hd | _ => simp_all

theorem avoids_pi_body' {W : World} {e d b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Pi d b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with | pi h1 _ hb => rw [hnd] at h1; cases h1; exact hb | _ => simp_all

private theorem avoids_let_ty' {W : World} {e t v b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Let t v b)) (h : Avoids W e i) : Avoids W t i := by
  cases h with | letE h1 ht _ _ => rw [hnd] at h1; cases h1; exact ht | _ => simp_all

private theorem avoids_let_val' {W : World} {e t v b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Let t v b)) (h : Avoids W e i) : Avoids W v i := by
  cases h with | letE h1 _ hv _ => rw [hnd] at h1; cases h1; exact hv | _ => simp_all

private theorem avoids_let_body' {W : World} {e t v b : Std.U32} {i : Nat}
    (hnd : W.node e = some (.Let t v b)) (h : Avoids W e i) : Avoids W b (i + 1) := by
  cases h with | letE h1 _ _ hb => rw [hnd] at h1; cases h1; exact hb | _ => simp_all

theorem cEnvRepOn_of_agree_restricts {W : World} {L : LogicalWorld} {n k : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ σ' : CEnv} {e : Std.U32} {ps₀ : List Std.U32} {hnd₀ : ps₀.Nodup}
    {ls : Param ps₀.length → Level L.ps.length} {sub : Subst L.ζ L.ps.length k n}
    (hagree : Agree W e σ' σ) (hres : σ'.Restricts σ)
    (hσ : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i)) :
    CEnvRepOn W L Γ ρ σ' ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) := by
  refine ⟨by simpa [hres.subst_eq] using hσ.1, hσ.2.1,
    fun j v hv => hσ.2.2.1 j v (hres.2 j v hv), fun i hi hnav => ?_⟩
  obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 i hi hnav
  have hcell' : σ'.cell i = some v := (hagree.2 i hnav).trans hcell
  exact ⟨v, hcell', hrep⟩

private theorem avoids_bound_false {W : World} {e i : Std.U32}
    (hnd : W.node e = some (.Bound i)) : ¬ Avoids W e i.val := by
  intro hav
  cases hav with
  | bound h1 hne => rw [hnd] at h1; cases h1; exact hne rfl
  | _ => simp_all

/-! ### 2. Source Inference Rules (13 rules) -/

theorem sound_inferBound {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {σ : CEnv} {e i : Std.U32} {v τ : CVal}
    (hnd : W.node e = some (.Bound i))
    (hcell : σ.cell i.val = some v)
    (ihV : SoundnessMotive W g Δ (.vtype .io v τ)) :
    SoundnessMotive W g Δ (.infer gr σ e τ) := by
  have hfoot : ∀ c, CValNames W.node τ c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihV.1 c hc).of_sub (fun x hx => by
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (.inl (CEnvNames.of_cell hcell hx)))
  have hIO : MotiveInferIO W g Δ σ e τ := by
    refine ⟨hfoot, fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB _ hσ hden _ hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLV : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io v τ)) L :=
      hL.of_sub (fun x hx => by
        rcases hx with hx | hx
        · exact .inl hx
        · exact .inr (.inl (CEnvNames.of_cell hcell hx)))
    cases hden with
    | bound hlt hnd' =>
      rw [hLnd] at hnd'; cases hnd'
      obtain ⟨v', hcell', hvRep⟩ := hσ.2.2.2 i.val hlt (avoids_bound_false hnd)
      rw [hcell] at hcell'; cases hcell'
      have hvB : v.Below d := cEnvBelow_cell hσB hcell
      have hsubTy : ∃ T, L.E[Γ] ⊢ sub ⟨k - 1 - i.val, by omega⟩ : T := by
        simpa [Expr.inst_var, Expr.subst_var] using hty
      obtain ⟨hτB, T', hTRep, hvTy⟩ := ihV.2 L hLV d Γ ρ _ hΓ hρ hloc hvB hvRep hsubTy
      exact ⟨hτB, T', hTRep, by simpa [Expr.inst_var, Expr.subst_var] using hvTy⟩
    | _ => simp_all
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun _ L hL _ _ d n k Γ ρ Ξ φ sub hΓ _ _ hρ hloc hσB _ _ hσ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLV : WorldAgreesC W g (Form.inputNames W Δ (.vtype .io v τ)) L :=
      hL.of_sub (fun x hx => by
        rcases hx with hx | hx
        · exact .inl hx
        · exact .inr (.inl (CEnvNames.of_cell hcell hx)))
    have hlt : i.val < k := hσ.2.2.1 i.val v hcell
    obtain ⟨v', hcell', hvRep⟩ := hσ.2.2.2 i.val hlt (avoids_bound_false hnd)
    rw [hcell] at hcell'; cases hcell'
    have hvB : v.Below d := cEnvBelow_cell hσB hcell
    have hsubTy : ∃ T, L.E[Γ] ⊢ sub ⟨k - 1 - i.val, by omega⟩ : T := hσ.2.1 _
    obtain ⟨hτB, T', hTRep, hvTy⟩ := ihV.2 L hLV d Γ ρ _ hΓ hρ hloc.2 hvB hvRep hsubTy
    refine ⟨hτB, .var ⟨k - 1 - i.val, by omega⟩, T',
      .bound hlt hLnd, .bound hLnd, hTRep, by simpa [Expr.subst_var] using hvTy, fun e₂ hd₂ => ?_⟩
    cases hd₂ with
    | bound _ hnd2 =>
      rw [hLnd] at hnd2; cases hnd2
      simpa [Expr.subst_var] using hvTy
    | _ => simp_all

theorem sound_inferFree {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {σ : CEnv} {e i : Std.U32} {lid : Nat} {l : LocalCode}
    (hnd : W.node e = some (.Free i))
    (hloc : Δ.locals lid = some l)
    (hidx : l.index = i.val) :
    SoundnessMotive W g Δ (.infer gr σ e l.ty) := by
  have hfoot : ∀ c, CValNames W.node l.ty c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e l.ty)) c := fun c hc =>
    .ofKey (.inl ⟨lid, l, hloc, .inl hc⟩)
  have hIO : MotiveInferIO W g Δ σ e l.ty := by
    refine ⟨hfoot, fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ hlocOK _ hfm _ hden _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    cases hden with
    | @free _ _ _ _ _ fv v hnd' hφ =>
      rw [hLnd] at hnd'; cases hnd'
      have hγx : ρ.loc i.val = some (sub v) := hfm i v hφ
      have hγidx : ρ.loc l.index = some (sub v) := hidx ▸ hγx
      obtain ⟨htyB0, ⟨T, htyRep, hsubT⟩, _⟩ := hlocOK lid l (sub v) hloc hγidx
      refine ⟨htyB0.mono (Nat.zero_le d), T, htyRep, ?_⟩
      simpa [Expr.inst_var, Expr.subst_var] using hsubT
    | _ => simp_all
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun _ L hL _ _ d n k Γ ρ Ξ φ sub _ _ _ _ hlocOK _ _ hfm _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    obtain ⟨eLoc, hγidx⟩ := hlocOK.1 lid l hloc
    have hγi : ρ.loc i.val = some eLoc := hidx ▸ hγidx
    obtain ⟨v, hφ, hsubv⟩ := hfm.2 i eLoc hγi
    obtain ⟨htyB0, ⟨T, htyRep, heT⟩, _⟩ := hlocOK.2 lid l eLoc hloc hγidx
    refine ⟨htyB0.mono (Nat.zero_le d), .var v, T,
      .free hLnd hφ, .free hLnd, htyRep, by simpa [Expr.subst_var, hsubv] using heT,
      fun e₂ hd₂ => ?_⟩
    cases hd₂ with
    | @free _ _ _ _ _ fv₂ v₂ hnd2 hφ2 =>
      rw [hLnd] at hnd2; cases hnd2
      rw [hφ] at hφ2; cases hφ2
      simpa [Expr.subst_var, hsubv] using heT
    | _ => simp_all

theorem sound_inferSort_io {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv}
    {e j : Std.U32} {u : Lvl}
    (hnd : W.node e = some (.«Sort» j))
    (hlv : W.level j = some u) :
    SoundnessMotive W g Δ (.infer .io σ e (.sort (u.under σ).succ)) := by
  refine ⟨(fun _ hc => by cases hc),
    fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' _ _ _ _ _ hσ hden _ _ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @sort _ _ _ _ _ l' u₀ hnd' hu₀ =>
    rw [hLnd] at hnd'; cases hnd'
    have hLlv := hL.levelsAgree j u hlv
    have hden_u := LvlDenotes.inst hσ.1 (UnivDenotes_lvlDenotes hu₀ hLlv)
    refine ⟨.sort, .sort (u₀{ls}).succ, .sort hden_u.succ, ?_⟩
    simpa [Expr.inst_sort, Expr.subst_sort] using (Defeq.sortDF : L.E[Γ] ⊢ .sort (u₀{ls}) : .sort (u₀{ls}).succ)
  | _ => simp_all

theorem sound_inferStr {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {σ : CEnv} {e : Std.U32} {s : String} {τ : CVal}
    (hnd : W.node e = some (.Str s))
    (ihS : SoundnessMotive W g Δ (.stringType gr (.str e) τ)) :
    SoundnessMotive W g Δ (.infer gr σ e τ) := by
  have hfoot : ∀ c, CValNames W.node τ c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihS.1 c hc).of_sub (fun x hx => by
      rcases hx with hx | hx
      · exact .inl hx
      · cases hx)
  have hIO : MotiveInferIO W g Δ σ e τ := by
    refine ⟨hfoot, fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc _ _ _ hden _ hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLS : WorldAgreesC W g (Form.inputNames W Δ (.stringType gr (.str e) τ)) L :=
      hL.of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; cases hx)
    cases hden with
    | @strLit _ _ _ _ _ _ t₀ hnd' hlit₀ =>
      rw [hLnd] at hnd'; cases hnd'
      have hlit' : litS L.E L.B s = some (t₀{ls}) := litS_instL ls hlit₀
      have hRep : RepC W L Γ ρ (.str e) (t₀{ls}).wkClosed := .str hnd hlit'
      have hty' : ∃ T, L.E[Γ] ⊢ (t₀{ls}).wkClosed : T := by
        simpa [Expr.wkClosed_instL_subst] using hty
      obtain ⟨hτ0, T', hTRep, hstTy⟩ := ihS.2.1 L hLS d Γ ρ _ hΓ hρ hloc hRep hty'
      exact ⟨hτ0.mono (Nat.zero_le d), T', hTRep, by simpa [Expr.wkClosed_instL_subst] using hstTy⟩
    | _ => simp_all
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun hu L hL hps hLu d n k Γ ρ Ξ φ sub hΓ _ _ _ hloc _ _ _ _ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLS : WorldAgreesC W g (Form.inputNames W Δ (.stringType .full (.str e) τ)) L :=
      hL.of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; cases hx)
    obtain ⟨hτ0, s', T', hsRep, hTRep, hsTy⟩ := ihS.2.2 rfl hu L hLS hps hLu Γ ρ hΓ hloc
    cases hsRep with
    | @str _ s2 t hnd2 hlit =>
      rw [hnd] at hnd2; cases hnd2
      have hsubW : (t.wkClosed : Expr L.ζ L.ps.length k).subst sub = t.wkClosed := by
        rw [← Expr.subst_closed (σ := Fin.elim0) t, Expr.subst_subst, Expr.subst_closed]
      refine ⟨hτ0.mono (Nat.zero_le d), t.wkClosed, T', .strLit hLnd hlit, .strLit hLnd, hTRep,
        by rwa [hsubW], fun e₂ hd₂ => ?_⟩
      cases hd₂ with
      | strLit hnd3 hlit3 =>
        rw [hLnd] at hnd3; cases hnd3
        rw [hlit] at hlit3; cases hlit3
        rwa [hsubW]
      | _ => simp_all

theorem sound_appIOUses {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {e f a : Std.U32} {T P A τ : CVal}
    (hnd : W.node e = some (.App f a))
    (ihF : SoundnessMotive W g Δ (.infer .io σ f T))
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihA : SoundnessMotive W g Δ (.eval σ a A))
    (ihI : SoundnessMotive W g Δ (.inst P A τ)) :
    SoundnessMotive W g Δ (.infer .io σ e τ) := by
  have hfootF : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihF.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
  have hfootP : ∀ c, CValNames W.node P c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihW.1 c hc).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
  have hfootA : ∀ c, CValNames W.node A c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihA.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hfoot : ∀ c, CValNames W.node τ c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihI.1 c hc).mono (fun y hy => by
      rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootP y hy; exact hfootA y hy)
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @app _ _ _ _ _ _ _ f' a' hnd' hfDen haDen =>
    rw [hLnd] at hnd'; cases hnd'
    have ⟨hfpt, hapt⟩ : ExprProjTeleOK L.E L.B L.nodes f f' ∧ ExprProjTeleOK L.E L.B L.nodes a a' := by
      cases hpt with
      | app hnd2 hf2 ha2 => rw [hLnd] at hnd2; cases hnd2; exact ⟨hf2, ha2⟩
      | _ => simp_all
    have hLF := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .io σ f T)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
    have hLA := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ a A)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
    have hLW := hL.mono (K₁ := Form.inputNames W Δ (.whnf T P)) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
    have hLI := hL.mono (K₁ := Form.inputNames W Δ (.inst P A τ)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootP y hy; exact hfootA y hy)
    obtain ⟨U₀, hU₀⟩ := hty
    simp only [Expr.instL_app, Expr.subst_app] at hU₀
    obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv hU₀
    have hσF : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W f i) :=
      hσ.mono (fun _ hi hav => hi (avoids_app_left hnd hav))
    have hσA : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W a i) :=
      hσ.mono (fun _ hi hav => hi (avoids_app_right hnd hav))
    obtain ⟨hTB, T', hTRep, hfT'⟩ := ihF.2 L hLF dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub f' hΓ hρ hloc hσB hfm hσF hfDen hfpt ⟨_, hf1⟩
    obtain ⟨uT, hTSort⟩ := hfT'.regular
    obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hLW dep Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
    have hTP' := hTP (.sort uT) hTSort
    have hfP' : L.E[Γ] ⊢ (f'{ls}).subst sub : P' := Defeq.defeqDF hTP' hfT'
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
    have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTP'.right
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hfP' hf1)
    have haD₀ : L.E[Γ] ⊢ (a'{ls}).subst sub : D₀ := hDTEq.symm.conv ha1
    obtain ⟨hAB, A', hARep, haA⟩ := ihA.2 L hLA dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub a' hΓ hρ hloc hσB hfm hσA haDen hapt ⟨D₀, haD₀⟩
    have haA' := haA D₀ haD₀
    obtain ⟨hτB, R, hRRep, hBR⟩ :=
      (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB hAB hPRep hTP'.right).1 A' haA'.right (.inl hARep)
    have hBR' := hBR uB₀ (hB₀Ty.inst_congr haA'.right)
    have happB₀ : L.E[Γ] ⊢ .app ((f'{ls}).subst sub) ((a'{ls}).subst sub) : B₀.inst ((a'{ls}).subst sub) :=
      Defeq.appDF hD₀Ty hB₀Ty hfP' haD₀ (hB₀Ty.inst_congr haD₀)
    have hBcongr : L.E[Γ] ⊢ B₀.inst ((a'{ls}).subst sub) ≡ B₀.inst A' : .sort uB₀ :=
      hB₀Ty.inst_congr haA'
    refine ⟨hτB, R, hRRep, ?_⟩
    simpa [Expr.instL_app, Expr.subst_app] using Defeq.defeqDF (hBcongr.trans hBR') happB₀
  | _ => simp_all

theorem sound_appIOAvoids {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {e f a : Std.U32} {T P τ : CVal}
    (hnd : W.node e = some (.App f a))
    (ihF : SoundnessMotive W g Δ (.infer .io σ f T))
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (hAv : PiAvoids W P)
    (ihI : SoundnessMotive W g Δ (.inst P .unused τ)) :
    SoundnessMotive W g Δ (.infer .io σ e τ) := by
  have hfootF : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihF.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
  have hfootP : ∀ c, CValNames W.node P c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihW.1 c hc).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
  have hfoot : ∀ c, CValNames W.node τ c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c := fun c hc =>
    (ihI.1 c hc).mono (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .ofKey (.inl hy)
      · exact hfootP y hy
      · cases hy)
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @app _ _ _ _ _ _ _ f' a' hnd' hfDen _ =>
    rw [hLnd] at hnd'; cases hnd'
    have hfpt : ExprProjTeleOK L.E L.B L.nodes f f' := by
      cases hpt with | app hnd2 hf2 _ => rw [hLnd] at hnd2; cases hnd2; exact hf2 | _ => simp_all
    have hLF := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .io σ f T)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
    have hLW := hL.mono (K₁ := Form.inputNames W Δ (.whnf T P)) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
    have hLI := hL.mono (K₁ := Form.inputNames W Δ (.inst P .unused τ)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootP y hy; cases hy)
    obtain ⟨U₀, hU₀⟩ := hty
    simp only [Expr.instL_app, Expr.subst_app] at hU₀
    obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv hU₀
    have hσF : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W f i) :=
      hσ.mono (fun _ hi hav => hi (avoids_app_left hnd hav))
    obtain ⟨hTB, T', hTRep, hfT'⟩ := ihF.2 L hLF dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub f' hΓ hρ hloc hσB hfm hσF hfDen hfpt ⟨_, hf1⟩
    obtain ⟨uT, hTSort⟩ := hfT'.regular
    obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hLW dep Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
    have hTP' := hTP (.sort uT) hTSort
    have hfP' : L.E[Γ] ⊢ (f'{ls}).subst sub : P' := Defeq.defeqDF hTP' hfT'
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
    have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTP'.right
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hfP' hf1)
    have haD₀ : L.E[Γ] ⊢ (a'{ls}).subst sub : D₀ := hDTEq.symm.conv ha1
    obtain ⟨hτB, R, hRRep, hBR⟩ :=
      (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB .unused hPRep hTP'.right).1
        ((a'{ls}).subst sub) haD₀ (.inr ⟨rfl, hAv⟩)
    have hBR' := hBR uB₀ (hB₀Ty.inst_congr haD₀)
    have happB₀ : L.E[Γ] ⊢ .app ((f'{ls}).subst sub) ((a'{ls}).subst sub) : B₀.inst ((a'{ls}).subst sub) :=
      Defeq.appDF hD₀Ty hB₀Ty hfP' haD₀ (hB₀Ty.inst_congr haD₀)
    refine ⟨hτB, R, hRRep, ?_⟩
    simpa [Expr.instL_app, Expr.subst_app] using Defeq.defeqDF hBR' happB₀
  | _ => simp_all

theorem sound_appFullAvoids {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {e f a : Std.U32} {T P D ta τ : CVal} {dir : Bool}
    (hnd : W.node e = some (.App f a))
    (ihF : SoundnessMotive W g Δ (.infer .full σ f T))
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihD : SoundnessMotive W g Δ (.dom P D))
    (ihA : SoundnessMotive W g Δ (.infer .full σ a ta))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv D ta))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ta D))
    (hAv : PiAvoids W P)
    (ihI : SoundnessMotive W g Δ (.inst P .unused τ)) :
    SoundnessMotive W g Δ (.infer .full σ e τ) := by
  have hIO : MotiveInferIO W g Δ σ e τ := sound_appIOAvoids hnd ihF.1 ihW hpi hAv ihI
  refine ⟨hIO, fun hu L hL hps hLu dep n k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  have hfootF : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihF.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
  have hfootP : ∀ c, CValNames W.node P c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihW.1 c hc).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
  have hfootD : ∀ c, CValNames W.node D c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihD.1 c hc).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootP y hy)
  have hfootTa : ∀ c, CValNames W.node ta c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihA.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hLF := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ f T)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd hy)))
  have hLA := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ a ta)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hLW := hL.mono (K₁ := Form.inputNames W Δ (.whnf T P)) (fun y hy => by
    rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootF y hy)
  have hLD := hL.mono (K₁ := Form.inputNames W Δ (.dom P D)) (fun y hy => by
    rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootP y hy)
  have hLI := hL.mono (K₁ := Form.inputNames W Δ (.inst P .unused τ)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootP y hy; cases hy)
  have hσF : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W f i) :=
    hσ.mono (fun _ hi hav => hi (avoids_app_left hnd hav))
  have hσA : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W a i) :=
    hσ.mono (fun _ hi hav => hi (avoids_app_right hnd hav))
  obtain ⟨hTB, f', T', hfDen, hfpt, hTRep, hfTy, hfAlt⟩ :=
    ihF.2 hu L hLF hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσF
  obtain ⟨uT, hTSort⟩ := hfTy.regular
  obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hLW dep Γ ρ T' hΓ hρ hloc.2 hTB hTRep ⟨.sort uT, hTSort⟩
  have hTP' := hTP (.sort uT) hTSort
  have hfP' : L.E[Γ] ⊢ f'.subst sub : P' := Defeq.defeqDF hTP' hfTy
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
  have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hDB, D', hDRep, hDEq⟩ := ihD.2.1 L hLD dep Γ ρ D₀ B₀ hΓ hρ hloc.2 hPB (.inl hPRep) ⟨uD₀, hD₀Ty⟩
  have hDEq' := hDEq uD₀ hD₀Ty
  obtain ⟨htaB, a', ta', haDen, hapt, htaRep, haTy, haAlt⟩ :=
    ihA.2 hu L hLA hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσA
  obtain ⟨uTa, htaSort⟩ := haTy.regular
  have hDtaEq : L.E[Γ] ⊢ D' ≡ ta' : .sort uD₀ := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv D ta)) (fun y hy => by
        rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootD y hy; exact hfootTa y hy)
      exact ihC1 hdir L hLC dep Γ ρ D' ta' (.sort uD₀) (.sort uTa) hΓ hρ hloc.2 hDB htaB hDRep htaRep hDEq'.right htaSort
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv ta D)) (fun y hy => by
        rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootTa y hy; exact hfootD y hy)
      have hsym := ihC2 hdir L hLC dep Γ ρ ta' D' (.sort uTa) (.sort uD₀) hΓ hρ hloc.2 htaB hDB htaRep hDRep htaSort hDEq'.right
      exact Defeq.retype L.hE hΓ hsym.symm hDEq'.right
  have haD₀ : L.E[Γ] ⊢ a'.subst sub : D₀ := Defeq.defeqDF (hDEq'.trans hDtaEq).symm haTy
  obtain ⟨hτB, R, hRRep, hBR⟩ :=
    (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc.2 hPB .unused hPRep hTP'.right).1
      (a'.subst sub) haD₀ (.inr ⟨rfl, hAv⟩)
  have hBR' := hBR uB₀ (hB₀Ty.inst_congr haD₀)
  have happTy : L.E[Γ] ⊢ .app (f'.subst sub) (a'.subst sub) : R :=
    Defeq.defeqDF hBR' (Defeq.appDF hD₀Ty hB₀Ty hfP' haD₀ (hB₀Ty.inst_congr haD₀))
  refine ⟨hτB, .app f' a', R, .app hLnd hfDen haDen, .app hLnd hfpt hapt, hRRep, happTy, fun e₂ hd₂ => ?_⟩
  cases hd₂ with
  | app hnd2 hf2 ha2 =>
    rw [hLnd] at hnd2; cases hnd2
    have hfEq : L.E[Γ] ⊢ f'.subst sub ≡ _ : .forallE D₀ B₀ := Defeq.defeqDF hTP' (hfAlt _ hf2)
    have haEq : L.E[Γ] ⊢ a'.subst sub ≡ _ : D₀ := Defeq.defeqDF (hDEq'.trans hDtaEq).symm (haAlt _ ha2)
    exact Defeq.defeqDF hBR' (Defeq.appDF hD₀Ty hB₀Ty hfEq haEq (hB₀Ty.inst_congr haEq))
  | _ => simp_all

theorem sound_appFullLamClosed {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {e f dom body a : Std.U32} {dt : CVal} {u : Lvl} {d : CVal}
    {k : Nat} {bt ta : CVal} {dir : Bool}
    (hnd : W.node e = some (.App f a))
    (hndF : W.node f = some (.Lam dom body))
    (ihDom : SoundnessMotive W g Δ (.infer .full σ dom dt))
    (ihDtW : SoundnessMotive W g Δ (.whnf dt (.sort u)))
    (ihEvD : SoundnessMotive W g Δ (.eval σ dom d))
    (hσBk : σ.Below k) (hdBk : d.Below k)
    (ihBody : SoundnessMotive W g Δ (.infer .full (σ.push (.rigidVar k d)) body bt))
    (ihA : SoundnessMotive W g Δ (.infer .full σ a ta))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv d ta))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ta d))
    (hbt0 : bt.Below 0) :
    SoundnessMotive W g Δ (.infer .full σ e bt) := by
  have hfootD : ∀ c, CValNames W.node d c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e bt)) c := fun c hc =>
    (ihEvD.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.appL hnd (.lamDom hndF hy))))
  have hfootBody : ∀ x, Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k d)) body bt) x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e bt)) x := by
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · cases hx with
        | neuHead hh => cases hh with | rigid h => exact hfootD x h
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.appL hnd (.lamBody hndF hx))))
  have hfoot : ∀ c, CValNames W.node bt c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e bt)) c := fun c hc =>
    (ihBody.1.1 c hc).mono hfootBody
  have hIO : MotiveInferIO W g Δ σ e bt := by
    refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ len m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLndF := hL.nodesAgree f _ hndF
    have hLEvD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ dom d)) (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .inl hy
      · exact .inr (.inl hy)
      · exact .inr (.inr (.appL hnd (.lamDom hndF hy))))
    have hLBody := hL.mono (K₁ := Form.inputNames W Δ (.infer .io (σ.push (.rigidVar k d)) body bt)) hfootBody
    cases hden with
    | @app _ _ _ _ _ _ _ f' a' hnd' hfDen _ =>
      rw [hLnd] at hnd'; cases hnd'
      cases hfDen with
      | @lam _ _ _ _ _ _ _ d' b' hndF' hdDen hbDen =>
        rw [hLndF] at hndF'; cases hndF'
        have ⟨hdpt, hbpt⟩ : ExprProjTeleOK L.E L.B L.nodes dom d' ∧ ExprProjTeleOK L.E L.B L.nodes body b' := by
          cases hpt with
          | app hnd2 hf2 _ =>
            rw [hLnd] at hnd2; cases hnd2
            cases hf2 with
            | lam hnd3 hd3 hb3 => rw [hLndF] at hnd3; cases hnd3; exact ⟨hd3, hb3⟩
            | _ => simp_all
          | _ => simp_all
        obtain ⟨U₀, hU₀⟩ := hty
        simp only [Expr.instL_app, Expr.subst_app, Expr.inst_lam, Expr.subst_lam] at hU₀
        obtain ⟨D₁, B₁, hlam1, ha1, _⟩ := Defeq.app_inv hU₀
        obtain ⟨B₂, hb2, hPiEq⟩ := Defeq.lam_inv hlam1 hΓ
        have ⟨hD1Eq, _⟩ := TypeEq.forallE_inj L.hE hΓ hPiEq
        have ⟨uD, hdSort⟩ := hD1Eq.right
        have haD₀ : L.E[Γ] ⊢ (a'{ls}).subst sub : (d'{ls}).subst sub := hD1Eq.conv ha1
        have hσD : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W dom i) :=
          hσ.mono (fun _ hi hav => hi (avoids_lam_dom' hndF (avoids_app_left hnd hav)))
        obtain ⟨_, D', hDRep, hDEq⟩ :=
          ihEvD.2 L hLEvD dep Γ ρ ps₀ hnd₀ len Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨.sort uD, hdSort⟩
        have hDEq' := hDEq (.sort uD) hdSort
        have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hDEq'.right⟩
        let ρr := ρ.restrictRigid k
        let ρ' := ρr.extendRigid k
        have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
        have hDRep_r := repC_frame L k Γ ρ ρr d D' hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
        have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k d) (.var (Fin.last n)) :=
          RepC.rigidVar hdBk hDRep_r
        have hσB_base : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W body (i + 1)) :=
          hσ.mono (fun _ hi hav => hi (avoids_lam_body' hndF (avoids_app_left hnd hav)))
        have hσB_r := cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base
        have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') hσB_r
        have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k d)) ps₀ hnd₀ (len + 1)
            ls sub.lift (fun i => ¬ Avoids W body i) := by
          have h1 := hσB_w.push (sup := fun i => ¬ Avoids W body i) hRigidRep
            ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
          rwa [subst_wk_extend_last] at h1
        have hb2' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : B₂ := Defeq.snocConv hDEq' hb2
        obtain ⟨_, bt', hbtRep, hbtTy⟩ :=
          ihBody.1.2 L hLBody (k + 1) (Γ.snoc D') ρ' ps₀ hnd₀ (len + 1) (Ξ.snocVar d')
            (Leap.EndStatement.liftFree φ) ls sub.lift b'
            hΓD' RigidDomBelow.restrict.extend hloc'
            ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hdBk)) hfm.lift hpushRep hbDen hbpt ⟨B₂, hb2'⟩
        have hbtTy₀ : L.E[Γ.snoc ((d'{ls}).subst sub)] ⊢ (b'{ls}).subst sub.lift : bt' :=
          Defeq.snocConv hDEq'.symm hbtTy
        have ⟨uBt, hbtSort₀⟩ := hbtTy₀.regular
        have hlamTy : L.E[Γ] ⊢ .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) :
            .forallE ((d'{ls}).subst sub) bt' :=
          Defeq.lamDF hdSort hbtSort₀ hbtSort₀ hbtTy₀ hbtTy₀
        have happTy : L.E[Γ] ⊢ .app (.lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift)) ((a'{ls}).subst sub) :
            bt'.inst ((a'{ls}).subst sub) :=
          Defeq.appDF hdSort hbtSort₀ hlamTy haD₀ (hbtSort₀.inst_congr haD₀)
        have haD' : L.E[Γ] ⊢ (a'{ls}).subst sub : D' := Defeq.defeqDF hDEq' haD₀
        have hbtRepInst : RepC W L Γ ρ bt (bt'.inst ((a'{ls}).subst sub)) :=
          repC_inst_of_below_zero (ρ₁ := ρ') (ρ₂ := ρ) rfl hΓ haD' hbt0 hbtRep
        refine ⟨hbt0.mono (Nat.zero_le dep), bt'.inst ((a'{ls}).subst sub), hbtRepInst, ?_⟩
        simpa [Expr.instL_app, Expr.subst_app, Expr.inst_lam, Expr.subst_lam] using happTy
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  refine ⟨hIO, fun hu L hL hps hLu dep n len Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  have hLndF := hL.nodesAgree f _ hndF
  have hLDom := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ dom dt)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd (.lamDom hndF hy))))
  have hfootDt : ∀ c, CValNames W.node dt c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e bt)) c := fun c hc =>
    (ihDom.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd (.lamDom hndF hy))))
  have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u))) (fun y hy => by
    rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
  have hLEvD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ dom d)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appL hnd (.lamDom hndF hy))))
  have hLBody := hL.mono (K₁ := Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k d)) body bt)) hfootBody
  have hLA := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ a ta)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hfootTa : ∀ c, CValNames W.node ta c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e bt)) c := fun c hc =>
    (ihA.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.appR hnd hy)))
  have hσD : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i) :=
    hσ.mono (fun _ hi hav => hi (avoids_lam_dom' hndF (avoids_app_left hnd hav)))
  have hσA : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W a i) :=
    hσ.mono (fun _ hi hav => hi (avoids_app_right hnd hav))
  obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, hdAlt⟩ :=
    ihDom.2 hu L hLDom hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
  obtain ⟨uDt, hdtSort⟩ := hdTy.regular
  obtain ⟨_, su', hsuRep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
  cases hsuRep with
  | @sort _ u' _ =>
    have hdSort : L.E[Γ] ⊢ d'.subst sub : .sort u' := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdTy
    have hdSort_instL : L.E[Γ] ⊢ (d'{Level.param (ℓ := L.ps.length)}).subst sub : .sort u' := by simpa using hdSort
    obtain ⟨hDB, D', hDRep, hDEq⟩ :=
      ihEvD.2 L hLEvD dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt ⟨.sort u', hdSort_instL⟩
    have hDEq' : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort u' := by simpa using hDEq (.sort u') hdSort_instL
    have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨u', hDEq'.right⟩
    have hDsubXi : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort u' :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdSort
    have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx (hDsubXi.symm.trans hDEq')))
    have hsubEq' : SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst :=
      substEquiv_lift hsubEq
    let ρr := ρ.restrictRigid k
    let ρ' := ρr.extendRigid k
    have hloc' : LocalsOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
    have hDRep_r := repC_frame L k Γ ρ ρr d D' hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
    have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k d) (.var (Fin.last n)) :=
      RepC.rigidVar hdBk hDRep_r
    have hσB_base : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W body (i + 1)) :=
      hσ.mono (fun _ hi hav => hi (avoids_lam_body' hndF (avoids_app_left hnd hav)))
    have hσB_r := cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base
    have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') hσB_r
    have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k d)) L.ps L.hnodup (len + 1)
        Level.param sub.lift (fun i => ¬ Avoids W body i) := by
      have h1 := hσB_w.push (sup := fun i => ¬ Avoids W body i) hRigidRep
        ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
      rwa [subst_wk_extend_last] at h1
    obtain ⟨_, b', bt', hbDen, hbpt, hbtRep, hbTy, hbAlt⟩ :=
      ihBody.2 hu L hLBody hps hLu (k + 1) (Γ.snoc D') ρ' (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) sub.lift
        hΓD' hctx' hsubEq' RigidDomBelow.restrict.extend hloc'
        ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hdBk)) (by simpa using hσid) hfm.lift hpushRep
    obtain ⟨htaB, a', ta', haDen, hapt, htaRep, haTy, haAlt⟩ :=
      ihA.2 hu L hLA hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσA
    obtain ⟨uTa, htaSort⟩ := haTy.regular
    have hDtaEq : L.E[Γ] ⊢ D' ≡ ta' : .sort u' := by
      cases hdir : dir with
      | true =>
        have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv d ta)) (fun y hy => by
          rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootD y hy; exact hfootTa y hy)
        exact ihC1 hdir L hLC dep Γ ρ D' ta' (.sort u') (.sort uTa) hΓ hρ hloc.2 hDB htaB hDRep htaRep hDEq'.right htaSort
      | false =>
        have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv ta d)) (fun y hy => by
          rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootTa y hy; exact hfootD y hy)
        have hsym := ihC2 hdir L hLC dep Γ ρ ta' D' (.sort uTa) (.sort u') hΓ hρ hloc.2 htaB hDB htaRep hDRep htaSort hDEq'.right
        exact Defeq.retype L.hE hΓ hsym.symm hDEq'.right
    have haD' : L.E[Γ] ⊢ a'.subst sub : D' := Defeq.defeqDF hDtaEq.symm haTy
    have haD₀ : L.E[Γ] ⊢ a'.subst sub : d'.subst sub := Defeq.defeqDF hDEq'.symm haD'
    have hbTy₀ : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : bt' := Defeq.snocConv hDEq'.symm hbTy
    obtain ⟨uBt, hbtSort₀⟩ := hbTy₀.regular
    have hlamTy : L.E[Γ] ⊢ .lam (d'.subst sub) (b'.subst sub.lift) : .forallE (d'.subst sub) bt' :=
      Defeq.lamDF hdSort hbtSort₀ hbtSort₀ hbTy₀ hbTy₀
    have happTy : L.E[Γ] ⊢ .app (.lam (d'.subst sub) (b'.subst sub.lift)) (a'.subst sub) :
        bt'.inst (a'.subst sub) :=
      Defeq.appDF hdSort hbtSort₀ hlamTy haD₀ (hbtSort₀.inst_congr haD₀)
    have hbtRepInst : RepC W L Γ ρ bt (bt'.inst (a'.subst sub)) :=
      repC_inst_of_below_zero (ρ₁ := ρ') (ρ₂ := ρ) rfl hΓ haD' hbt0 hbtRep
    refine ⟨hbt0.mono (Nat.zero_le dep), .app (.lam d' b') a', bt'.inst (a'.subst sub),
      .app hLnd (.lam hLndF hdDen hbDen) haDen, .app hLnd (.lam hLndF hdpt hbpt) hapt,
      hbtRepInst, happTy, fun e₂ hd₂ => ?_⟩
    cases hd₂ with
    | @app _ _ _ _ _ _ _ f₂ a₂ hnd2 hf2 ha2 =>
      rw [hLnd] at hnd2; cases hnd2
      cases hf2 with
      | @lam _ _ _ _ _ _ _ d₂ b₂ hndF2 hd2 hb2 =>
        rw [hLndF] at hndF2; cases hndF2
        have hdEq : L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort u' := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) (hdAlt d₂ hd2)
        have hdXi : L.E[Ξ.toCtx] ⊢ d'.subst Ξ.letSubst ≡ d₂.subst Ξ.letSubst : .sort u' :=
          ctxEquiv_toLeft hctx ((hDsubXi.symm.trans hdEq).trans
            (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdEq.right))
        have hb2' := exprDenotes_snocVar_conv hdXi.symm hb2
        have hbEq' : L.E[Γ.snoc D'] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : bt' := hbAlt b₂ hb2'
        have hbEq₀ : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : bt' := Defeq.snocConv hDEq'.symm hbEq'
        have hlamEq : L.E[Γ] ⊢ .lam (d'.subst sub) (b'.subst sub.lift) ≡ .lam (d₂.subst sub) (b₂.subst sub.lift) :
            .forallE (d'.subst sub) bt' :=
          Defeq.lamDF hdEq hbtSort₀ (Defeq.snocConv hdEq hbtSort₀) hbEq₀ (Defeq.snocConv hdEq hbEq₀)
        have haEq : L.E[Γ] ⊢ a'.subst sub ≡ a₂.subst sub : d'.subst sub :=
          Defeq.defeqDF (hDEq'.trans hDtaEq).symm (haAlt a₂ ha2)
        exact Defeq.appDF hdSort hbtSort₀ hlamEq haEq (hbtSort₀.inst_congr haEq)
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

theorem sound_inferAgree {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {σ σ' : CEnv} {e : Std.U32} {τ : CVal}
    (hagree : Agree W e σ' σ)
    (hres : σ'.Restricts σ)
    (ih : SoundnessMotive W g Δ (.infer gr σ' e τ)) :
    SoundnessMotive W g Δ (.infer gr σ e τ) := by
  have hfootSub : ∀ x, Form.inputNames W Δ (.infer .io σ' e τ) x →
      Form.inputNames W Δ (.infer .io σ e τ) x := by
    rintro x (hx | hx | hx)
    · exact .inl hx
    · exact .inr (.inl (cEnvNames_of_restricts hres hx))
    · exact .inr (.inr hx)
  have hIO_of : MotiveInferIO W g Δ σ' e τ → MotiveInferIO W g Δ σ e τ := fun hI =>
    ⟨fun c hc => (hI.1 c hc).of_sub hfootSub,
      fun L hL d n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty =>
        hI.2 L (hL.of_sub hfootSub) d Γ ρ ps₀ hnd₀ k Ξ φ ls sub e' hΓ hρ hloc
          (cEnvBelow_of_restricts hres hσB) hfm (cEnvRepOn_of_agree_restricts hagree hres hσ) hden hpt hty⟩
  cases gr with
  | io => exact hIO_of ih
  | full =>
    refine ⟨hIO_of ih.1, fun hu L hL hps hLu d n k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
    exact ih.2 hu L (hL.of_sub hfootSub) hps hLu d Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc
      (cEnvBelow_of_restricts hres hσB) (by rwa [hres.noSubst_eq]) hfm
      (cEnvRepOn_of_agree_restricts hagree hres hσ)

theorem sound_lamIO {W : World} {g : GenContextC} {Δ : Ctx}
    {σ σ' : CEnv} {e dom body : Std.U32} {d : CVal}
    (hnd : W.node e = some (.Lam dom body))
    (ihD : SoundnessMotive W g Δ (.eval σ dom d))
    (hagree : Agree W e σ σ')
    (hres : σ'.Restricts σ) :
    SoundnessMotive W g Δ (.infer .io σ e (.lamType d σ' body)) := by
  have hfoot : ∀ c, CValNames W.node (.lamType d σ' body) c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.lamType d σ' body))) c := by
    intro c hc
    cases hc with
    | lamTypeDom hd =>
      exact (ihD.1 c hd).of_sub (fun y hy => by
        rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.lamDom hnd hy)))
    | lamTypeEnv he => exact .ofKey (.inr (.inl (cEnvNames_of_restricts hres he)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
  refine ⟨hfoot, fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @lam _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
    rw [hLnd] at hnd'; cases hnd'
    have ⟨hdpt, hbpt⟩ : ExprProjTeleOK L.E L.B L.nodes dom d' ∧ ExprProjTeleOK L.E L.B L.nodes body b' := by
      cases hpt with | lam hnd2 hd2 hb2 => rw [hLnd] at hnd2; cases hnd2; exact ⟨hd2, hb2⟩ | _ => simp_all
    obtain ⟨T₀, hT₀⟩ := hty
    simp only [Expr.inst_lam, Expr.subst_lam] at hT₀
    obtain ⟨B₀, hb0, hPiEq⟩ := Defeq.lam_inv hT₀ hΓ
    have ⟨_, hPiS⟩ := hPiEq.right
    have ⟨⟨uD, hdSort⟩, _⟩ := Defeq.forallE_inv hPiS
    have hLD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ dom d)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.lamDom hnd hy)))
    have hσD : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W dom i) :=
      hσ.mono (fun _ hi hav => hi (avoids_lam_dom' hnd hav))
    obtain ⟨hdB, D', hDRep, hDEq⟩ :=
      ihD.2 L hLD dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨.sort uD, hdSort⟩
    have hDEq' := hDEq (.sort uD) hdSort
    have hb0' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : B₀ := Defeq.snocConv hDEq' hb0
    have hσ'B := cEnvBelow_of_restricts hres hσB
    have hcellEx : ∀ idx : Fin k, ∃ v, (¬ Avoids W body (idx.val + 1) →
        σ'.cell idx.val = some v ∧ RepC W L Γ ρ v (sub ⟨k - 1 - idx.val, by omega⟩)) := by
      intro idx
      by_cases hnav : ¬ Avoids W body (idx.val + 1)
      · have hnavE : ¬ Avoids W e idx.val := fun hav => hnav (avoids_lam_body' hnd hav)
        obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 idx.val idx.isLt hnavE
        exact ⟨v, fun _ => ⟨(hagree.2 idx.val hnavE).symm.trans hcell, hrep⟩⟩
      · exact ⟨.unused, fun h => absurd h hnav⟩
    choose vals hvals using hcellEx
    have hltRep : RepC W L Γ ρ (.lamType d σ' body) (.forallE D' B₀) :=
      RepC.lamType vals hDRep (by simpa [hres.subst_eq] using hσ.1) hσ.2.1 hfm
        (fun j v hv => hσ.2.2.1 j v (hres.2 j v hv))
        (fun i hi hnav => (hvals ⟨i, hi⟩ hnav).1)
        (fun i hi hnav => (hvals ⟨i, hi⟩ hnav).2)
        hbDen hbpt hb0'
    obtain ⟨uB, hBSort⟩ := hb0.regular
    have hlamTy : L.E[Γ] ⊢ .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) : .forallE D' B₀ := by
      have h1 : L.E[Γ] ⊢ .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) :
          .forallE ((d'{ls}).subst sub) B₀ :=
        Defeq.lamDF hdSort hBSort hBSort hb0 hb0
      have hpiConv : L.E[Γ] ⊢ .forallE ((d'{ls}).subst sub) B₀ ≡ .forallE D' B₀ : .sort (uD.imax uB) :=
        Defeq.forallEDF hDEq' hBSort (Defeq.snocConv hDEq' hBSort)
      exact Defeq.defeqDF hpiConv h1
    refine ⟨.lamType hdB hσ'B, .forallE D' B₀, hltRep, ?_⟩
    simpa [Expr.inst_lam, Expr.subst_lam] using hlamTy
  | _ => simp_all

theorem sound_inferPi {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {σ : CEnv} {e dom body : Std.U32} {dt : CVal} {u₁ : Lvl} {d : CVal}
    {k : Nat} {bt : CVal} {u₂ : Lvl}
    (hnd : W.node e = some (.Pi dom body))
    (ihDom : SoundnessMotive W g Δ (.infer gr σ dom dt))
    (ihDtW : SoundnessMotive W g Δ (.whnf dt (.sort u₁)))
    (ihEvD : SoundnessMotive W g Δ (.eval σ dom d))
    (hσBk : σ.Below k) (hdBk : d.Below k)
    (ihBody : SoundnessMotive W g Δ (.infer gr (σ.push (.rigidVar k d)) body bt))
    (ihBtW : SoundnessMotive W g Δ (.whnf bt (.sort u₂))) :
    SoundnessMotive W g Δ (.infer gr σ e (.sort (u₁.imax u₂))) := by
  have hfootD : ∀ c, CValNames W.node d c →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.sort (u₁.imax u₂)))) c := fun c hc =>
    (ihEvD.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
  have hfootBody : ∀ x, Form.inputNames W Δ (.infer .io (σ.push (.rigidVar k d)) body bt) x →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.sort (u₁.imax u₂)))) x := by
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · cases hx with
        | neuHead hh => cases hh with | rigid h => exact hfootD x h
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.piBody hnd hx)))
  have hIO_of : MotiveInferIO W g Δ σ dom dt →
      MotiveInferIO W g Δ (σ.push (.rigidVar k d)) body bt →
      MotiveInferIO W g Δ σ e (.sort (u₁.imax u₂)) := fun hDomIO hBodyIO => by
    refine ⟨(fun _ hc => by cases hc),
      fun L hL dep n Γ ρ ps₀ hnd₀ len m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLDom := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .io σ dom dt)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
    have hfootDt : ∀ c, CValNames W.node dt c →
        CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.sort (u₁.imax u₂)))) c := fun c hc =>
      (hDomIO.1 c hc).of_sub (fun y hy => by
        rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
    have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u₁))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
    have hLEvD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ dom d)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
    have hLBody := hL.mono (K₁ := Form.inputNames W Δ (.infer .io (σ.push (.rigidVar k d)) body bt)) hfootBody
    have hfootBt : ∀ c, CValNames W.node bt c →
        CFootprint W g (Form.inputNames W Δ (.infer .io σ e (.sort (u₁.imax u₂)))) c := fun c hc =>
      (hBodyIO.1 c hc).mono hfootBody
    have hLBtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf bt (.sort u₂))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootBt y hy)
    cases hden with
    | @pi _ _ _ _ _ _ _ d' b' hnd' hdDen hbDen =>
      rw [hLnd] at hnd'; cases hnd'
      have ⟨hdpt, hbpt⟩ : ExprProjTeleOK L.E L.B L.nodes dom d' ∧ ExprProjTeleOK L.E L.B L.nodes body b' := by
        cases hpt with | pi hnd2 hd2 hb2 => rw [hLnd] at hnd2; cases hnd2; exact ⟨hd2, hb2⟩ | _ => simp_all
      obtain ⟨T₀, hT₀⟩ := hty
      simp only [Expr.inst_forallE, Expr.subst_forallE] at hT₀
      obtain ⟨⟨uD₀, hdSort₀⟩, ⟨uB₀, hbSort₀⟩⟩ := Defeq.forallE_inv hT₀
      have hσD : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W dom i) :=
        hσ.mono (fun _ hi hav => hi (avoids_pi_dom' hnd hav))
      obtain ⟨hdtB, dt', hdtRep, hdDt⟩ :=
        hDomIO.2 L hLDom dep Γ ρ ps₀ hnd₀ len Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨_, hdSort₀⟩
      obtain ⟨uDt, hdtSort⟩ := hdDt.regular
      obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc hdtB hdtRep ⟨.sort uDt, hdtSort⟩
      cases hsu₁Rep with
      | @sort _ lv₁ hlv₁ =>
        have hdLv₁ : L.E[Γ] ⊢ (d'{ls}).subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdDt
        obtain ⟨_, D', hDRep, hDEq⟩ :=
          ihEvD.2 L hLEvD dep Γ ρ ps₀ hnd₀ len Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨.sort lv₁, hdLv₁⟩
        have hDEq' := hDEq (.sort lv₁) hdLv₁
        have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hDEq'.right⟩
        let ρr := ρ.restrictRigid k
        let ρ' := ρr.extendRigid k
        have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
        have hDRep_r := repC_frame L k Γ ρ ρr d D' hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
        have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k d) (.var (Fin.last n)) :=
          RepC.rigidVar hdBk hDRep_r
        have hσB_base : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W body (i + 1)) :=
          hσ.mono (fun _ hi hav => hi (avoids_pi_body' hnd hav))
        have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base)
        have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k d)) ps₀ hnd₀ (len + 1)
            ls sub.lift (fun i => ¬ Avoids W body i) := by
          have h1 := hσB_w.push (sup := fun i => ¬ Avoids W body i) hRigidRep
            ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
          rwa [subst_wk_extend_last] at h1
        have hbSort' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : .sort uB₀ := Defeq.snocConv hDEq' hbSort₀
        obtain ⟨hbtB, bt', hbtRep, hbBt⟩ :=
          hBodyIO.2 L hLBody (k + 1) (Γ.snoc D') ρ' ps₀ hnd₀ (len + 1) (Ξ.snocVar d')
            (Leap.EndStatement.liftFree φ) ls sub.lift b'
            hΓD' RigidDomBelow.restrict.extend hloc'
            ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hdBk)) hfm.lift hpushRep hbDen hbpt ⟨_, hbSort'⟩
        obtain ⟨uBt, hbtSort⟩ := hbBt.regular
        obtain ⟨_, su₂', hsu₂Rep, hbtW⟩ :=
          ihBtW.2 L hLBtW (k + 1) (Γ.snoc D') ρ' bt' hΓD' RigidDomBelow.restrict.extend hloc' hbtB hbtRep ⟨.sort uBt, hbtSort⟩
        cases hsu₂Rep with
        | @sort _ lv₂ hlv₂ =>
          have hbLv₂ : L.E[Γ.snoc ((d'{ls}).subst sub)] ⊢ (b'{ls}).subst sub.lift : .sort lv₂ :=
            Defeq.snocConv hDEq'.symm (Defeq.defeqDF (hbtW (.sort uBt) hbtSort) hbBt)
          refine ⟨.sort, .sort (lv₁.imax lv₂), .sort (hlv₁.imax hlv₂), ?_⟩
          simpa [Expr.inst_forallE, Expr.subst_forallE] using Defeq.forallEDF hdLv₁ hbLv₂ hbLv₂
    | _ => simp_all
  cases gr with
  | io => exact hIO_of ihDom ihBody
  | full =>
    refine ⟨hIO_of ihDom.1 ihBody.1, fun hu L hL hps hLu dep n len Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
    have hLnd := hL.nodesAgree e _ hnd
    have hLDom := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ dom dt)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
    have hfootDt : ∀ c, CValNames W.node dt c →
        CFootprint W g (Form.inputNames W Δ (.infer .full σ e (.sort (u₁.imax u₂)))) c := fun c hc =>
      (ihDom.1.1 c hc).of_sub (fun y hy => by
        rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
    have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u₁))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
    have hLEvD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ dom d)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.piDom hnd hy)))
    have hLBody := hL.mono (K₁ := Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k d)) body bt)) hfootBody
    have hfootBt : ∀ c, CValNames W.node bt c →
        CFootprint W g (Form.inputNames W Δ (.infer .full σ e (.sort (u₁.imax u₂)))) c := fun c hc =>
      (ihBody.1.1 c hc).mono hfootBody
    have hLBtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf bt (.sort u₂))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootBt y hy)
    have hσD : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i) :=
      hσ.mono (fun _ hi hav => hi (avoids_pi_dom' hnd hav))
    obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, hdAlt⟩ :=
      ihDom.2 hu L hLDom hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
    obtain ⟨uDt, hdtSort⟩ := hdTy.regular
    obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
    cases hsu₁Rep with
    | @sort _ lv₁ hlv₁ =>
      have hdLv₁ : L.E[Γ] ⊢ d'.subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdTy
      have hdLv₁_instL : L.E[Γ] ⊢ (d'{Level.param (ℓ := L.ps.length)}).subst sub : .sort lv₁ := by simpa using hdLv₁
      obtain ⟨_, D', hDRep, hDEq⟩ :=
        ihEvD.2 L hLEvD dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt ⟨.sort lv₁, hdLv₁_instL⟩
      have hDEq' : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁ := by simpa using hDEq (.sort lv₁) hdLv₁_instL
      have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hDEq'.right⟩
      have hDsubXi : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort lv₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdLv₁
      have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') :=
        .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx (hDsubXi.symm.trans hDEq')))
      have hsubEq' : SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst :=
        substEquiv_lift hsubEq
      let ρr := ρ.restrictRigid k
      let ρ' := ρr.extendRigid k
      have hloc' : LocalsOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
      have hDRep_r := repC_frame L k Γ ρ ρr d D' hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
      have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k d) (.var (Fin.last n)) :=
        RepC.rigidVar hdBk hDRep_r
      have hσB_base : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W body (i + 1)) :=
        hσ.mono (fun _ hi hav => hi (avoids_pi_body' hnd hav))
      have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base)
      have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k d)) L.ps L.hnodup (len + 1)
          Level.param sub.lift (fun i => ¬ Avoids W body i) := by
        have h1 := hσB_w.push (sup := fun i => ¬ Avoids W body i) hRigidRep
          ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
        rwa [subst_wk_extend_last] at h1
      obtain ⟨hbtB, b', bt', hbDen, hbpt, hbtRep, hbTy, hbAlt⟩ :=
        ihBody.2 hu L hLBody hps hLu (k + 1) (Γ.snoc D') ρ' (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) sub.lift
          hΓD' hctx' hsubEq' RigidDomBelow.restrict.extend hloc'
          ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hdBk)) (by simpa using hσid) hfm.lift hpushRep
      obtain ⟨uBt, hbtSort⟩ := hbTy.regular
      obtain ⟨_, su₂', hsu₂Rep, hbtW⟩ :=
        ihBtW.2 L hLBtW (k + 1) (Γ.snoc D') ρ' bt' hΓD' RigidDomBelow.restrict.extend hloc'.2 hbtB hbtRep ⟨.sort uBt, hbtSort⟩
      cases hsu₂Rep with
      | @sort _ lv₂ hlv₂ =>
        have hbLv₂' : L.E[Γ.snoc D'] ⊢ b'.subst sub.lift : .sort lv₂ := Defeq.defeqDF (hbtW (.sort uBt) hbtSort) hbTy
        have hbLv₂ : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : .sort lv₂ := Defeq.snocConv hDEq'.symm hbLv₂'
        have hpiTy : L.E[Γ] ⊢ .forallE (d'.subst sub) (b'.subst sub.lift) : .sort (lv₁.imax lv₂) :=
          Defeq.forallEDF hdLv₁ hbLv₂ hbLv₂
        refine ⟨.sort, .forallE d' b', .sort (lv₁.imax lv₂), .pi hLnd hdDen hbDen, .pi hLnd hdpt hbpt,
          .sort (hlv₁.imax hlv₂), hpiTy, fun e₂ hd₂ => ?_⟩
        cases hd₂ with
        | @pi _ _ _ _ _ _ _ d₂ b₂ hnd2 hd2 hb2 =>
          rw [hLnd] at hnd2; cases hnd2
          have hdEq : L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) (hdAlt d₂ hd2)
          have hdXi : L.E[Ξ.toCtx] ⊢ d'.subst Ξ.letSubst ≡ d₂.subst Ξ.letSubst : .sort lv₁ :=
            ctxEquiv_toLeft hctx ((hDsubXi.symm.trans hdEq).trans
              (Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdEq.right))
          have hb2' := exprDenotes_snocVar_conv hdXi.symm hb2
          have hbEq' : L.E[Γ.snoc D'] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : .sort lv₂ :=
            Defeq.defeqDF (hbtW (.sort uBt) hbtSort) (hbAlt b₂ hb2')
          have hbEq₀ : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift ≡ b₂.subst sub.lift : .sort lv₂ :=
            Defeq.snocConv hDEq'.symm hbEq'
          exact Defeq.forallEDF hdEq hbEq₀ (Defeq.snocConv hdEq hbEq₀)
        | _ => simp_all

theorem sound_letIO {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {e t v b : Std.U32} {x τ : CVal}
    (hnd : W.node e = some (.Let t v b))
    (ihV : SoundnessMotive W g Δ (.eval σ v x))
    (ihB : SoundnessMotive W g Δ (.infer .io (σ.push x) b τ)) :
    SoundnessMotive W g Δ (.infer .io σ e τ) := by
  have hfootB : ∀ y, Form.inputNames W Δ (.infer .io (σ.push x) b τ) y →
      CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) y := by
    rintro y (hy | hy | hy)
    · exact .ofKey (.inl hy)
    · rcases CEnvNames.of_push hy with hy | hy
      · exact (ihV.1 y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letVal hnd hz)))
      · exact .ofKey (.inr (.inl hy))
    · exact .ofKey (.inr (.inr (.letBody hnd hy)))
  refine ⟨fun c hc => (ihB.1 c hc).mono hfootB,
    fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  cases hden with
  | @letE _ _ _ _ _ _ _ _ t' v' b' hnd' _ hvDen hbDen =>
    rw [hLnd] at hnd'; cases hnd'
    have ⟨hvpt, hbpt⟩ : ExprProjTeleOK L.E L.B L.nodes v v' ∧ ExprProjTeleOK L.E L.B L.nodes b b' := by
      cases hpt with | letE hnd2 _ hv2 hb2 => rw [hLnd] at hnd2; cases hnd2; exact ⟨hv2, hb2⟩ | _ => simp_all
    have hLV := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ v x)) (fun z hz => by
      rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letVal hnd hz)))
    have hLB := hL.mono (K₁ := Form.inputNames W Δ (.infer .io (σ.push x) b τ)) hfootB
    obtain ⟨T₀, hT₀⟩ := hty
    simp only [Expr.inst_letE, Expr.subst_letE] at hT₀
    have hzeta := WHRed.zeta_defeq L.hE hΓ hT₀
    rw [Expr.subst_lift_inst] at hzeta
    obtain ⟨_, _, hvTy, _, _⟩ := Defeq.letE_inv hT₀ hΓ
    have hσV : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W v i) :=
      hσ.mono (fun _ hi hav => hi (avoids_let_val' hnd hav))
    obtain ⟨hxB, x', hxRep, hxEq⟩ :=
      ihV.2 L hLV dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub v' hΓ hρ hloc hσB hfm hσV hvDen hvpt ⟨_, hvTy⟩
    have hxEq' := hxEq _ hvTy
    have hσB' : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W b (i + 1)) :=
      hσ.mono (fun _ hi hav => hi (avoids_let_body' hnd hav))
    have hpushRep := hσB'.push (sup := fun i => ¬ Avoids W b i) hxRep ⟨_, hxEq'.right⟩
    have hsubEq : L.E[Γ] ⊢ (b'{ls}).subst (sub.extend ((v'{ls}).subst sub)) ≡
        (b'{ls}).subst (sub.extend x') : T₀ :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (fun w => by
        cases w using Fin.lastCases with
        | last => rw [Subst.extend_last, Subst.extend_last]; exact .inr ⟨_, hxEq'⟩
        | cast w0 => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact .inl rfl) hzeta.right
    obtain ⟨hτB, T', hTRep, hbTy⟩ :=
      ihB.2 L hLB dep Γ ρ ps₀ hnd₀ (k + 1) (Ξ.snocLet t' v') (Leap.EndStatement.liftFree φ) ls (sub.extend x') b'
        hΓ hρ hloc (hσB.push hxB) (FreeMapSound.extend x' hfm) hpushRep hbDen hbpt ⟨T₀, hsubEq.right⟩
    have hT0Eq : L.E[Γ] ⊢ T₀ ≡ T' typ := Defeq.uniqTy L.hE hΓ hsubEq.right hbTy
    refine ⟨hτB, T', hTRep, ?_⟩
    simpa [Expr.inst_letE, Expr.subst_letE] using hT0Eq.conv hT₀
  | _ => simp_all

theorem sound_letFull {W : World} {g : GenContextC} {Δ : Ctx}
    {σ : CEnv} {e t v b : Std.U32} {tt : CVal} {u : Lvl} {vt tv : CVal}
    {dir wrapped : Bool} {x τ : CVal}
    (hnd : W.node e = some (.Let t v b))
    (ihT : SoundnessMotive W g Δ (.infer .full σ t tt))
    (ihTW : SoundnessMotive W g Δ (.whnf tt (.sort u)))
    (ihV : SoundnessMotive W g Δ (.infer .full σ v vt))
    (ihEvT : SoundnessMotive W g Δ (.eval σ t tv))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv tv vt))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv vt tv))
    (ihEvV : SoundnessMotive W g Δ (.eval σ v x))
    (ihB : SoundnessMotive W g Δ
      (.infer .full (σ.push (if wrapped then .neutral (.letVal x tv) List.nil else x)) b τ)) :
    SoundnessMotive W g Δ (.infer .full σ e τ) := by
  have hfootB : ∀ y, Form.inputNames W Δ
      (.infer .full (σ.push (if wrapped then .neutral (.letVal x tv) List.nil else x)) b τ) y →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) y := by
    rintro y (hy | hy | hy)
    · exact .ofKey (.inl hy)
    · rcases CEnvNames.of_push hy with hy | hy
      · cases wrapped with
        | false =>
          exact (ihEvV.1 y hy).of_sub (fun z hz => by
            rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letVal hnd hz)))
        | true =>
          cases hy with
          | neuHead hh =>
            cases hh with
            | letVal hv =>
              exact (ihEvV.1 y hv).of_sub (fun z hz => by
                rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letVal hnd hz)))
            | letTy ht =>
              exact (ihEvT.1 y ht).of_sub (fun z hz => by
                rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letTy hnd hz)))
          | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.inl hy))
    · exact .ofKey (.inr (.inr (.letBody hnd hy)))
  have hIO : MotiveInferIO W g Δ σ e τ := by
    cases wrapped with
    | false => exact sound_letIO hnd ihEvV ihB.1
    | true =>
      refine ⟨fun c hc => (ihB.1.1 c hc).mono hfootB,
        fun L hL dep n Γ ρ ps₀ hnd₀ k m Ξ φ ls sub e' hΓ hρ hloc hσB hfm hσ hden hpt hty => ?_⟩
      have hLnd := hL.nodesAgree e _ hnd
      cases hden with
      | @letE _ _ _ _ _ _ _ _ t' v' b' hnd' htDen hvDen hbDen =>
        rw [hLnd] at hnd'; cases hnd'
        have ⟨htpt, hvpt, hbpt⟩ :
            ExprProjTeleOK L.E L.B L.nodes t t' ∧
            ExprProjTeleOK L.E L.B L.nodes v v' ∧
            ExprProjTeleOK L.E L.B L.nodes b b' := by
          cases hpt with
          | letE hnd2 ht2 hv2 hb2 => rw [hLnd] at hnd2; cases hnd2; exact ⟨ht2, hv2, hb2⟩
          | _ => simp_all
        have hLEvT_io := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ t tv)) (fun z hz => by
          rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letTy hnd hz)))
        have hLEvV_io := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ v x)) (fun z hz => by
          rcases hz with hz | hz | hz; exact .inl hz; exact .inr (.inl hz); exact .inr (.inr (.letVal hnd hz)))
        have hLB_io := hL.mono (K₁ := Form.inputNames W Δ (.infer .io (σ.push (.neutral (.letVal x tv) List.nil)) b τ))
          (fun y hy => hfootB y hy)
        obtain ⟨T₀, hT₀⟩ := hty
        simp only [Expr.inst_letE, Expr.subst_letE] at hT₀
        have hzeta := WHRed.zeta_defeq L.hE hΓ hT₀
        rw [Expr.subst_lift_inst] at hzeta
        obtain ⟨_, ⟨u₀, htSort⟩, hvTy, _, _⟩ := Defeq.letE_inv hT₀ hΓ
        have hσT : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W t i) :=
          hσ.mono (fun _ hi hav => hi (avoids_let_ty' hnd hav))
        have hσV : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W v i) :=
          hσ.mono (fun _ hi hav => hi (avoids_let_val' hnd hav))
        obtain ⟨htvB, tv', htvRep, htvEq⟩ :=
          ihEvT.2 L hLEvT_io dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub t' hΓ hρ hloc hσB hfm hσT htDen htpt ⟨.sort u₀, htSort⟩
        have htvEq' := htvEq (.sort u₀) htSort
        obtain ⟨hxB, x', hxRep, hxEq⟩ :=
          ihEvV.2 L hLEvV_io dep Γ ρ ps₀ hnd₀ k Ξ φ ls sub v' hΓ hρ hloc hσB hfm hσV hvDen hvpt ⟨_, hvTy⟩
        have hxEq' := hxEq _ hvTy
        have hxTv : L.E[Γ] ⊢ x' : tv' := Defeq.defeqDF htvEq' hxEq'.right
        have hletRep : RepC W L Γ ρ (.neutral (.letVal x tv) List.nil) x' := by
          simpa [applyArgs] using RepC.neutral (args' := List.nil) (.letVal hxRep htvRep hxTv) rfl
            (fun i hi => by cases hi)
        have hletB : (CVal.neutral (.letVal x tv) List.nil).Below dep :=
          .neutral (.letVal hxB htvB) (fun _ hm => by cases hm)
        have hσB' : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W b (i + 1)) :=
          hσ.mono (fun _ hi hav => hi (avoids_let_body' hnd hav))
        have hpushRep := hσB'.push (sup := fun i => ¬ Avoids W b i) hletRep ⟨_, hxEq'.right⟩
        have hsubEq : L.E[Γ] ⊢ (b'{ls}).subst (sub.extend ((v'{ls}).subst sub)) ≡
            (b'{ls}).subst (sub.extend x') : T₀ :=
          Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (fun w => by
            cases w using Fin.lastCases with
            | last => rw [Subst.extend_last, Subst.extend_last]; exact .inr ⟨_, hxEq'⟩
            | cast w0 => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact .inl rfl) hzeta.right
        obtain ⟨hτB, T', hTRep, hbTy⟩ :=
          ihB.1.2 L hLB_io dep Γ ρ ps₀ hnd₀ (k + 1) (Ξ.snocLet t' v') (Leap.EndStatement.liftFree φ) ls (sub.extend x') b'
            hΓ hρ hloc (hσB.push hletB) (FreeMapSound.extend x' hfm) hpushRep hbDen hbpt ⟨T₀, hsubEq.right⟩
        have hT0Eq : L.E[Γ] ⊢ T₀ ≡ T' typ := Defeq.uniqTy L.hE hΓ hsubEq.right hbTy
        refine ⟨hτB, T', hTRep, ?_⟩
        simpa [Expr.inst_letE, Expr.subst_letE] using hT0Eq.conv hT₀
      | _ => simp_all
  refine ⟨hIO, fun hu L hL hps hLu dep n k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ => ?_⟩
  have hLnd := hL.nodesAgree e _ hnd
  have hLT := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ t tt)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hfootTt : ∀ c, CValNames W.node tt c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihT.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hLTW := hL.mono (K₁ := Form.inputNames W Δ (.whnf tt (.sort u))) (fun y hy => by
    rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootTt y hy)
  have hLV := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ v vt)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letVal hnd hy)))
  have hfootVt : ∀ c, CValNames W.node vt c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihV.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letVal hnd hy)))
  have hLEvT := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ t tv)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hfootTv : ∀ c, CValNames W.node tv c →
      CFootprint W g (Form.inputNames W Δ (.infer .full σ e τ)) c := fun c hc =>
    (ihEvT.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letTy hnd hy)))
  have hLEvV := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ v x)) (fun y hy => by
    rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.inl hy); exact .inr (.inr (.letVal hnd hy)))
  have hLB : WorldAgreesC W g
      (Form.inputNames W Δ (.infer .full (σ.push (if wrapped then .neutral (.letVal x tv) List.nil else x)) b τ)) L :=
    hL.mono hfootB
  have hσT : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W t i) :=
    hσ.mono (fun _ hi hav => hi (avoids_let_ty' hnd hav))
  have hσV : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W v i) :=
    hσ.mono (fun _ hi hav => hi (avoids_let_val' hnd hav))
  obtain ⟨httB, t', tt', htDen, htpt, httRep, htTy, htAlt⟩ :=
    ihT.2 hu L hLT hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσT
  obtain ⟨uTt, httSort⟩ := htTy.regular
  obtain ⟨_, su', hsuRep, htW⟩ := ihTW.2 L hLTW dep Γ ρ tt' hΓ hρ hloc.2 httB httRep ⟨.sort uTt, httSort⟩
  cases hsuRep with
  | @sort _ u' _ =>
    have htSort : L.E[Γ] ⊢ t'.subst sub : .sort u' := Defeq.defeqDF (htW (.sort uTt) httSort) htTy
    have htSort_instL : L.E[Γ] ⊢ (t'{Level.param (ℓ := L.ps.length)}).subst sub : .sort u' := by simpa using htSort
    obtain ⟨htvB, tv', htvRep, htvEq⟩ :=
      ihEvT.2 L hLEvT dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub t' hΓ hρ hloc.2 hσB hfm.1 hσT htDen htpt ⟨.sort u', htSort_instL⟩
    have htvEq' : L.E[Γ] ⊢ t'.subst sub ≡ tv' : .sort u' := by simpa using htvEq (.sort u') htSort_instL
    obtain ⟨hvtB, v', vt', hvDen, hvpt, hvtRep, hvTy, hvAlt⟩ :=
      ihV.2 hu L hLV hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσV
    obtain ⟨uVt, hvtSort⟩ := hvTy.regular
    have htvVtEq : L.E[Γ] ⊢ tv' ≡ vt' : .sort u' := by
      cases hdir : dir with
      | true =>
        have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv tv vt)) (fun y hy => by
          rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootTv y hy; exact hfootVt y hy)
        exact ihC1 hdir L hLC dep Γ ρ tv' vt' (.sort u') (.sort uVt) hΓ hρ hloc.2 htvB hvtB htvRep hvtRep htvEq'.right hvtSort
      | false =>
        have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv vt tv)) (fun y hy => by
          rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootVt y hy; exact hfootTv y hy)
        have hsym := ihC2 hdir L hLC dep Γ ρ vt' tv' (.sort uVt) (.sort u') hΓ hρ hloc.2 hvtB htvB hvtRep htvRep hvtSort htvEq'.right
        exact Defeq.retype L.hE hΓ hsym.symm htvEq'.right
    have hvTyT : L.E[Γ] ⊢ v'.subst sub : t'.subst sub := Defeq.defeqDF (htvEq'.trans htvVtEq).symm hvTy
    have hvTyT_instL : L.E[Γ] ⊢ (v'{Level.param (ℓ := L.ps.length)}).subst sub : t'.subst sub := by simpa using hvTyT
    obtain ⟨hxB, x', hxRep, hxEq⟩ :=
      ihEvV.2 L hLEvV dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub v' hΓ hρ hloc.2 hσB hfm.1 hσV hvDen hvpt ⟨_, hvTyT_instL⟩
    have hxEq' : L.E[Γ] ⊢ v'.subst sub ≡ x' : t'.subst sub := by simpa using hxEq _ hvTyT_instL
    have hboundRep : RepC W L Γ ρ (if wrapped then .neutral (.letVal x tv) List.nil else x) x' := by
      cases wrapped with
      | false => exact hxRep
      | true =>
        have hxTv : L.E[Γ] ⊢ x' : tv' := Defeq.defeqDF htvEq' hxEq'.right
        simpa [applyArgs] using RepC.neutral (args' := List.nil) (.letVal hxRep htvRep hxTv) rfl
          (fun i hi => by cases hi)
    have hboundB : (if wrapped then CVal.neutral (.letVal x tv) List.nil else x).Below dep := by
      cases wrapped with
      | false => exact hxB
      | true => exact .neutral (.letVal hxB htvB) (fun _ hm => by cases hm)
    have hσB' : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W b (i + 1)) :=
      hσ.mono (fun _ hi hav => hi (avoids_let_body' hnd hav))
    have hpushRep := hσB'.push (sup := fun i => ¬ Avoids W b i) hboundRep ⟨_, hxEq'.right⟩
    have hsubEq' : SubstEquiv L.E Γ (sub.extend x') (Ξ.snocLet t' v').letSubst := fun w => by
      cases w using Fin.lastCases with
      | last =>
        right
        rw [Subst.extend_last]
        simp only [LocalContext.letSubst, Subst.extend_last]
        have hvXi : L.E[Γ] ⊢ v'.subst sub ≡ v'.subst Ξ.letSubst : t'.subst sub :=
          Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hvTyT
        exact ⟨t'.subst sub, hxEq'.symm.trans hvXi⟩
      | cast w0 =>
        rw [Subst.extend_castSucc]
        simp only [LocalContext.letSubst, Subst.extend_castSucc]
        exact hsubEq w0
    obtain ⟨hτB, b', T', hbDen, hbpt, hTRep, hbTy, hbAlt⟩ :=
      ihB.2 hu L hLB hps hLu dep Γ ρ (Ξ.snocLet t' v') (Leap.EndStatement.liftFree φ) (sub.extend x')
        hΓ hctx hsubEq' hρ hloc (hσB.push hboundB) (by simpa using hσid) (FreeMapAgrees.extend x' hfm) hpushRep
    have hbInstEq : L.E[Γ] ⊢ b'.subst (sub.extend x') ≡ b'.subst (sub.extend (v'.subst sub)) : T' :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (fun w => by
        cases w using Fin.lastCases with
        | last => rw [Subst.extend_last, Subst.extend_last]; exact .inr ⟨_, hxEq'.symm⟩
        | cast w0 => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact .inl rfl) hbTy
    have hbInst : L.E[Γ] ⊢ (b'.subst sub.lift).inst (v'.subst sub) : T' := by
      simpa [Expr.subst_lift_inst] using hbInstEq.right
    obtain ⟨uT, hTSort⟩ := hbInst.regular
    have hletTy : L.E[Γ] ⊢ .letE (t'.subst sub) (v'.subst sub) (b'.subst sub.lift) : T' :=
      (Defeq.zeta htSort hvTyT hTSort hbInst).left
    refine ⟨hτB, .letE t' v' b', T', .letE hLnd htDen hvDen hbDen, .letE hLnd htpt hvpt hbpt,
      hTRep, hletTy, fun e₂ hd₂ => ?_⟩
    cases hd₂ with
    | @letE _ _ _ _ _ _ _ _ t₂ v₂ b₂ hnd2 ht2 hv2 hb2 =>
      rw [hLnd] at hnd2; cases hnd2
      have htEq2 : L.E[Γ] ⊢ t'.subst sub ≡ t₂.subst sub : .sort u' :=
        Defeq.defeqDF (htW (.sort uTt) httSort) (htAlt t₂ ht2)
      have hvEq2 : L.E[Γ] ⊢ v'.subst sub ≡ v₂.subst sub : t'.subst sub :=
        Defeq.defeqDF (htvEq'.trans htvVtEq).symm (hvAlt v₂ hv2)
      have hv₂T₂ : L.E[Γ] ⊢ v₂.subst sub : t₂.subst sub := Defeq.defeqDF htEq2 hvEq2.right
      have hsubEq2 : SubstEquiv L.E Γ (sub.extend x') (Ξ.snocLet t₂ v₂).letSubst := fun w => by
        cases w using Fin.lastCases with
        | last =>
          right
          rw [Subst.extend_last]
          simp only [LocalContext.letSubst, Subst.extend_last]
          have hv2Xi : L.E[Γ] ⊢ v₂.subst sub ≡ v₂.subst Ξ.letSubst : t'.subst sub :=
            Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hvEq2.right
          exact ⟨t'.subst sub, (hxEq'.symm.trans hvEq2).trans hv2Xi⟩
        | cast w0 =>
          rw [Subst.extend_castSucc]
          simp only [LocalContext.letSubst, Subst.extend_castSucc]
          exact hsubEq w0
      obtain ⟨_, b₂', T₂', _, _, _, _, hb2Alt⟩ :=
        ihB.2 hu L hLB hps hLu dep Γ ρ (Ξ.snocLet t₂ v₂) (Leap.EndStatement.liftFree φ) (sub.extend x')
          hΓ hctx hsubEq2 hρ hloc (hσB.push hboundB) (by simpa using hσid) (FreeMapAgrees.extend x' hfm) hpushRep
      have hb₂TyX : L.E[Γ] ⊢ b₂.subst (sub.extend x') : T₂' := (hb2Alt b₂ hb2).right
      have hsbId : SubstDenotesC L.ps L.ps id Level.param := fun ν φ hφ i => by
        simpa [Level.eval_param] using hφ i
      have hb1_eq_b2_x : L.E[Γ] ⊢ b'.subst (sub.extend x') ≡ b₂.subst (sub.extend x') : T' := by
        have h1 := exprDenotes_cross_unique_defeq (sub₁ := sub.extend x') (sub₂ := sub.extend x')
          hLB hsbId hsbId hbDen hb2 hΓ
          (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
          (fun i hi _ _ => by
            have hle : k + 1 - 1 - i < k + 1 := by omega
            exact hpushRep.2.1 ⟨k + 1 - 1 - i, hle⟩)
          (by simpa [Expr.instL_param] using hbTy) (by simpa [Expr.instL_param] using hb₂TyX)
        simpa [Expr.instL_param] using h1
      have hb₂_x_v2 : L.E[Γ] ⊢ b₂.subst (sub.extend x') ≡ b₂.subst (sub.extend (v₂.subst sub)) : T' :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (fun w => by
          cases w using Fin.lastCases with
          | last => rw [Subst.extend_last, Subst.extend_last]; exact .inr ⟨_, hxEq'.symm.trans hvEq2⟩
          | cast w0 => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact .inl rfl) hb1_eq_b2_x.right
      have hb₂Inst : L.E[Γ] ⊢ (b₂.subst sub.lift).inst (v₂.subst sub) : T' := by
        simpa [Expr.subst_lift_inst] using hb₂_x_v2.right
      have hzeta1 : L.E[Γ] ⊢ .letE (t'.subst sub) (v'.subst sub) (b'.subst sub.lift) ≡
          (b'.subst sub.lift).inst (v'.subst sub) : T' :=
        Defeq.zeta htSort hvTyT hTSort hbInst
      have hzeta2 : L.E[Γ] ⊢ .letE (t₂.subst sub) (v₂.subst sub) (b₂.subst sub.lift) ≡
          (b₂.subst sub.lift).inst (v₂.subst sub) : T' :=
        Defeq.zeta htEq2.right hv₂T₂ hTSort hb₂Inst
      have hbInstChain : L.E[Γ] ⊢ (b'.subst sub.lift).inst (v'.subst sub) ≡
          (b₂.subst sub.lift).inst (v₂.subst sub) : T' := by
        simpa [Expr.subst_lift_inst] using hbInstEq.symm.trans (hb1_eq_b2_x.trans hb₂_x_v2)
      exact (hzeta1.trans hbInstChain).trans hzeta2.symm
    | _ => simp_all

/-! ### 3. Value Typing and Spine Rules (14 rules) -/

theorem sound_vSortIO {W : World} {g : GenContextC} {Δ : Ctx} {u : Lvl} :
    SoundnessMotive W g Δ (.vtype .io (.sort u) (.sort u.succ)) := by
  refine ⟨(fun _ hc => by cases hc), fun _ _ _ _ _ _ _ _ _ _ _ hr _ => ?_⟩
  cases hr with
  | @sort _ lv hlv => exact ⟨.sort, .sort lv.succ, .sort hlv.succ, .sortDF⟩

theorem sound_vSortFull {W : World} {g : GenContextC} {Δ : Ctx} {u : Lvl} :
    SoundnessMotive W g Δ (.vtype .full (.sort u) (.sort u.succ)) := by
  refine ⟨sound_vSortIO, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hs => ?_⟩
  cases hs with
  | sort hlv =>
    obtain ⟨lv, hlv⟩ := hlv
    exact ⟨.sort, .sort lv, .sort lv.succ, .sort hlv, .sort hlv.succ, .sortDF⟩

theorem sound_vNat {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {k : Nat} {n : Std.U32} {τ : CVal}
    (hkm : GenKnownMatch W g)
    (hres : W.ReservedSafe W.known.nat n)
    (hnam : W.Named n List.nil τ) :
    SoundnessMotive W g Δ (.vtype gr (.nat k) τ) := by
  obtain ⟨hkn, d, hdecl, hsafe⟩ := hres
  obtain ⟨cls, _, rfl⟩ := hnam
  have hgnat : g.resolve `Nat = some n := hkm.nat.symm.trans hkn
  have hnatMem : (`Nat : Lean.Name) ∈ fixedSpellings := by decide
  have hfoot : ∀ c, CValNames W.node (.neutral (.const n List.nil cls) List.nil) c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.nat k) (.neutral (.const n List.nil cls) List.nil))) c := by
    intro c hc
    cases hc with
    | neuHead hh => cases hh; exact .ofSpelling ⟨`Nat, hnatMem, hgnat⟩
    | neuSpine hv _ => cases hv
  have hIO : MotiveVTypeIO W g Δ (.nat k) (.neutral (.const n List.nil cls) List.nil) := by
    refine ⟨hfoot, fun L hL dep m Γ ρ e hΓ _ _ _ hr _ => ?_⟩
    cases hr with
    | @nat _ t₀ hlit₀ =>
      obtain ⟨occ, hresOcc, hsupOcc⟩ := resolve_known_safe hL hnatMem hkm.nat hkn hdecl hsafe
      obtain ⟨natT0, hlitC0, hnatAll⟩ := hL.reservedBuiltins.1 n d hgnat hdecl hsafe
      obtain ⟨t0, hlitN0, htTy0⟩ := hnatAll k
      let ls0 : Param 0 → Level L.ps.length := Fin.elim0
      let natT : Expr L.ζ L.ps.length 0 := natT0{ls0}
      let t : Expr L.ζ L.ps.length 0 := t0{ls0}
      have hlitC : litC L.E L.B `Nat List.nil = some natT := by simpa [natT] using litC_instL ls0 hlitC0
      have hlitN : litN L.E L.B k = some t := litN_instL ls0 hlitN0
      have htTy : L.E[.nil] ⊢ t : natT := htTy0.instLevel ls0
      have hteq : t₀ = t := Option.some.inj (hlit₀.symm.trans hlitN)
      unfold litC at hlitC; rw [hsupOcc] at hlitC; simp only [Bind.bind, Option.bind] at hlitC
      cases hco : L.B.coord occ with
      | none => simp [hco] at hlitC
      | some rc =>
        simp only [hco] at hlitC
        have hRep : RepC W L Γ ρ (.neutral (.const n List.nil cls) List.nil) natT.wkClosed :=
          RepC.neutral (args' := List.nil) (.const hresOcc hco .nil hlitC) rfl (fun _ hi => by cases hi)
        refine ⟨.neutral .const (fun _ ha => by cases ha), natT.wkClosed, hRep, ?_⟩
        rw [hteq]; exact Defeq.wkClosed_defeq hΓ htTy
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun _ L hL _ _ dep m Γ ρ hΓ _ _ _ _ => ?_⟩
    obtain ⟨occ, hresOcc, hsupOcc⟩ := resolve_known_safe hL hnatMem hkm.nat hkn hdecl hsafe
    obtain ⟨natT0, hlitC0, hnatAll⟩ := hL.reservedBuiltins.1 n d hgnat hdecl hsafe
    obtain ⟨t0, hlitN0, htTy0⟩ := hnatAll k
    let ls0 : Param 0 → Level L.ps.length := Fin.elim0
    let natT : Expr L.ζ L.ps.length 0 := natT0{ls0}
    let t : Expr L.ζ L.ps.length 0 := t0{ls0}
    have hlitC : litC L.E L.B `Nat List.nil = some natT := by simpa [natT] using litC_instL ls0 hlitC0
    have hlitN : litN L.E L.B k = some t := litN_instL ls0 hlitN0
    have htTy : L.E[.nil] ⊢ t : natT := htTy0.instLevel ls0
    unfold litC at hlitC; rw [hsupOcc] at hlitC; simp only [Bind.bind, Option.bind] at hlitC
    cases hco : L.B.coord occ with
    | none => simp [hco] at hlitC
    | some rc =>
      simp only [hco] at hlitC
      have hRep : RepC W L Γ ρ (.neutral (.const n List.nil cls) List.nil) natT.wkClosed :=
        RepC.neutral (args' := List.nil) (.const hresOcc hco .nil hlitC) rfl (fun _ hi => by cases hi)
      exact ⟨.neutral .const (fun _ ha => by cases ha), t.wkClosed, natT.wkClosed,
        .nat hlitN, hRep, Defeq.wkClosed_defeq hΓ htTy⟩

theorem sound_vStr {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {e : Std.U32} {τ : CVal}
    (ihS : SoundnessMotive W g Δ (.stringType gr (.str e) τ)) :
    SoundnessMotive W g Δ (.vtype gr (.str e) τ) := by
  have hIO : MotiveVTypeIO W g Δ (.str e) τ :=
    ⟨ihS.1, fun L hL d n Γ ρ s' hΓ hρ hloc _ hr hty => by
      obtain ⟨hτ0, T', hTRep, hT⟩ := ihS.2.1 L hL d Γ ρ s' hΓ hρ hloc hr hty
      exact ⟨hτ0.mono (Nat.zero_le d), T', hTRep, hT⟩⟩
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun hu L hL hps hLu d n Γ ρ hΓ _ hloc _ _ => ?_⟩
    obtain ⟨hτ0, s', T', hsRep, hTRep, hT⟩ := ihS.2.2 rfl hu L hL hps hLu Γ ρ hΓ hloc
    exact ⟨hτ0.mono (Nat.zero_le d), s', T', hsRep, hTRep, hT⟩

theorem sound_vLamIO {W : World} {g : GenContextC} {Δ : Ctx}
    {d : Std.U32} {σ : CEnv} {b : Std.U32} {D : CVal}
    (ihD : SoundnessMotive W g Δ (.dom (.lam d σ b) D)) :
    SoundnessMotive W g Δ (.vtype .io (.lam d σ b) (.lamType D σ b)) := by
  have hfoot : ∀ c, CValNames W.node (.lamType D σ b) c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.lam d σ b) (.lamType D σ b))) c := by
    intro c hc
    cases hc with
    | lamTypeDom h => exact ihD.1 c h
    | lamTypeEnv h => exact .ofKey (.inr (.lamEnv h))
    | lamTypeBody h => exact .ofKey (.inr (.lamBody h))
  refine ⟨hfoot, fun L hL dep n Γ ρ e hΓ hρ hloc hvB hr hty => ?_⟩
  cases hr with
  | @lam _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d' b' vals hsub hET hfm hcb hcell hvals hdDen hdpt hbDen hbpt =>
    obtain ⟨T₀, hT₀⟩ := hty
    obtain ⟨B₀, hb0, hPiEq⟩ := Defeq.lam_inv hT₀ hΓ
    have ⟨_, hPiS⟩ := hPiEq.right
    have ⟨⟨uD, hdSort⟩, _⟩ := Defeq.forallE_inv hPiS
    obtain ⟨hDB, D', hDRep, hDEq⟩ :=
      ihD.2.1 L hL dep Γ ρ ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) hΓ hρ hloc hvB
        (.inr (RepC.lam vals hsub hET hfm hcb hcell hvals hdDen hdpt hbDen hbpt)) ⟨uD, hdSort⟩
    have hDEq' := hDEq uD hdSort
    have hb0' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : B₀ := Defeq.snocConv hDEq' hb0
    have hσB : σ.Below dep := by cases hvB with | lam h => exact h
    have hltRep : RepC W L Γ ρ (.lamType D σ b) (.forallE D' B₀) :=
      RepC.lamType vals hDRep hsub hET hfm hcb (fun i hi h => hcell i hi (.inr h))
        (fun i hi h => hvals i hi (.inr h)) hbDen hbpt hb0'
    obtain ⟨uB, hBSort⟩ := hb0.regular
    have hlamTy : L.E[Γ] ⊢ .lam ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) : .forallE D' B₀ :=
      Defeq.defeqDF (Defeq.forallEDF hDEq' hBSort (Defeq.snocConv hDEq' hBSort))
        (Defeq.lamDF hdSort hBSort hBSort hb0 hb0)
    exact ⟨.lamType hDB hσB, .forallE D' B₀, hltRep, hlamTy⟩

theorem sound_vLamFull {W : World} {g : GenContextC} {Δ : Ctx}
    {d : Std.U32} {σ : CEnv} {b : Std.U32} {dt : CVal} {u : Lvl} {D : CVal}
    {k : Nat} {bt : CVal}
    (ihDomInf : SoundnessMotive W g Δ (.infer .full σ d dt))
    (ihDtW : SoundnessMotive W g Δ (.whnf dt (.sort u)))
    (ihDom : SoundnessMotive W g Δ (.dom (.lam d σ b) D))
    (hσBk : σ.Below k) (hDBk : D.Below k)
    (ihBody : SoundnessMotive W g Δ (.infer .full (σ.push (.rigidVar k D)) b bt)) :
    SoundnessMotive W g Δ (.vtype .full (.lam d σ b) (.lamType D σ b)) := by
  have hIO : MotiveVTypeIO W g Δ (.lam d σ b) (.lamType D σ b) := sound_vLamIO ihDom
  refine ⟨hIO, fun hu L hL hps hLu dep n Γ ρ hΓ hρ hloc hvB hsc => ?_⟩
  cases hsc with
  | @lam _ _ _ len sub Ξ φ hσid hctx hsubEq hfm hσRep =>
    have hLDomInf := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ d dt)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.lamEnv hy); exact .inr (.lamDom hy))
    have hfootDt : ∀ c, CValNames W.node dt c →
        CFootprint W g (Form.inputNames W Δ (.vtype .full (.lam d σ b) (.lamType D σ b))) c := fun c hc =>
      (ihDomInf.1.1 c hc).of_sub (fun y hy => by
        rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.lamEnv hy); exact .inr (.lamDom hy))
    have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
    have hLEvD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ d D)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.lamEnv hy); exact .inr (.lamDom hy))
    have hLBody : WorldAgreesC W g (Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k D)) b bt)) L := by
      refine hL.mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · rcases CEnvNames.of_push hy with hy | hy
        · cases hy with
          | neuHead hh => cases hh with | rigid h => exact ihDom.1 y h
          | neuSpine hm _ => cases hm
        · exact .ofKey (.inr (.lamEnv hy))
      · exact .ofKey (.inr (.lamBody hy))
    have hσB : σ.Below dep := by cases hvB with | lam h => exact h
    have hσD := hσRep.mono (fun _ h => .inl h)
    obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, _⟩ :=
      ihDomInf.2 hu L hLDomInf hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
    obtain ⟨uDt, hdtSort⟩ := hdTy.regular
    obtain ⟨_, su', hsuRep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
    cases hsuRep with
    | @sort _ u' _ =>
      have hdSort : L.E[Γ] ⊢ d'.subst sub : .sort u' := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdTy
      have hdSort_instL : L.E[Γ] ⊢ (d'{Level.param (ℓ := L.ps.length)}).subst sub : .sort u' := by simpa using hdSort
      have ihEvD := ihDom.2.2 d σ b (.inl rfl)
      obtain ⟨hDB, D', hDRep, hDEq⟩ :=
        ihEvD.2 L hLEvD dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt ⟨.sort u', hdSort_instL⟩
      have hDEq' : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort u' := by simpa using hDEq (.sort u') hdSort_instL
      have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨u', hDEq'.right⟩
      have hDsubXi : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort u' :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdSort
      have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') :=
        .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx (hDsubXi.symm.trans hDEq')))
      have hsubEq' : SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst := substEquiv_lift hsubEq
      let ρr := ρ.restrictRigid k
      let ρ' := ρr.extendRigid k
      have hloc' : LocalsOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
      have hDRep_r := repC_frame L k Γ ρ ρr D D' hDBk rfl (restrictRigid_agree ρ.rigid k) hDRep
      have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last n)) :=
        RepC.rigidVar hDBk hDRep_r
      have hσB_base : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W b (i + 1)) :=
        hσRep.mono (fun _ h => .inr h)
      have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base)
      have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k D)) L.ps L.hnodup (len + 1)
          Level.param sub.lift (fun i => ¬ Avoids W b i) := by
        have h1 := hσB_w.push (sup := fun i => ¬ Avoids W b i) hRigidRep
          ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
        rwa [subst_wk_extend_last] at h1
      obtain ⟨_, b', bt', hbDen, hbpt, _, hbTy, _⟩ :=
        ihBody.2 hu L hLBody hps hLu (k + 1) (Γ.snoc D') ρ' (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) sub.lift
          hΓD' hctx' hsubEq' RigidDomBelow.restrict.extend hloc'
          ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hDBk)) (by simpa using hσid) hfm.lift hpushRep
      have hcellEx : ∀ idx : Fin len, ∃ v, ((¬ Avoids W d idx.val ∨ ¬ Avoids W b (idx.val + 1)) →
          σ.cell idx.val = some v ∧ RepC W L Γ ρ v (sub ⟨len - 1 - idx.val, by omega⟩)) := by
        intro idx
        by_cases hnav : ¬ Avoids W d idx.val ∨ ¬ Avoids W b (idx.val + 1)
        · obtain ⟨v, hcell, hrep⟩ := hσRep.2.2.2 idx.val idx.isLt hnav
          exact ⟨v, fun _ => ⟨hcell, hrep⟩⟩
        · exact ⟨.unused, fun h => absurd h hnav⟩
      choose vals hvals using hcellEx
      have hlamRep : RepC W L Γ ρ (.lam d σ b) (.lam (d'.subst sub) (b'.subst sub.lift)) := by
        have h1 := RepC.lam vals hσRep.1 hσRep.2.1 hfm.1 hσRep.2.2.1
          (fun i hi hs => (hvals ⟨i, hi⟩ hs).1) (fun i hi hs => (hvals ⟨i, hi⟩ hs).2)
          hdDen hdpt hbDen hbpt
        simpa [Expr.instL_param] using h1
      have hltRep : RepC W L Γ ρ (.lamType D σ b) (.forallE D' bt') := by
        have hbTy' : L.E[Γ.snoc D'] ⊢ (b'{Level.param (ℓ := L.ps.length)}).subst sub.lift : bt' := by simpa using hbTy
        exact RepC.lamType vals hDRep hσRep.1 hσRep.2.1 hfm.1 hσRep.2.2.1
          (fun i hi hs => (hvals ⟨i, hi⟩ (.inr hs)).1) (fun i hi hs => (hvals ⟨i, hi⟩ (.inr hs)).2)
          hbDen hbpt hbTy'
      have hbTy₀ : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : bt' := Defeq.snocConv hDEq'.symm hbTy
      obtain ⟨uBt, hbtSort₀⟩ := hbTy₀.regular
      have hlamTy : L.E[Γ] ⊢ .lam (d'.subst sub) (b'.subst sub.lift) : .forallE D' bt' :=
        Defeq.defeqDF (Defeq.forallEDF hDEq' hbtSort₀ (Defeq.snocConv hDEq' hbtSort₀))
          (Defeq.lamDF hdSort hbtSort₀ hbtSort₀ hbTy₀ hbTy₀)
      exact ⟨.lamType hDB hσB, .lam (d'.subst sub) (b'.subst sub.lift), .forallE D' bt',
        hlamRep, hltRep, hlamTy⟩

theorem sound_vPiIO {W : World} {g : GenContextC} {Δ : Ctx} {v : CVal} {u : Lvl}
    (hpi : IsPi v)
    (ihLv : SoundnessMotive W g Δ (.level v u)) :
    SoundnessMotive W g Δ (.vtype .io v (.sort u)) := by
  refine ⟨(fun _ hc => by cases hc), fun L hL d n Γ ρ e hΓ hρ hloc hvB hr hty => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hty
  obtain ⟨D₀, B₀, rfl⟩ := repC_forall_of_isPi hpi hr
  obtain ⟨⟨uD, hD⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hT₀
  obtain ⟨lv, hlv, hPiLv⟩ := ihLv L hL d Γ ρ (.forallE D₀ B₀) hΓ hρ hloc hvB hr ⟨uD.imax uB, .forallEDF hD hB hB⟩
  exact ⟨.sort, .sort lv, .sort hlv, hPiLv⟩

theorem sound_vPiFull {W : World} {g : GenContextC} {Δ : Ctx}
    {d : Std.U32} {σ : CEnv} {b : Std.U32} {dt : CVal} {u₁ : Lvl} {D : CVal}
    {k : Nat} {bt : CVal} {u₂ : Lvl}
    (ihDomInf : SoundnessMotive W g Δ (.infer .full σ d dt))
    (ihDtW : SoundnessMotive W g Δ (.whnf dt (.sort u₁)))
    (ihDom : SoundnessMotive W g Δ (.dom (.pi d σ b) D))
    (hσBk : σ.Below k) (hDBk : D.Below k)
    (ihBody : SoundnessMotive W g Δ (.infer .full (σ.push (.rigidVar k D)) b bt))
    (ihBtW : SoundnessMotive W g Δ (.whnf bt (.sort u₂))) :
    SoundnessMotive W g Δ (.vtype .full (.pi d σ b) (.sort (u₁.imax u₂))) := by
  have hfootDt : ∀ c, CValNames W.node dt c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.pi d σ b) (.sort (u₁.imax u₂)))) c := fun c hc =>
    (ihDomInf.1.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.piEnv hy); exact .inr (.piDom hy))
  have hfootBody : ∀ y, Form.inputNames W Δ (.infer .io (σ.push (.rigidVar k D)) b bt) y →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.pi d σ b) (.sort (u₁.imax u₂)))) y := by
    rintro y (hy | hy | hy)
    · exact .ofKey (.inl hy)
    · rcases CEnvNames.of_push hy with hy | hy
      · cases hy with
        | neuHead hh => cases hh with | rigid h => exact ihDom.1 y h
        | neuSpine hm _ => cases hm
      · exact .ofKey (.inr (.piEnv hy))
    · exact .ofKey (.inr (.piBody hy))
  have hfootBt : ∀ c, CValNames W.node bt c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.pi d σ b) (.sort (u₁.imax u₂)))) c := fun c hc =>
    (ihBody.1.1 c hc).mono hfootBody
  have hIO : MotiveVTypeIO W g Δ (.pi d σ b) (.sort (u₁.imax u₂)) := by
    refine ⟨(fun _ hc => by cases hc), fun L hL dep n Γ ρ e hΓ hρ hloc hvB hr hty => ?_⟩
    cases hr with
    | @pi _ _ _ ps₀ hnd₀ len m Ξ φ ls sub d' b' vals hsub hET hfm hcb hcell hvals hdDen hdpt hbDen hbpt =>
      obtain ⟨T₀, hT₀⟩ := hty
      obtain ⟨⟨uD₀, hdSort₀⟩, ⟨uB₀, hbSort₀⟩⟩ := Defeq.forallE_inv hT₀
      have hσB : σ.Below dep := by cases hvB with | pi h => exact h
      have hLDomInf := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .io σ d dt)) (fun y hy => by
        rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.piEnv hy); exact .inr (.piDom hy))
      have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u₁))) (fun y hy => by
        rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
      have hLBody := hL.mono (K₁ := Form.inputNames W Δ (.infer .io (σ.push (.rigidVar k D)) b bt)) hfootBody
      have hLBtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf bt (.sort u₂))) (fun y hy => by
        rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootBt y hy)
      have hσD : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W d i) :=
        ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi (.inl hs), hvals i hi (.inl hs)⟩⟩
      obtain ⟨hdtB, dt', hdtRep, hdDt⟩ :=
        ihDomInf.1.2 L hLDomInf dep Γ ρ ps₀ hnd₀ len Ξ φ ls sub d' hΓ hρ hloc hσB hfm hσD hdDen hdpt ⟨_, hdSort₀⟩
      obtain ⟨uDt, hdtSort⟩ := hdDt.regular
      obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc hdtB hdtRep ⟨.sort uDt, hdtSort⟩
      cases hsu₁Rep with
      | @sort _ lv₁ hlv₁ =>
        have hdLv₁ : L.E[Γ] ⊢ (d'{ls}).subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdDt
        obtain ⟨_, D', hDRep, hDEq⟩ :=
          ihDom.2.1 L hL dep Γ ρ ((d'{ls}).subst sub) ((b'{ls}).subst sub.lift) hΓ hρ hloc hvB
            (.inl (RepC.pi vals hsub hET hfm hcb hcell hvals hdDen hdpt hbDen hbpt)) ⟨lv₁, hdLv₁⟩
        have hDEq' := hDEq lv₁ hdLv₁
        have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hDEq'.right⟩
        let ρr := ρ.restrictRigid k
        let ρ' := ρr.extendRigid k
        have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
        have hDRep_r := repC_frame L k Γ ρ ρr D D' hDBk rfl (restrictRigid_agree ρ.rigid k) hDRep
        have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last n)) :=
          RepC.rigidVar hDBk hDRep_r
        have hσB_base : CEnvRepOn W L Γ ρ σ ps₀ hnd₀ len ls sub (fun i => ¬ Avoids W b (i + 1)) :=
          ⟨hsub, hET, hcb, fun i hi hs => ⟨vals ⟨i, hi⟩, hcell i hi (.inr hs), hvals i hi (.inr hs)⟩⟩
        have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base)
        have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k D)) ps₀ hnd₀ (len + 1)
            ls sub.lift (fun i => ¬ Avoids W b i) := by
          have h1 := hσB_w.push (sup := fun i => ¬ Avoids W b i) hRigidRep
            ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
          rwa [subst_wk_extend_last] at h1
        have hbSort' : L.E[Γ.snoc D'] ⊢ (b'{ls}).subst sub.lift : .sort uB₀ := Defeq.snocConv hDEq' hbSort₀
        obtain ⟨hbtB, bt', hbtRep, hbBt⟩ :=
          ihBody.1.2 L hLBody (k + 1) (Γ.snoc D') ρ' ps₀ hnd₀ (len + 1) (Ξ.snocVar d')
            (Leap.EndStatement.liftFree φ) ls sub.lift b'
            hΓD' RigidDomBelow.restrict.extend hloc'
            ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hDBk)) hfm.lift hpushRep hbDen hbpt ⟨_, hbSort'⟩
        obtain ⟨uBt, hbtSort⟩ := hbBt.regular
        obtain ⟨_, su₂', hsu₂Rep, hbtW⟩ :=
          ihBtW.2 L hLBtW (k + 1) (Γ.snoc D') ρ' bt' hΓD' RigidDomBelow.restrict.extend hloc' hbtB hbtRep ⟨.sort uBt, hbtSort⟩
        cases hsu₂Rep with
        | @sort _ lv₂ hlv₂ =>
          have hbLv₂ : L.E[Γ.snoc ((d'{ls}).subst sub)] ⊢ (b'{ls}).subst sub.lift : .sort lv₂ :=
            Defeq.snocConv hDEq'.symm (Defeq.defeqDF (hbtW (.sort uBt) hbtSort) hbBt)
          exact ⟨.sort, .sort (lv₁.imax lv₂), .sort (hlv₁.imax hlv₂), Defeq.forallEDF hdLv₁ hbLv₂ hbLv₂⟩
  refine ⟨hIO, fun hu L hL hps hLu dep n Γ ρ hΓ hρ hloc hvB hsc => ?_⟩
  cases hsc with
  | @pi _ _ _ len sub Ξ φ hσid hctx hsubEq hfm hσRep =>
    have hLDomInf := hL.of_sub (K₁ := Form.inputNames W Δ (.infer .full σ d dt)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.piEnv hy); exact .inr (.piDom hy))
    have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u₁))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
    have hLEvD := hL.of_sub (K₁ := Form.inputNames W Δ (.eval σ d D)) (fun y hy => by
      rcases hy with hy | hy | hy; exact .inl hy; exact .inr (.piEnv hy); exact .inr (.piDom hy))
    have hLBody := hL.mono (K₁ := Form.inputNames W Δ (.infer .full (σ.push (.rigidVar k D)) b bt)) hfootBody
    have hLBtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf bt (.sort u₂))) (fun y hy => by
      rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootBt y hy)
    have hσB : σ.Below dep := by cases hvB with | pi h => exact h
    have hσD := hσRep.mono (fun _ h => .inl h)
    obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, _⟩ :=
      ihDomInf.2 hu L hLDomInf hps hLu dep Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσD
    obtain ⟨uDt, hdtSort⟩ := hdTy.regular
    obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
    cases hsu₁Rep with
    | @sort _ lv₁ hlv₁ =>
      have hdLv₁ : L.E[Γ] ⊢ d'.subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdTy
      have hdLv₁_instL : L.E[Γ] ⊢ (d'{Level.param (ℓ := L.ps.length)}).subst sub : .sort lv₁ := by simpa using hdLv₁
      have ihEvD := ihDom.2.2 d σ b (.inr rfl)
      obtain ⟨_, D', hDRep, hDEq⟩ :=
        ihEvD.2 L hLEvD dep Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσD hdDen hdpt ⟨.sort lv₁, hdLv₁_instL⟩
      have hDEq' : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁ := by simpa using hDEq (.sort lv₁) hdLv₁_instL
      have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hDEq'.right⟩
      have hDsubXi : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort lv₁ :=
        Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdLv₁
      have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') :=
        .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx (hDsubXi.symm.trans hDEq')))
      have hsubEq' : SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst := substEquiv_lift hsubEq
      let ρr := ρ.restrictRigid k
      let ρ' := ρr.extendRigid k
      have hloc' : LocalsOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
      have hDRep_r := repC_frame L k Γ ρ ρr D D' hDBk rfl (restrictRigid_agree ρ.rigid k) hDRep
      have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k D) (.var (Fin.last n)) :=
        RepC.rigidVar hDBk hDRep_r
      have hσB_base : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W b (i + 1)) :=
        hσRep.mono (fun _ h => .inr h)
      have hσB_w := cEnvRepOn_wk_extendRigid hσBk (D := D') (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσBk rfl (restrictRigid_agree ρ.rigid k) hσB_base)
      have hpushRep : CEnvRepOn W L (Γ.snoc D') ρ' (σ.push (.rigidVar k D)) L.ps L.hnodup (len + 1)
          Level.param sub.lift (fun i => ¬ Avoids W b i) := by
        have h1 := hσB_w.push (sup := fun i => ¬ Avoids W b i) hRigidRep
          ⟨D'.wk, by simpa [Ctx.get_last] using hΓD'.var (Fin.last n)⟩
        rwa [subst_wk_extend_last] at h1
      obtain ⟨hbtB, b', bt', hbDen, hbpt, hbtRep, hbTy, _⟩ :=
        ihBody.2 hu L hLBody hps hLu (k + 1) (Γ.snoc D') ρ' (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) sub.lift
          hΓD' hctx' hsubEq' RigidDomBelow.restrict.extend hloc'
          ((hσBk.mono (Nat.le_succ k)).push (CVal.Below.rigidVar hDBk)) (by simpa using hσid) hfm.lift hpushRep
      obtain ⟨uBt, hbtSort⟩ := hbTy.regular
      obtain ⟨_, su₂', hsu₂Rep, hbtW⟩ :=
        ihBtW.2 L hLBtW (k + 1) (Γ.snoc D') ρ' bt' hΓD' RigidDomBelow.restrict.extend hloc'.2 hbtB hbtRep ⟨.sort uBt, hbtSort⟩
      cases hsu₂Rep with
      | @sort _ lv₂ hlv₂ =>
        have hbLv₂ : L.E[Γ.snoc (d'.subst sub)] ⊢ b'.subst sub.lift : .sort lv₂ :=
          Defeq.snocConv hDEq'.symm (Defeq.defeqDF (hbtW (.sort uBt) hbtSort) hbTy)
        have hcellEx : ∀ idx : Fin len, ∃ v, ((¬ Avoids W d idx.val ∨ ¬ Avoids W b (idx.val + 1)) →
            σ.cell idx.val = some v ∧ RepC W L Γ ρ v (sub ⟨len - 1 - idx.val, by omega⟩)) := by
          intro idx
          by_cases hnav : ¬ Avoids W d idx.val ∨ ¬ Avoids W b (idx.val + 1)
          · obtain ⟨v, hcell, hrep⟩ := hσRep.2.2.2 idx.val idx.isLt hnav
            exact ⟨v, fun _ => ⟨hcell, hrep⟩⟩
          · exact ⟨.unused, fun h => absurd h hnav⟩
        choose vals hvals using hcellEx
        have hpiRep : RepC W L Γ ρ (.pi d σ b) (.forallE (d'.subst sub) (b'.subst sub.lift)) := by
          have h1 := RepC.pi vals hσRep.1 hσRep.2.1 hfm.1 hσRep.2.2.1
            (fun i hi hs => (hvals ⟨i, hi⟩ hs).1) (fun i hi hs => (hvals ⟨i, hi⟩ hs).2)
            hdDen hdpt hbDen hbpt
          simpa [Expr.instL_param] using h1
        exact ⟨.sort, .forallE (d'.subst sub) (b'.subst sub.lift), .sort (lv₁.imax lv₂),
          hpiRep, .sort (hlv₁.imax hlv₂), Defeq.forallEDF hdLv₁ hbLv₂ hbLv₂⟩

theorem sound_vLamTypeFull {W : World} {g : GenContextC} {Δ : Ctx}
    {d : CVal} {σ : CEnv} {b : Std.U32} {dt : CVal} {u₁ : Lvl}
    {k : Nat} {B bt : CVal} {u₂ : Lvl}
    (ihDom : SoundnessMotive W g Δ (.vtype .full d dt))
    (ihDtW : SoundnessMotive W g Δ (.whnf dt (.sort u₁)))
    (hdBk : d.Below k) (hσBk : σ.Below k)
    (ihInst : SoundnessMotive W g Δ (.inst (.lamType d σ b) (.rigidVar k d) B))
    (ihB : SoundnessMotive W g Δ (.vtype .full B bt))
    (ihBtW : SoundnessMotive W g Δ (.whnf bt (.sort u₂))) :
    SoundnessMotive W g Δ (.vtype .full (.lamType d σ b) (.sort (u₁.imax u₂))) := by
  have hfootDt : ∀ c, CValNames W.node dt c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.lamType d σ b) (.sort (u₁.imax u₂)))) c := fun c hc =>
    (ihDom.1.1 c hc).of_sub (fun y hy => by rcases hy with hy | hy; exact .inl hy; exact .inr (.lamTypeDom hy))
  have hfootInst : ∀ y, Form.inputNames W Δ (.inst (.lamType d σ b) (.rigidVar k d) B) y →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.lamType d σ b) (.sort (u₁.imax u₂)))) y := by
    rintro y (hy | hy | hy)
    · exact .ofKey (.inl hy)
    · exact .ofKey (.inr hy)
    · cases hy with
      | neuHead hh => cases hh with | rigid h => exact .ofKey (.inr (.lamTypeDom h))
      | neuSpine hm _ => cases hm
  have hfootB : ∀ c, CValNames W.node B c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.lamType d σ b) (.sort (u₁.imax u₂)))) c := fun c hc =>
    (ihInst.1 c hc).mono hfootInst
  have hfootBt : ∀ c, CValNames W.node bt c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.lamType d σ b) (.sort (u₁.imax u₂)))) c := fun c hc =>
    (ihB.1.1 c hc).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootB y hy)
  have hIO : MotiveVTypeIO W g Δ (.lamType d σ b) (.sort (u₁.imax u₂)) := by
    refine ⟨(fun _ hc => by cases hc), fun L hL dep n Γ ρ e hΓ hρ hloc hvB hr hty => ?_⟩
    cases hr with
    | @lamType _ _ _ ps₀ hnd₀ len m' Ξ' φ ls sub D₀ b' B₀ vals hDRep hsub hET hfm hcb hcell hvals hbDen hbpt hbTy =>
      have hLDom := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .io d dt)) (fun y hy => by
        rcases hy with hy | hy; exact .inl hy; exact .inr (.lamTypeDom hy))
      have hLDtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf dt (.sort u₁))) (fun y hy => by
        rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootDt y hy)
      have hLInst := hL.mono (K₁ := Form.inputNames W Δ (.inst (.lamType d σ b) (.rigidVar k d) B)) hfootInst
      have hLB := hL.mono (K₁ := Form.inputNames W Δ (.vtype .io B bt)) (fun y hy => by
        rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootB y hy)
      have hLBtW := hL.mono (K₁ := Form.inputNames W Δ (.whnf bt (.sort u₂))) (fun y hy => by
        rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootBt y hy)
      obtain ⟨T₀, hT₀⟩ := hty
      obtain ⟨⟨uD₀, hD₀Sort⟩, ⟨uB₀, hB₀Sort⟩⟩ := Defeq.forallE_inv hT₀
      have hdB : d.Below dep := by cases hvB with | lamType hd _ => exact hd
      obtain ⟨hdtB, dt', hdtRep, hDdt⟩ := ihDom.1.2 L hLDom dep Γ ρ D₀ hΓ hρ hloc hdB hDRep ⟨_, hD₀Sort⟩
      obtain ⟨uDt, hdtSort⟩ := hDdt.regular
      obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLDtW dep Γ ρ dt' hΓ hρ hloc hdtB hdtRep ⟨.sort uDt, hdtSort⟩
      cases hsu₁Rep with
      | @sort _ lv₁ hlv₁ =>
        have hDLv₁ : L.E[Γ] ⊢ D₀ : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hDdt
        have hΓD : L.E[Γ.snoc D₀] ⊢ ok := hΓ.snoc ⟨lv₁, hDLv₁⟩
        let ρr := ρ.restrictRigid k
        let ρ' := ρr.extendRigid k
        have hloc' : LocalsPartialOK W L (Γ.snoc D₀) ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
        have hDRep_r := repC_frame L k Γ ρ ρr d D₀ hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
        have hRigidRep : RepC W L (Γ.snoc D₀) ρ' (.rigidVar k d) (.var (Fin.last n)) :=
          RepC.rigidVar hdBk hDRep_r
        have hltRep : RepC W L Γ ρ (.lamType d σ b) (.forallE D₀ B₀) :=
          RepC.lamType vals hDRep hsub hET hfm hcb hcell hvals hbDen hbpt hbTy
        have hltRep_w : RepC W L (Γ.snoc D₀) ρ' (.lamType d σ b) (.forallE D₀.wk (B₀.wkFrom n)) := by
          simpa [Expr.wk] using RepC.wk_extendRigid (CVal.Below.lamType hdBk hσBk)
            (repC_frame L k Γ ρ ρr _ _ (CVal.Below.lamType hdBk hσBk) rfl (restrictRigid_agree ρ.rigid k) hltRep) (D := D₀)
        have hPiWk : L.E[Γ.snoc D₀] ⊢ .forallE D₀.wk (B₀.wkFrom n) : .sort (lv₁.imax uB₀) := by
          simpa [Expr.wk] using (Defeq.forallEDF hDLv₁ hB₀Sort hB₀Sort).wk D₀
        have hVarTy : L.E[Γ.snoc D₀] ⊢ .var (Fin.last n) : D₀.wk := by
          simpa [Ctx.get_last] using hΓD.var (Fin.last n)
        obtain ⟨hBB, B', hBRep, hBEq⟩ :=
          (ihInst.2 L hLInst (k + 1) (Γ.snoc D₀) ρ' D₀.wk (B₀.wkFrom n) (lv₁.imax uB₀) hΓD
            RigidDomBelow.restrict.extend hloc' ((CVal.Below.lamType hdBk hσBk).mono (Nat.le_succ k))
            (CVal.Below.rigidVar hdBk) hltRep_w hPiWk).1 (.var (Fin.last n)) hVarTy (.inl hRigidRep)
        have hB₀Inst : (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ := by
          rw [← Expr.inst]; exact Expr.inst_wkFrom_last B₀
        have hBEq' : L.E[Γ.snoc D₀] ⊢ B₀ ≡ B' : .sort uB₀ := by
          rw [hB₀Inst] at hBEq; exact hBEq uB₀ hB₀Sort
        obtain ⟨hbtB, bt', hbtRep, hBbt⟩ :=
          ihB.1.2 L hLB (k + 1) (Γ.snoc D₀) ρ' B' hΓD RigidDomBelow.restrict.extend hloc' hBB hBRep ⟨.sort uB₀, hBEq'.right⟩
        obtain ⟨uBt, hbtSort⟩ := hBbt.regular
        obtain ⟨_, su₂', hsu₂Rep, hbtW⟩ :=
          ihBtW.2 L hLBtW (k + 1) (Γ.snoc D₀) ρ' bt' hΓD RigidDomBelow.restrict.extend hloc' hbtB hbtRep ⟨.sort uBt, hbtSort⟩
        cases hsu₂Rep with
        | @sort _ lv₂ hlv₂ =>
          have hB'Lv₂ : L.E[Γ.snoc D₀] ⊢ B' : .sort lv₂ := Defeq.defeqDF (hbtW (.sort uBt) hbtSort) hBbt
          have hB₀Lv₂ : L.E[Γ.snoc D₀] ⊢ B₀ : .sort lv₂ :=
            (Defeq.uniqTy L.hE hΓD hBEq'.right hB'Lv₂).conv hBEq'.left
          exact ⟨.sort, .sort (lv₁.imax lv₂), .sort (hlv₁.imax hlv₂), Defeq.forallEDF hDLv₁ hB₀Lv₂ hB₀Lv₂⟩
  refine ⟨hIO, fun _ L hL _ _ dep n Γ ρ hΓ hρ hloc hvB hsc => ?_⟩
  cases hsc with
  | @lamType _ _ _ len m' sub D₀ b' B₀ Ξ' φ _ hDRep hD₀Sort _ hfm hσRep hbDen hbpt hbTy =>
    obtain ⟨uD₀, hD₀Ty⟩ := hD₀Sort
    obtain ⟨uB₀, hB₀Ty⟩ := hbTy.regular
    have hcellEx : ∀ idx : Fin len, ∃ v, (¬ Avoids W b (idx.val + 1) →
        σ.cell idx.val = some v ∧ RepC W L Γ ρ v (sub ⟨len - 1 - idx.val, by omega⟩)) := by
      intro idx
      by_cases hnav : ¬ Avoids W b (idx.val + 1)
      · obtain ⟨v, hcell, hrep⟩ := hσRep.2.2.2 idx.val idx.isLt hnav
        exact ⟨v, fun _ => ⟨hcell, hrep⟩⟩
      · exact ⟨.unused, fun h => absurd h hnav⟩
    choose vals hvals using hcellEx
    have hltRep : RepC W L Γ ρ (.lamType d σ b) (.forallE D₀ B₀) := by
      have hbTy' : L.E[Γ.snoc D₀] ⊢ (b'{Level.param (ℓ := L.ps.length)}).subst sub.lift : B₀ := by simpa using hbTy
      exact RepC.lamType vals hDRep hσRep.1 hσRep.2.1 hfm.1 hσRep.2.2.1
        (fun i hi hs => (hvals ⟨i, hi⟩ hs).1) (fun i hi hs => (hvals ⟨i, hi⟩ hs).2)
        hbDen hbpt hbTy'
    have hPiTy : L.E[Γ] ⊢ .forallE D₀ B₀ : .sort (uD₀.imax uB₀) := Defeq.forallEDF hD₀Ty hB₀Ty hB₀Ty
    obtain ⟨hSB, T', hTRep, hPiLv⟩ := hIO.2 L hL dep Γ ρ (.forallE D₀ B₀) hΓ hρ hloc.2 hvB hltRep ⟨_, hPiTy⟩
    exact ⟨hSB, .forallE D₀ B₀, T', hltRep, hTRep, hPiLv⟩

theorem sound_vNeutral {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {h : CHead} {args : List CVal} {T τ : CVal}
    (ihH : SoundnessMotive W g Δ (.headTy gr h T))
    (ihS : SoundnessMotive W g Δ (.spine gr h.bare T args τ)) :
    SoundnessMotive W g Δ (.vtype gr (.neutral h args) τ) := by
  have hfootH : ∀ c, CValNames W.node T c →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.neutral h args) τ)) c := fun c hc =>
    (ihH.1 c hc).of_sub (fun y hy => by
      rcases hy with hy | hy; exact .inl hy; exact .inr (.neuHead hy))
  have hfootS : ∀ y, Form.inputNames W Δ (.spine .io h.bare T args τ) y →
      CFootprint W g (Form.inputNames W Δ (.vtype .io (.neutral h args) τ)) y := by
    rintro y (hy | hy | hy | ⟨a, ha, hac⟩)
    · exact .ofKey (.inl hy)
    · cases hy with
      | neuHead hh => exact .ofKey (.inr (.neuHead hh))
      | neuSpine hm _ => cases hm
    · exact hfootH y hy
    · exact .ofKey (.inr (.neuSpine ha hac))
  have hIO : MotiveVTypeIO W g Δ (.neutral h args) τ := by
    refine ⟨fun c hc => (ihS.1 c hc).mono hfootS, fun L hL dep n Γ ρ e hΓ hρ hloc hvB hr hty => ?_⟩
    cases hr with
    | @neutral _ _ h' args' hhRep hlen hargsRep =>
      cases hvB with
      | neutral hhB hargsB =>
        have hLH := hL.of_sub (K₁ := Form.inputNames W Δ (.headTy gr h T)) (fun y hy => by
          rcases hy with hy | hy; exact .inl hy; exact .inr (.neuHead hy))
        have hLS := hL.mono (K₁ := Form.inputNames W Δ (.spine gr h.bare T args τ)) hfootS
        obtain ⟨U₀, hU₀⟩ := hty
        obtain ⟨⟨Th, hhTy0⟩, _⟩ := applyArgs_typed_parts hU₀
        obtain ⟨hTB, T', hTRep, hhTy⟩ := ihH.2.1 L hLH dep Γ ρ h' hΓ hρ hloc hhB hhRep ⟨Th, hhTy0⟩
        have hF2 : List.Forall₂ (RepC W L Γ ρ) args args' := by
          rw [List.forall₂_iff_get]
          exact ⟨hlen, fun i hi _ => hargsRep i hi⟩
        exact ihS.2.1 L hLS dep Γ ρ h' T' args' hΓ hρ hloc hTB hargsB hTRep hF2 hhTy ⟨U₀, hU₀⟩
  cases gr with
  | io => exact hIO
  | full =>
    refine ⟨hIO, fun hu L hL hps hLu dep n Γ ρ hΓ hρ hloc hvB hsc => ?_⟩
    cases hsc with
    | neutral hhSc hargsSc =>
      cases hvB with
      | neutral hhB hargsB =>
        have hLH := hL.of_sub (K₁ := Form.inputNames W Δ (.headTy .full h T)) (fun y hy => by
          rcases hy with hy | hy; exact .inl hy; exact .inr (.neuHead hy))
        have hLS := hL.mono (K₁ := Form.inputNames W Δ (.spine .full h.bare T args τ)) hfootS
        obtain ⟨hTB, h', T', hhRep, hTRep, hhTy⟩ := ihH.2.2 rfl hu L hLH hps hLu dep Γ ρ hΓ hρ hloc hhB hhSc
        obtain ⟨hτB, args', U', hF2, hURep, happTy⟩ :=
          ihS.2.2 rfl hu L hLS hps hLu dep Γ ρ h' T' hΓ hρ hloc hTB hargsB
            (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact hargsSc i hi)
            hTRep hhTy
        have ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hF2
        have hneuRep : RepC W L Γ ρ (.neutral h args) (applyArgs h' args') :=
          .neutral hhRep hlen (fun i hi => hget i hi (hlen ▸ hi))
        exact ⟨hτB, applyArgs h' args', U', hneuRep, hURep, happTy⟩

theorem sound_vtypeVariant {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {c c' τ : CVal}
    (ht : TagVariant W.ClassFits c c')
    (ih : SoundnessMotive W g Δ (.vtype gr c' τ)) :
    SoundnessMotive W g Δ (.vtype gr c τ) := by
  have hsub : ∀ x, Form.inputNames W Δ (.vtype .io c' τ) x → Form.inputNames W Δ (.vtype .io c τ) x := by
    rintro x (hx | hx)
    · exact .inl hx
    · exact .inr (tagRel_names (tagRel_symm ht) x hx)
  have hIO_of : MotiveVTypeIO W g Δ c' τ → MotiveVTypeIO W g Δ c τ := fun hI =>
    ⟨fun y hy => (hI.1 y hy).of_sub hsub,
      fun L hL d n Γ ρ e hΓ hρ hloc hcB hr hty =>
        hI.2 L (hL.of_sub hsub) d Γ ρ e hΓ hρ hloc (tagRel_below ht hcB) (tagRel_repC ht e hr) hty⟩
  cases gr with
  | io => exact hIO_of ih
  | full =>
    refine ⟨hIO_of ih.1, fun hu L hL hps hLu d n Γ ρ hΓ hρ hloc hcB hsc => ?_⟩
    obtain ⟨hτB, e, T', hr', hTRep, heTy⟩ :=
      ih.2 hu L (hL.of_sub hsub) hps hLu d Γ ρ hΓ hρ hloc (tagRel_below ht hcB) (tagRel_valScoped ht hsc)
    exact ⟨hτB, e, T', tagRel_repC (tagRel_symm ht) e hr', hTRep, heTy⟩

theorem sound_spineNil {W : World} {g : GenContextC} {Δ : Ctx} {gr : Grade}
    {c T : CVal} :
    SoundnessMotive W g Δ (.spine gr c T List.nil T) := by
  refine ⟨fun _ hc => .ofKey (.inr (.inr (.inl hc))),
    fun _ _ _ _ _ _ c' T' args' _ _ _ hTB _ hTRep hF2 hcT _ => ?_,
    fun _ _ _ _ _ _ _ _ _ _ c' T' _ _ _ hTB _ _ hTRep hcT => ?_⟩
  · cases hF2; exact ⟨hTB, T', hTRep, hcT⟩
  · exact ⟨hTB, List.nil, T', .nil, hTRep, hcT⟩

theorem sound_spineAppIO {W : World} {g : GenContextC} {Δ : Ctx}
    {c T P a T' : CVal} {args : List CVal} {τ : CVal}
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihI : SoundnessMotive W g Δ (.inst P a T'))
    (ihR : SoundnessMotive W g Δ (.spine .io (c.snocApp a) T' args τ)) :
    SoundnessMotive W g Δ (.spine .io c T (a :: args) τ) := by
  have hfootP : ∀ x, CValNames W.node P x →
      CFootprint W g (Form.inputNames W Δ (.spine .io c T (a :: args) τ)) x := fun x hx =>
    (ihW.1 x hx).of_sub (fun y hy => by rcases hy with hy | hy; exact .inl hy; exact .inr (.inr (.inl hy)))
  have hfootT' : ∀ x, CValNames W.node T' x →
      CFootprint W g (Form.inputNames W Δ (.spine .io c T (a :: args) τ)) x := fun x hx =>
    (ihI.1 x hx).mono (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .ofKey (.inl hy)
      · exact hfootP y hy
      · exact .ofKey (.inr (.inr (.inr ⟨a, List.mem_cons_self, hy⟩))))
  have hfootR : ∀ y, Form.inputNames W Δ (.spine .io (c.snocApp a) T' args τ) y →
      CFootprint W g (Form.inputNames W Δ (.spine .io c T (a :: args) τ)) y := by
    rintro y (hy | hy | hy | ⟨b, hb, hbc⟩)
    · exact .ofKey (.inl hy)
    · cases c with
      | neutral h sp =>
        simp only [CVal.snocApp] at hy
        cases hy with
        | neuHead hh => exact .ofKey (.inr (.inl (.neuHead hh)))
        | neuSpine hm ha =>
          rcases List.mem_append.mp hm with hm | hm
          · exact .ofKey (.inr (.inl (.neuSpine hm ha)))
          · rcases List.mem_singleton.mp hm with rfl
            exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, ha⟩)))
      | lam _ _ _ | pi _ _ _ | lamType _ _ _ | sort _ | nat _ | str _ | unused =>
        exact .ofKey (.inr (.inl hy))
    · exact hfootT' y hy
    · exact .ofKey (.inr (.inr (.inr ⟨b, List.mem_cons_of_mem _ hb, hbc⟩)))
  refine ⟨fun x hx => (ihR.1 x hx).mono hfootR,
    fun L hL dep n Γ ρ c' Tc' args' hΓ hρ hloc hTB hargsB hTRep hF2 hcT happ => ?_,
    fun h => by cases h⟩
  cases hF2 with
  | cons haRep hrestRep =>
    rename_i a' rest'
    have hLW := hL.of_sub (K₁ := Form.inputNames W Δ (.whnf T P)) (fun y hy => by
      rcases hy with hy | hy; exact .inl hy; exact .inr (.inr (.inl hy)))
    have hLI := hL.mono (K₁ := Form.inputNames W Δ (.inst P a T')) (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .ofKey (.inl hy)
      · exact hfootP y hy
      · exact .ofKey (.inr (.inr (.inr ⟨a, List.mem_cons_self, hy⟩))))
    have hLR := hL.mono (K₁ := Form.inputNames W Δ (.spine .io (c.snocApp a) T' args τ)) hfootR
    obtain ⟨U₀, hU₀⟩ := happ
    have hU₀' : L.E[Γ] ⊢ applyArgs (.app c' a') rest' : U₀ := hU₀
    obtain ⟨⟨Tca, hca⟩, _⟩ := applyArgs_typed_parts hU₀'
    obtain ⟨D₁, B₁, hc1, ha1, _⟩ := Defeq.app_inv hca
    obtain ⟨uT, hTSort⟩ := hcT.regular
    obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hLW dep Γ ρ Tc' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
    have hTP' := hTP (.sort uT) hTSort
    have hcP' : L.E[Γ] ⊢ c' : P' := Defeq.defeqDF hTP' hcT
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
    have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTP'.right
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hcP' hc1)
    have haD₀ : L.E[Γ] ⊢ a' : D₀ := hDTEq.symm.conv ha1
    obtain ⟨hT'B, R, hRRep, hBR⟩ :=
      (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB (hargsB a List.mem_cons_self) hPRep hTP'.right).1
        a' haD₀ (.inl haRep)
    have hBR' := hBR uB₀ (hB₀Ty.inst_congr haD₀)
    have hcaR : L.E[Γ] ⊢ .app c' a' : R :=
      Defeq.defeqDF hBR' (Defeq.appDF hD₀Ty hB₀Ty hcP' haD₀ (hB₀Ty.inst_congr haD₀))
    exact ihR.2.1 L hLR dep Γ ρ (.app c' a') R rest' hΓ hρ hloc hT'B
      (fun b hb => hargsB b (List.mem_cons_of_mem _ hb)) hRRep hrestRep hcaR ⟨U₀, hU₀'⟩

theorem sound_spineAppFull {W : World} {g : GenContextC} {Δ : Ctx}
    {c T P D a ta T' : CVal} {dir : Bool} {args : List CVal} {τ : CVal}
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihD : SoundnessMotive W g Δ (.dom P D))
    (ihA : SoundnessMotive W g Δ (.vtype .full a ta))
    (ihC1 : dir = true → SoundnessMotive W g Δ (.conv D ta))
    (ihC2 : dir = false → SoundnessMotive W g Δ (.conv ta D))
    (ihI : SoundnessMotive W g Δ (.inst P a T'))
    (ihR : SoundnessMotive W g Δ (.spine .full (c.snocApp a) T' args τ)) :
    SoundnessMotive W g Δ (.spine .full c T (a :: args) τ) := by
  have hIO := sound_spineAppIO ihW hpi ihI ⟨ihR.1, ihR.2.1, fun h => by cases h⟩
  refine ⟨hIO.1, hIO.2.1, fun _ hu L hL hps hLu dep n Γ ρ c' Tc' hΓ hρ hloc hTB hargsB hargsSc hTRep hcT => ?_⟩
  have hfootP : ∀ x, CValNames W.node P x →
      CFootprint W g (Form.inputNames W Δ (.spine .full c T (a :: args) τ)) x := fun x hx =>
    (ihW.1 x hx).of_sub (fun y hy => by rcases hy with hy | hy; exact .inl hy; exact .inr (.inr (.inl hy)))
  have hfootD : ∀ x, CValNames W.node D x →
      CFootprint W g (Form.inputNames W Δ (.spine .full c T (a :: args) τ)) x := fun x hx =>
    (ihD.1 x hx).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootP y hy)
  have hfootTa : ∀ x, CValNames W.node ta x →
      CFootprint W g (Form.inputNames W Δ (.spine .full c T (a :: args) τ)) x := fun x hx =>
    (ihA.1.1 x hx).of_sub (fun y hy => by
      rcases hy with hy | hy; exact .inl hy; exact .inr (.inr (.inr ⟨a, List.mem_cons_self, hy⟩)))
  have hfootT' : ∀ x, CValNames W.node T' x →
      CFootprint W g (Form.inputNames W Δ (.spine .full c T (a :: args) τ)) x := fun x hx =>
    (ihI.1 x hx).mono (fun y hy => by
      rcases hy with hy | hy | hy
      · exact .ofKey (.inl hy)
      · exact hfootP y hy
      · exact .ofKey (.inr (.inr (.inr ⟨a, List.mem_cons_self, hy⟩))))
  have hLW := hL.of_sub (K₁ := Form.inputNames W Δ (.whnf T P)) (fun y hy => by
    rcases hy with hy | hy; exact .inl hy; exact .inr (.inr (.inl hy)))
  have hLD := hL.mono (K₁ := Form.inputNames W Δ (.dom P D)) (fun y hy => by
    rcases hy with hy | hy; exact .ofKey (.inl hy); exact hfootP y hy)
  have hLA := hL.of_sub (K₁ := Form.inputNames W Δ (.vtype .full a ta)) (fun y hy => by
    rcases hy with hy | hy; exact .inl hy; exact .inr (.inr (.inr ⟨a, List.mem_cons_self, hy⟩)))
  have hLI := hL.mono (K₁ := Form.inputNames W Δ (.inst P a T')) (fun y hy => by
    rcases hy with hy | hy | hy
    · exact .ofKey (.inl hy)
    · exact hfootP y hy
    · exact .ofKey (.inr (.inr (.inr ⟨a, List.mem_cons_self, hy⟩))))
  have hLR : WorldAgreesC W g (Form.inputNames W Δ (.spine .full (c.snocApp a) T' args τ)) L := by
    refine hL.mono ?_
    rintro y (hy | hy | hy | ⟨b, hb, hbc⟩)
    · exact .ofKey (.inl hy)
    · cases c with
      | neutral h sp =>
        simp only [CVal.snocApp] at hy
        cases hy with
        | neuHead hh => exact .ofKey (.inr (.inl (.neuHead hh)))
        | neuSpine hm ha =>
          rcases List.mem_append.mp hm with hm | hm
          · exact .ofKey (.inr (.inl (.neuSpine hm ha)))
          · rcases List.mem_singleton.mp hm with rfl
            exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, ha⟩)))
      | lam _ _ _ | pi _ _ _ | lamType _ _ _ | sort _ | nat _ | str _ | unused =>
        exact .ofKey (.inr (.inl hy))
    · exact hfootT' y hy
    · exact .ofKey (.inr (.inr (.inr ⟨b, List.mem_cons_of_mem _ hb, hbc⟩)))
  obtain ⟨uT, hTSort⟩ := hcT.regular
  obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hLW dep Γ ρ Tc' hΓ hρ hloc.2 hTB hTRep ⟨.sort uT, hTSort⟩
  have hTP' := hTP (.sort uT) hTSort
  have hcP' : L.E[Γ] ⊢ c' : P' := Defeq.defeqDF hTP' hcT
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
  have ⟨⟨uD₀, hD₀Ty⟩, ⟨uB₀, hB₀Ty⟩⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hDB, D', hDRep, hDEq⟩ := ihD.2.1 L hLD dep Γ ρ D₀ B₀ hΓ hρ hloc.2 hPB (.inl hPRep) ⟨uD₀, hD₀Ty⟩
  have hDEq' := hDEq uD₀ hD₀Ty
  obtain ⟨htaB, a', ta', haRep, htaRep, haTy⟩ :=
    ihA.2 hu L hLA hps hLu dep Γ ρ hΓ hρ hloc (hargsB a List.mem_cons_self) (hargsSc a List.mem_cons_self)
  obtain ⟨uTa, htaSort⟩ := haTy.regular
  have hDtaEq : L.E[Γ] ⊢ D' ≡ ta' : .sort uD₀ := by
    cases hdir : dir with
    | true =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv D ta)) (fun y hy => by
        rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootD y hy; exact hfootTa y hy)
      exact ihC1 hdir L hLC dep Γ ρ D' ta' (.sort uD₀) (.sort uTa) hΓ hρ hloc.2 hDB htaB hDRep htaRep hDEq'.right htaSort
    | false =>
      have hLC := hL.mono (K₁ := Form.inputNames W Δ (.conv ta D)) (fun y hy => by
        rcases hy with hy | hy | hy; exact .ofKey (.inl hy); exact hfootTa y hy; exact hfootD y hy)
      have hsym := ihC2 hdir L hLC dep Γ ρ ta' D' (.sort uTa) (.sort uD₀) hΓ hρ hloc.2 htaB hDB htaRep hDRep htaSort hDEq'.right
      exact Defeq.retype L.hE hΓ hsym.symm hDEq'.right
  have haD₀ : L.E[Γ] ⊢ a' : D₀ := Defeq.defeqDF (hDEq'.trans hDtaEq).symm haTy
  obtain ⟨hT'B, R, hRRep, hBR⟩ :=
    (ihI.2 L hLI dep Γ ρ D₀ B₀ uT hΓ hρ hloc.2 hPB (hargsB a List.mem_cons_self) hPRep hTP'.right).1
      a' haD₀ (.inl haRep)
  have hBR' := hBR uB₀ (hB₀Ty.inst_congr haD₀)
  have hcaR : L.E[Γ] ⊢ .app c' a' : R :=
    Defeq.defeqDF hBR' (Defeq.appDF hD₀Ty hB₀Ty hcP' haD₀ (hB₀Ty.inst_congr haD₀))
  obtain ⟨hτB, rest', U', hrestF2, hURep, happTy⟩ :=
    ihR.2.2 rfl hu L hLR hps hLu dep Γ ρ (.app c' a') R hΓ hρ hloc hT'B
      (fun b hb => hargsB b (List.mem_cons_of_mem _ hb))
      (fun b hb => hargsSc b (List.mem_cons_of_mem _ hb))
      hRRep hcaR
  exact ⟨hτB, a' :: rest', U', .cons haRep hrestF2, hURep, happTy⟩

/-! ### 4. Proof-Only End and Signature Telescope Rules (4 rules) -/

theorem sound_fieldsEnd {W : World} {g : GenContextC} {Δ : Ctx} {T : CVal}
    {cn : Std.U32} {ls : List Lvl} {cls : nbe.Class} {sp : List CVal}
    (hWhnf : Derives W Δ (.whnf T (.neutral (.const cn ls cls) sp))) :
    SoundnessMotive W g Δ (.fieldsProofs T) := by
  intro _ _ _ _ _ _ _ _ args' _ _ _ _ _ _ hTpis _ _ _
  cases T with
  | pi d σ b =>
    have hPeq := derives_whnf_pi hWhnf
    cases hPeq
  | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | lamType _ _ _ | unused =>
    cases hTpis

theorem sound_teleHere {W : World} {g : GenContextC} {Δ : Ctx}
    {T P D : CVal} {k : Nat} {u : Lvl}
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P D))
    (ihLv : SoundnessMotive W g Δ (.level D u))
    (hu0 : u = Lvl.zero) :
    SoundnessMotive W g Δ (.teleArg T k k) := by
  intro L hL d n Γ ρ T' uT hΓ hρ hloc hTB hTRep hTSort ℓ₂ m ls Γ₂ σ f₂ pre D_out B_out hΓ₂ hσ hf₂ hlen happ
  have hpreNil : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hpreNil
  have hLdom := hL.mono (K₁ := Form.inputNames W Δ (.dom P D)) (fun x hx => by
    rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihW.1 x hx)
  have hLlv := hL.mono (K₁ := Form.inputNames W Δ (.level D u)) (fun x hx => by
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact (ihDom.1 x hx).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW.1 y hy))
  obtain ⟨hPB, P', hPRep, hTP⟩ := ihW.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
  have hTP' := hTP (.sort uT) hTSort
  obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
    cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
  have ⟨⟨uD, hDSort⟩, _⟩ := Defeq.forallE_inv hTP'.right
  obtain ⟨hDB, D', hDRep, hDD'⟩ := ihDom.2.1 L hLdom d Γ ρ D₀ B₀ hΓ hρ hloc hPB (.inl hPRep) ⟨uD, hDSort⟩
  have hDD'' := hDD' uD hDSort
  obtain ⟨lv, hlv, hD'lv⟩ := ihLv L hLlv d Γ ρ D' hΓ hρ hloc hDB hDRep ⟨uD, hDD''.right⟩
  have hlv0 : lv = .zero := by
    ext ν
    obtain ⟨φ, hφ⟩ := AssignMatches.exists_assign L.hnodup ν
    have h1 := hlv ν φ hφ
    rw [hu0] at h1
    exact h1.symm
  have hD₀Prop : L.E[Γ] ⊢ D₀ : .sort .zero :=
    (Defeq.uniqTy L.hE hΓ hDD''.right (hlv0 ▸ hD'lv)).conv hDD''.left
  have hTP_sub : L.E[Γ₂] ⊢ (T'{ls}).subst σ ≡ .forallE ((D₀{ls}).subst σ) ((B₀{ls}).subst σ.lift) : .sort (uT{ls}) := by
    simpa [Expr.inst_forallE, Expr.subst_forallE] using (hTP'.instLevel ls).substitution hσ
  have hf₂Pi : L.E[Γ₂] ⊢ f₂ : .forallE ((D₀{ls}).subst σ) ((B₀{ls}).subst σ.lift) := Defeq.defeqDF hTP_sub hf₂
  have hD₀_subProp : L.E[Γ₂] ⊢ (D₀{ls}).subst σ : .sort .zero := by
    have hz : (Level.zero : Level L.ps.length){ls} = Level.zero := by ext ν; rw [Level.eval_inst]; rfl
    simpa [hz] using (hD₀Prop.instLevel ls).substitution hσ
  have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ₂ (Defeq.uniqTy L.hE hΓ₂ hf₂Pi happ)
  have ⟨uOut, hOutSort⟩ := hDTEq.right
  obtain ⟨_, hEq⟩ := hDTEq.sort_uniq L.hE hΓ₂
  have huOut0 : uOut = .zero :=
    TypeEq.sort_inj L.hE hΓ₂ ((Defeq.uniqTy L.hE hΓ₂ hEq.right hOutSort).symm.trans
      (Defeq.uniqTy L.hE hΓ₂ hEq.left hD₀_subProp))
  exact huOut0 ▸ hOutSort

theorem sound_teleNext {W : World} {g : GenContextC} {Δ : Ctx}
    {T : CVal} {j k : Nat} {P D : CVal} {lvl : Nat} {B : CVal}
    (hjk : j < k)
    (ihW : SoundnessMotive W g Δ (.whnf T P))
    (hpi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P D))
    (hPB : P.Below lvl) (hDB : D.Below lvl)
    (ihInst : SoundnessMotive W g Δ (.inst P (.rigidVar lvl D) B))
    (ihRest : SoundnessMotive W g Δ (.teleArg B (j + 1) k)) :
    SoundnessMotive W g Δ (.teleArg T j k) := by
  intro L hL d n Γ ρ T' uT hΓ hρ hloc hTB hTRep hTSort ℓ₂ m ls Γ₂ σ f₂ pre D_out B_out hΓ₂ hσ hf₂ hlen happ
  cases pre with
  | nil => simp at hlen; omega
  | cons a₂ rest₂ =>
    have hLdom := hL.mono (K₁ := Form.inputNames W Δ (.dom P D)) (fun x hx => by
      rcases hx with hx | hx; exact .ofKey (.inl hx); exact ihW.1 x hx)
    have hLinst : WorldAgreesC W g (Form.inputNames W Δ (.inst P (.rigidVar lvl D) B)) L := by
      refine hL.mono ?_
      rintro x (hx | hx | hx)
      · exact .ofKey (.inl hx)
      · exact ihW.1 x hx
      · cases hx with
        | neuHead hh =>
          cases hh with
          | rigid hD =>
            exact (ihDom.1 x hD).mono (fun y hy => by rcases hy with hy | hy; exact .ofKey (.inl hy); exact ihW.1 y hy)
        | neuSpine hm _ => cases hm
    have hLrest : WorldAgreesC W g (Form.inputNames W Δ (.teleArg B (j + 1) k)) L := by
      refine hL.mono ?_
      rintro x (hx | hx)
      · exact .ofKey (.inl hx)
      · exact (ihInst.1 x hx).mono (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .ofKey (.inl hy)
          · exact ihW.1 y hy
          · cases hy with
            | neuHead hh =>
              cases hh with
              | rigid hD =>
                exact (ihDom.1 y hD).mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (.inl hz); exact ihW.1 z hz)
            | neuSpine hm _ => cases hm)
    obtain ⟨hPBd, P', hPRep, hTP⟩ := ihW.2 L hL d Γ ρ T' hΓ hρ hloc hTB hTRep ⟨.sort uT, hTSort⟩
    have hTP' := hTP (.sort uT) hTSort
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P <;> simp [IsPi] at hpi <;> cases hPRep <;> exact ⟨_, _, rfl⟩
    have ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hTP'.right
    obtain ⟨_, D', hDRep, hDD'⟩ := ihDom.2.1 L hLdom d Γ ρ D₀ B₀ hΓ hρ hloc hPBd (.inl hPRep) ⟨uD, hDSort⟩
    have hDD'' := hDD' uD hDSort
    have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨uD, hDD''.right⟩
    let ρr := ρ.restrictRigid lvl
    let ρ' := ρr.extendRigid lvl
    have hloc' : LocalsPartialOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := lvl)).extendRigid
    have hPRep_r := repC_frame L lvl Γ ρ ρr P (.forallE D₀ B₀) hPB rfl (restrictRigid_agree ρ.rigid lvl) hPRep
    have hDRep_r := repC_frame L lvl Γ ρ ρr D D' hDB rfl (restrictRigid_agree ρ.rigid lvl) hDRep
    have hPRep_w : RepC W L (Γ.snoc D') ρ' P (.forallE D₀.wk (B₀.wkFrom n)) := by
      simpa [Expr.wk] using RepC.wk_extendRigid hPB hPRep_r (D := D')
    have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar lvl D) (.var (Fin.last n)) :=
      RepC.rigidVar hDB hDRep_r
    have hVarTy : L.E[Γ.snoc D'] ⊢ .var (Fin.last n) : D₀.wk :=
      Defeq.defeqDF (hDD''.wk D').symm (by simpa [Ctx.get_last] using hΓD'.var (Fin.last n))
    have hPiWk : L.E[Γ.snoc D'] ⊢ .forallE D₀.wk (B₀.wkFrom n) : .sort uT := by
      simpa [Expr.wk] using hTP'.right.wk D'
    obtain ⟨hBB, B', hBRep, hBEq⟩ :=
      (ihInst.2 L hLinst (lvl + 1) (Γ.snoc D') ρ' D₀.wk (B₀.wkFrom n) uT hΓD'
        RigidDomBelow.restrict.extend hloc' (hPB.mono (Nat.le_succ lvl)) (CVal.Below.rigidVar hDB)
        hPRep_w hPiWk).1 (.var (Fin.last n)) hVarTy (.inl hRigidRep)
    have hB₀Inst : (B₀.wkFrom n).subst (Subst.id.extend (.var (Fin.last n))) = B₀ := by
      rw [← Expr.inst]; exact Expr.inst_wkFrom_last B₀
    have hBSort' : L.E[Γ.snoc D'] ⊢ B₀ : .sort uB := Defeq.snocConv hDD'' hBSort
    have hBEq' : L.E[Γ.snoc D'] ⊢ B₀ ≡ B' : .sort uB := by
      rw [hB₀Inst] at hBEq; exact hBEq uB hBSort'
    -- Now transport into `Γ₂` along `ls` and `σ.extend a₂`!
    have hTP_sub : L.E[Γ₂] ⊢ (T'{ls}).subst σ ≡ .forallE ((D₀{ls}).subst σ) ((B₀{ls}).subst σ.lift) : .sort (uT{ls}) := by
      simpa [Expr.inst_forallE, Expr.subst_forallE] using (hTP'.instLevel ls).substitution hσ
    have hf₂Pi : L.E[Γ₂] ⊢ f₂ : .forallE ((D₀{ls}).subst σ) ((B₀{ls}).subst σ.lift) := Defeq.defeqDF hTP_sub hf₂
    have happ' : L.E[Γ₂] ⊢ applyArgs (.app f₂ a₂) rest₂ : .forallE D_out B_out := happ
    obtain ⟨⟨_, hfa⟩, _⟩ := applyArgs_typed_parts happ'
    obtain ⟨D₁, B₁, hf1, ha1, _⟩ := Defeq.app_inv hfa
    have ⟨hDTEq, _⟩ := TypeEq.forallE_inj L.hE hΓ₂ (Defeq.uniqTy L.hE hΓ₂ hf₂Pi hf1)
    have haD₀ : L.E[Γ₂] ⊢ a₂ : (D₀{ls}).subst σ := hDTEq.symm.conv ha1
    have hDD_sub : L.E[Γ₂] ⊢ (D₀{ls}).subst σ ≡ (D'{ls}).subst σ : .sort (uD{ls}) := by
      simpa using (hDD''.instLevel ls).substitution hσ
    have haD' : L.E[Γ₂] ⊢ a₂ : (D'{ls}).subst σ := Defeq.defeqDF hDD_sub haD₀
    have hwkComp : Subst.wk.comp (σ.extend a₂) = σ := by
      funext w; simp [Subst.comp, Subst.wk, Subst.extend_castSucc]
    have hσExt : L.E[Γ₂] ⊢ σ.extend a₂ ⊣ (Γ.snoc D'){ls} := fun v => by
      cases v using Fin.lastCases with
      | last =>
        rw [Subst.extend_last]
        change L.E[Γ₂] ⊢ a₂ : (Ctx.get (Fin.last n) (Ctx.snoc (Γ{ls}) (D'{ls}))).subst (σ.extend a₂)
        rw [Ctx.get_last, Expr.wk_subst, hwkComp]
        exact haD'
      | cast w =>
        rw [Subst.extend_castSucc]
        have hne : w.castSucc.val ≠ n := Nat.ne_of_lt w.isLt
        change L.E[Γ₂] ⊢ σ w : (Ctx.get w.castSucc (Ctx.snoc (Γ{ls}) (D'{ls}))).subst (σ.extend a₂)
        rw [Ctx.get_snoc _ _ _ hne, Expr.wk_subst, hwkComp]
        exact hσ w
    have hBEq_sub : L.E[Γ₂] ⊢ (B₀{ls}).subst (σ.extend a₂) ≡ (B'{ls}).subst (σ.extend a₂) : .sort (uB{ls}) :=
      (hBEq'.instLevel ls).substitution hσExt
    have hfaB₀ : L.E[Γ₂] ⊢ .app f₂ a₂ : (B₀{ls}).subst (σ.extend a₂) := by
      have hDSort_sub : L.E[Γ₂] ⊢ (D₀{ls}).subst σ : .sort (uD{ls}) := by
        simpa using (hDSort.instLevel ls).substitution hσ
      have hBSort_sub : L.E[Γ₂.snoc ((D₀{ls}).subst σ)] ⊢ (B₀{ls}).subst σ.lift : .sort (uB{ls}) := by
        have hσL : L.E[Γ₂.snoc ((D₀{ls}).subst σ)] ⊢ σ.lift ⊣ (Γ.snoc D₀){ls} :=
          hσ.lift ⟨uD{ls}, hDSort.instLevel ls⟩
        exact (hBSort.instLevel ls).substitution hσL
      have h1 := Defeq.appDF hDSort_sub hBSort_sub hf₂Pi haD₀ (hBSort_sub.inst_congr haD₀)
      simpa [Expr.inst_subst_lift] using h1
    have hfaB' : L.E[Γ₂] ⊢ .app f₂ a₂ : (B'{ls}).subst (σ.extend a₂) := Defeq.defeqDF hBEq_sub hfaB₀
    exact ihRest L hLrest (lvl + 1) (Γ.snoc D') ρ' B' uB hΓD' RigidDomBelow.restrict.extend hloc'
      hBB hBRep hBEq'.right ls Γ₂ (σ.extend a₂) (.app f₂ a₂) rest₂ D_out B_out hΓ₂ hσExt hfaB'
      (by simp at hlen; omega) happ'

theorem sound_sigArg {W : World} {g : GenContextC} {Δ : Ctx}
    {cname : Std.U32} {k : Nat} {d : DeclInfo} {T : CVal}
    (hdecl : W.decl cname = some d)
    (ihCT : SoundnessMotive W g Δ (.constType cname (paramLevels d.params) T))
    (ihTele : SoundnessMotive W g Δ (.teleArg T 0 k)) :
    SoundnessMotive W g Δ (.sigArg cname k) := by
  intro L hL n Γ occ rc ls t pre D B hΓ hres hco hden hlen happ
  obtain ⟨rc', hnd, ty₀, u₀, hco', _, _, _, hdenAll, _, _, _, _, _⟩ := hL.declSound cname d occ hdecl hres
  rw [hco] at hco'; cases hco'
  let L' : LogicalWorld := L.withPs d.params hnd L.unsafe_ L.partial_
  have hL' : WorldAgreesC W g (Form.inputNames W Δ (.sigArg cname k)) L' :=
    hL.withPs d.params hnd L.unsafe_ L.partial_
  have hL'ct : WorldAgreesC W g (Form.inputNames W Δ (.constType cname (paramLevels d.params) T)) L' :=
    hL'.of_sub (fun x hx => by
      rcases hx with hx | rfl; exact .inl hx; exact .inr rfl)
  have hL'tele : WorldAgreesC W g (Form.inputNames W Δ (.teleArg T 0 k)) L' :=
    hL'.mono (fun x hx => by
      rcases hx with hx | hx
      · exact .ofKey (.inl hx)
      · exact (ihCT.1 x hx).of_sub (fun y hy => by rcases hy with hy | rfl; exact .inl hy; exact .inr rfl))
  have hlsLen : ls.length = d.params.length := by
    obtain ⟨tRep, hdenRep, _⟩ := hdenAll (List.replicate d.params.length (Level.zero : Level L.ps.length)) (by simp)
    simpa using denoteCoord_length_unique hden hdenRep
  let lsFun : Param d.params.length → Level L.ps.length := fun i => ls[i.val]'(by omega)
  let paramLs : List (Level d.params.length) := List.ofFn Level.param
  obtain ⟨_, _, _, _, hco'', _, _, _, hAll', _, _, _, _, _⟩ := hL'.declSound cname d occ hdecl hres
  dsimp only [L', LogicalWorld.withPs] at hco''
  rw [hco] at hco''; cases hco''
  obtain ⟨t₀, hden₀, _⟩ := hAll' paramLs (by simp [paramLs])
  have hdenParam : List.Forall₂ (LvlDenotes d.params) (paramLevels d.params) paramLs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [paramLevels, paramLs], fun i hi _ => ?_⟩
    simp only [paramLevels, paramLs, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    intro ν φ hφ
    have hi' : i < d.params.length := by simp [paramLevels] at hi; exact hi
    have hget := hφ ⟨i, hi'⟩
    exact hget
  obtain ⟨hT0B, T0', hT0Rep, ht₀T0'⟩ :=
    ihCT.2 L' hL'ct .nil VarMap.empty occ rc paramLs t₀ .nil LocalsPartialOK.of_empty_loc hres hco hdenParam hden₀
  obtain ⟨uT0, hT0Sort⟩ := ht₀T0'.regular
  have hdenInst : denoteCoord L.E L.B rc (paramLs.map (Level.inst lsFun)) = some (t₀{lsFun}) :=
    denoteCoord_instL lsFun hden₀
  have hmapEq : paramLs.map (Level.inst lsFun) = ls := by
    apply List.ext_getElem (by simp [paramLs, hlsLen])
    intro i hi1 _
    simp only [paramLs, List.getElem_map, List.getElem_ofFn, lsFun]
    apply Level.ext; intro ν
    exact Level.eval_inst (fun j : Param d.params.length => ls[j.val]'(by omega))
      ν (Level.param ⟨i, by simp [paramLs] at hi1; omega⟩)
  rw [hmapEq] at hdenInst
  have htEq : t = t₀{lsFun} := Option.some.inj (hden.symm.trans hdenInst)
  let T0'' : Expr L.ζ d.params.length 0 := T0'
  have hf₂Ty : L.E[Γ] ⊢ t.wkClosed : (T0''{lsFun}).subst Fin.elim0 := by
    rw [htEq, Expr.subst_closed]
    exact Defeq.wkClosed_defeq hΓ (ht₀T0'.instLevel lsFun)
  exact ihTele L' hL'tele 0 .nil VarMap.empty T0' uT0 .nil (fun _ h => absurd rfl h)
    LocalsPartialOK.of_empty_loc hT0B hT0Rep hT0Sort lsFun Γ Fin.elim0 t.wkClosed pre D B hΓ
    (fun v => v.elim0) hf₂Ty (by rw [Nat.zero_add]; exact hlen) happ

end Layered.Nbe.Sound
