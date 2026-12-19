import Layered.Check.Strengthen
import Layered.Check.CheckTyped
import Layered.Nbe.Motives

/-!
# Pre-Erasure Footprint Closure & Conditional Strengthening

Provides the operational strengthening and closure foundation for Part II of the M4 / Footprint
theorem:

- `maskWorld W S_drop`, `maskKnown W S_drop`, `dropNatKnownWorld W S_drop`;
- `preErasureClosed_worldSubClosed`: establishes all twelve fields of
  `WorldSubClosed (maskWorld W S_drop) W S_drop` directly from pre-erasure `CRowEdge` and term
  cleanliness;
- `localsSubClosed_maskLocal`: constructs the masked open local frame `Δ₀` using
  `maskLocal W' S_drop F_ok` for open checker contexts (and `Δ₀ = Δ` when `NoLocals Δ`);
- `derives_swap_nat_known` & `derives_strengthen_cond`: usage-conditional `KnownClean`
  generalization of `derives_strengthen_stage1` — `KnownClean` (`Nat`, `Nat.zero`, `Nat.succ`,
  `Bool.true`, `Bool.false`) is required only when kept rows or checked inputs actually use
  `.Nat` literals, `.Str` literals (`stringFullSchema`), or authorized native `Nat` operations;
- `declCertificate_strengthen_cond` & `quotTypeDerives_strengthen_cond`: direct strengthening
  wrappers for declaration and quotient-type checking certificates.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. World Masking, `preErasureClosed_worldSubClosed`, and Masked Open Locals -/

/-- Mask the five `Nat`/`Bool` builtin slots of `W.known` on dropped names (`S_drop n = true`),
leaving the seven string/char/list slots and `eager_reduce`/`and` untouched. -/
def maskKnown (W : World) (S_drop : U32 → Bool) : nbe.Known :=
  { W.known with
    nat := W.known.nat.filter (fun n => !S_drop n)
    nat_zero := W.known.nat_zero.filter (fun n => !S_drop n)
    nat_succ := W.known.nat_succ.filter (fun n => !S_drop n)
    bool_true := W.known.bool_true.filter (fun n => !S_drop n)
    bool_false := W.known.bool_false.filter (fun n => !S_drop n) }

/-- Auxiliary world with dropped `Nat`/`Bool` builtin slots erased from `W.known`. -/
def dropNatKnownWorld (W : World) (S_drop : U32 → Bool) : World :=
  { W with known := maskKnown W S_drop }

theorem option_filter_not_eq_some {α : Type} {o : Option α} {p : α → Bool} {a : α} :
    o.filter (fun x => !p x) = some a ↔ o = some a ∧ p a = false := by
  cases o with
  | none => simp [Option.filter]
  | some x =>
    cases hp : p x <;> simp [Option.filter, hp]
    · rintro rfl; exact hp
    · rintro rfl; exact hp

theorem knownClean_dropNatKnownWorld (W : World) (S_drop : U32 → Bool) :
    KnownClean (dropNatKnownWorld W S_drop) S_drop := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro n hn <;>
    exact (option_filter_not_eq_some.mp hn).2

theorem stringKnownClean_maskWorld {W : World} {S_drop : U32 → Bool} :
    StringKnownClean (maskWorld W S_drop) S_drop ↔ StringKnownClean W S_drop := Iff.rfl

theorem stringKnownClean_dropNatKnown {W : World} {S_drop : U32 → Bool} :
    StringKnownClean (dropNatKnownWorld W S_drop) S_drop ↔ StringKnownClean W S_drop := Iff.rfl

theorem cleanTerm_maskWorld {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e : U32} :
    CleanTerm (maskWorld W S_drop) S_drop F_ok e ↔ CleanTerm W S_drop F_ok e := Iff.rfl

theorem cleanTerm_dropNatKnown {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e : U32} :
    CleanTerm (dropNatKnownWorld W S_drop) S_drop F_ok e ↔ CleanTerm W S_drop F_ok e := Iff.rfl

theorem cRowEdge_maskWorld_imp {W : World} {S_drop : U32 → Bool} {n m : U32}
    (h : CRowEdge (maskWorld W S_drop) n m) : CRowEdge W n m := by
  have hdecl : ∀ {k d}, (maskWorld W S_drop).decl k = some d → W.decl k = some d := by
    intro k d hd
    dsimp [maskWorld] at hd
    split at hd
    · cases hd
    · exact hd
  cases h with
  | ty hd hct => exact .ty (hdecl hd) hct
  | defVal hd hs hk hct => exact .defVal (hdecl hd) hs hk hct
  | recRuleCtor hd hk hr => exact .recRuleCtor (hdecl hd) hk hr
  | recRuleRhs hd hk hr hct => exact .recRuleRhs (hdecl hd) hk hr hct
  | ctorInduct hd hk => exact .ctorInduct (hdecl hd) hk
  | recInduct hd hk => exact .recInduct (hdecl hd) hk
  | indCtor hd hk hc => exact .indCtor (hdecl hd) hk hc
  | indAll hd hk hm => exact .indAll (hdecl hd) hk hm

/-- **Pre-erasure closure yields all twelve fields of `WorldSubClosed (maskWorld W S_drop) W S_drop`**. -/
theorem preErasureClosed_worldSubClosed {W : World} {S_drop : U32 → Bool}
    (hRow : ∀ n d m, W.decl n = some d → S_drop n = false → CRowEdge W n m → S_drop m = false)
    (hTy : ∀ n d, W.decl n = some d → S_drop n = false → CleanTerm W S_drop (fun _ => False) d.ty)
    (hDef : ∀ n d val hints, W.decl n = some d → S_drop n = false → d.Safe →
      d.kind = .Definition val hints → CleanTerm W S_drop (fun _ => False) val)
    (hRec : ∀ n d np ni nm nmin rules k ind r, W.decl n = some d → S_drop n = false →
      d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
      CleanTerm W S_drop (fun _ => False) r.rhs) :
    WorldSubClosed (maskWorld W S_drop) W S_drop where
  node_eq := rfl
  srcLevel_eq := rfl
  level_eq := rfl
  known_eq := rfl
  natOp_eq := rfl
  authorized_clean := fun _ _ => Iff.rfl
  decl_clean n hfn := by simp [maskWorld, hfn]
  decl_new n htn := by simp [maskWorld, htn]
  row_closed n d m hd hce := by
    dsimp [maskWorld] at hd
    split at hd
    · cases hd
    · next hfn =>
      exact hRow n d m hd (Bool.eq_false_iff.mpr hfn) (cRowEdge_maskWorld_imp hce)
  decl_ty_clean n d hd := by
    dsimp [maskWorld] at hd
    split at hd
    · cases hd
    · next hfn =>
      exact hTy n d hd (Bool.eq_false_iff.mpr hfn)
  decl_def_clean n d val hints hd hs hk := by
    dsimp [maskWorld] at hd
    split at hd
    · cases hd
    · next hfn =>
      exact hDef n d val hints hd (Bool.eq_false_iff.mpr hfn) hs hk
  decl_rec_clean n d np ni nm nmin rules k ind r hd hk hr := by
    dsimp [maskWorld] at hd
    split at hd
    · cases hd
    · next hfn =>
      exact hRec n d np ni nm nmin rules k ind r hd (Bool.eq_false_iff.mpr hfn) hk hr

theorem cRowEdge_dropNatKnown_imp {W : World} {S_drop : U32 → Bool} {n m : U32}
    (h : CRowEdge (dropNatKnownWorld W S_drop) n m) : CRowEdge W n m := by
  cases h with
  | ty hd hct => exact .ty hd hct
  | defVal hd hs hk hct => exact .defVal hd hs hk hct
  | recRuleCtor hd hk hr => exact .recRuleCtor hd hk hr
  | recRuleRhs hd hk hr hct => exact .recRuleRhs hd hk hr hct
  | ctorInduct hd hk => exact .ctorInduct hd hk
  | recInduct hd hk => exact .recInduct hd hk
  | indCtor hd hk hc => exact .indCtor hd hk hc
  | indAll hd hk hm => exact .indAll hd hk hm

theorem worldSubClosed_dropNatKnown {W' W : World} {S_drop : U32 → Bool}
    (hSub : WorldSubClosed W' W S_drop) :
    WorldSubClosed (dropNatKnownWorld W' S_drop) (dropNatKnownWorld W S_drop) S_drop where
  node_eq := hSub.node_eq
  srcLevel_eq := hSub.srcLevel_eq
  level_eq := hSub.level_eq
  known_eq := by simp [dropNatKnownWorld, maskKnown, hSub.known_eq]
  natOp_eq := hSub.natOp_eq
  authorized_clean := hSub.authorized_clean
  decl_clean := hSub.decl_clean
  decl_new := hSub.decl_new
  row_closed n d m hd hce := hSub.row_closed n d m hd (cRowEdge_dropNatKnown_imp hce)
  decl_ty_clean := hSub.decl_ty_clean
  decl_def_clean := hSub.decl_def_clean
  decl_rec_clean := hSub.decl_rec_clean

mutual
private theorem cleanVal_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ v : CVal, CleanVal (dropNatKnownWorld W S_drop) S_drop F_ok v ↔ CleanVal W S_drop F_ok v
  | .neutral h args => and_congr (cleanHead_dropNatKnown_iff W S_drop F_ok h)
      (cleanSpine_dropNatKnown_iff W S_drop F_ok args)
  | .lam _ (.mk _ cs) _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr
        (cleanCells_dropNatKnown_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl)) 0 cs)
        (cleanCells_dropNatKnown_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl)) 0 cs)
  | .pi _ (.mk _ cs) _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr
        (cleanCells_dropNatKnown_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl)) 0 cs)
        (cleanCells_dropNatKnown_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl)) 0 cs)
  | .lamType d (.mk _ cs) _ =>
    and_congr (cleanVal_dropNatKnown_iff W S_drop F_ok d)
      (and_congr_right fun _ =>
        cleanCells_dropNatKnown_iff W S_drop F_ok _ _
          (fun _ => not_congr (avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl)) 0 cs)
  | .sort _ => Iff.rfl
  | .nat _ => Iff.rfl
  | .str _ => Iff.rfl
  | .unused => Iff.rfl

private theorem cleanHead_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ h : CHead, CleanHead (dropNatKnownWorld W S_drop) S_drop F_ok h ↔ CleanHead W S_drop F_ok h
  | .rigid _ ty => cleanVal_dropNatKnown_iff W S_drop F_ok ty
  | .loc _ _ ty _ => and_congr_right fun _ => and_congr_left fun _ => cleanVal_dropNatKnown_iff W S_drop F_ok ty
  | .const _ _ _ => Iff.rfl
  | .proj _ _ recv => and_congr_right fun _ => cleanVal_dropNatKnown_iff W S_drop F_ok recv
  | .stuck fn => cleanVal_dropNatKnown_iff W S_drop F_ok fn

private theorem cleanSpine_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ sp : List CVal, CleanSpine (dropNatKnownWorld W S_drop) S_drop F_ok sp ↔ CleanSpine W S_drop F_ok sp
  | [] => Iff.rfl
  | a :: rest => and_congr (cleanVal_dropNatKnown_iff W S_drop F_ok a)
      (cleanSpine_dropNatKnown_iff W S_drop F_ok rest)

private theorem cleanCells_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop)
    (P₁ P₂ : Nat → Prop) (hP : ∀ k, P₁ k ↔ P₂ k) : ∀ (k : Nat) (cs : List (Option CVal)),
    CleanCellsFor (dropNatKnownWorld W S_drop) S_drop F_ok P₁ k cs ↔ CleanCellsFor W S_drop F_ok P₂ k cs
  | _, [] => Iff.rfl
  | k, none :: rest => cleanCells_dropNatKnown_iff W S_drop F_ok P₁ P₂ hP (k + 1) rest
  | k, some a :: rest => and_congr (imp_congr (hP k) (cleanVal_dropNatKnown_iff W S_drop F_ok a))
      (cleanCells_dropNatKnown_iff W S_drop F_ok P₁ P₂ hP (k + 1) rest)
end

/-- `CleanHead`/`CleanVal`/`CleanSpine`/`CleanCellsFor` only depend on `W.node` and the seven
string/char/list slots of `W.known`, so erasing the five `Nat`/`Bool` slots leaves them identical. -/
theorem clean_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    (∀ v, CleanVal (dropNatKnownWorld W S_drop) S_drop F_ok v ↔ CleanVal W S_drop F_ok v) ∧
    (∀ h, CleanHead (dropNatKnownWorld W S_drop) S_drop F_ok h ↔ CleanHead W S_drop F_ok h) ∧
    (∀ sp, CleanSpine (dropNatKnownWorld W S_drop) S_drop F_ok sp ↔ CleanSpine W S_drop F_ok sp) ∧
    (∀ P k cs, CleanCellsFor (dropNatKnownWorld W S_drop) S_drop F_ok P k cs ↔
      CleanCellsFor W S_drop F_ok P k cs) :=
  ⟨cleanVal_dropNatKnown_iff W S_drop F_ok, cleanHead_dropNatKnown_iff W S_drop F_ok,
   cleanSpine_dropNatKnown_iff W S_drop F_ok,
   fun P => cleanCells_dropNatKnown_iff W S_drop F_ok P P (fun _ => Iff.rfl)⟩

mutual
private theorem maskVal_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ v : CVal, maskVal (dropNatKnownWorld W S_drop) S_drop F_ok v = maskVal W S_drop F_ok v
  | .neutral h args => by
    simp only [maskVal, maskHead_dropNatKnown_eq W S_drop F_ok h, maskSpine_dropNatKnown_eq W S_drop F_ok args]
  | .lam _ (.mk _ cs) _ => by
    simp only [maskVal, maskEnv, maskCells_dropNatKnown_eq W S_drop F_ok cs]
  | .pi _ (.mk _ cs) _ => by
    simp only [maskVal, maskEnv, maskCells_dropNatKnown_eq W S_drop F_ok cs]
  | .lamType d (.mk _ cs) _ => by
    simp only [maskVal, maskEnv, maskVal_dropNatKnown_eq W S_drop F_ok d,
      maskCells_dropNatKnown_eq W S_drop F_ok cs]
  | .sort _ => rfl
  | .nat _ => rfl
  | .str _ => rfl
  | .unused => rfl

private theorem maskHead_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ h : CHead, maskHead (dropNatKnownWorld W S_drop) S_drop F_ok h = maskHead W S_drop F_ok h
  | .rigid _ ty => by simp only [maskHead, maskVal_dropNatKnown_eq W S_drop F_ok ty]
  | .loc _ _ ty _ => by simp only [maskHead, maskVal_dropNatKnown_eq W S_drop F_ok ty]
  | .const _ _ _ => rfl
  | .proj _ _ recv => by simp only [maskHead, maskVal_dropNatKnown_eq W S_drop F_ok recv]
  | .stuck fn => by simp only [maskHead, maskVal_dropNatKnown_eq W S_drop F_ok fn]

private theorem maskSpine_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ sp : List CVal, maskSpine (dropNatKnownWorld W S_drop) S_drop F_ok sp = maskSpine W S_drop F_ok sp
  | [] => rfl
  | a :: rest => by
    simp only [maskSpine, maskVal_dropNatKnown_eq W S_drop F_ok a, maskSpine_dropNatKnown_eq W S_drop F_ok rest]

private theorem maskCells_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ cs : List (Option CVal),
      maskCells (dropNatKnownWorld W S_drop) S_drop F_ok cs = maskCells W S_drop F_ok cs
  | [] => rfl
  | none :: rest => by simp only [maskCells, maskCells_dropNatKnown_eq W S_drop F_ok rest]
  | some a :: rest => by
    simp only [maskCells, maskCells_dropNatKnown_eq W S_drop F_ok rest]
    congr 1
    by_cases ha : CleanVal W S_drop F_ok a
    · have ha' : CleanVal (dropNatKnownWorld W S_drop) S_drop F_ok a :=
        (cleanVal_dropNatKnown_iff W S_drop F_ok a).mpr ha
      simp [ha, ha', maskVal_dropNatKnown_eq W S_drop F_ok a]
    · have ha' : ¬ CleanVal (dropNatKnownWorld W S_drop) S_drop F_ok a :=
        fun h => ha ((cleanVal_dropNatKnown_iff W S_drop F_ok a).mp h)
      simp [ha, ha']
end

theorem mask_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    (∀ v, maskVal (dropNatKnownWorld W S_drop) S_drop F_ok v = maskVal W S_drop F_ok v) ∧
    (∀ h, maskHead (dropNatKnownWorld W S_drop) S_drop F_ok h = maskHead W S_drop F_ok h) ∧
    (∀ sp, maskSpine (dropNatKnownWorld W S_drop) S_drop F_ok sp = maskSpine W S_drop F_ok sp) ∧
    (∀ σ, maskEnv (dropNatKnownWorld W S_drop) S_drop F_ok σ = maskEnv W S_drop F_ok σ) :=
  ⟨maskVal_dropNatKnown_eq W S_drop F_ok, maskHead_dropNatKnown_eq W S_drop F_ok,
   maskSpine_dropNatKnown_eq W S_drop F_ok,
   fun ⟨_, cs⟩ => by simp only [maskEnv, maskCells_dropNatKnown_eq W S_drop F_ok cs]⟩

theorem maskForm_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (f : Form) :
    maskForm (dropNatKnownWorld W S_drop) S_drop F_ok f = maskForm W S_drop F_ok f := by
  obtain ⟨hv, hh, hsp, hσ⟩ := mask_dropNatKnown_eq W S_drop F_ok
  cases f <;> simp only [maskForm, hv, hh, hsp, hσ]

theorem maskLocal_dropNatKnown_eq (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (l : LocalCode) :
    maskLocal (dropNatKnownWorld W S_drop) S_drop F_ok l = maskLocal W S_drop F_ok l := by
  simp only [maskLocal, (mask_dropNatKnown_eq W S_drop F_ok).1]

theorem cleanInputs_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (f : Form) :
    CleanInputs (dropNatKnownWorld W S_drop) S_drop F_ok f ↔ CleanInputs W S_drop F_ok f := by
  obtain ⟨hv, hh, hsp, _⟩ := clean_dropNatKnown_iff W S_drop F_ok
  have hce : ∀ e σ, CleanEnvFor (dropNatKnownWorld W S_drop) S_drop F_ok e σ ↔ CleanEnvFor W S_drop F_ok e σ := by
    intro e σ
    simp only [cleanEnvFor_iff, avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl, hv]
  have hcb : ∀ b σ, CleanEnvForBody (dropNatKnownWorld W S_drop) S_drop F_ok b σ ↔ CleanEnvForBody W S_drop F_ok b σ := by
    intro b σ
    simp only [cleanEnvForBody_iff, avoids_world_eq (W₁ := dropNatKnownWorld W S_drop) (W₂ := W) rfl, hv]
  cases f <;> simp only [CleanInputs, hv, hh, hsp, hce, hcb, cleanTerm_dropNatKnown, stringKnownClean_dropNatKnown]

theorem cleanOutputs_dropNatKnown_iff (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (f : Form) :
    CleanOutputs (dropNatKnownWorld W S_drop) S_drop F_ok f ↔ CleanOutputs W S_drop F_ok f := by
  obtain ⟨hv, _, _, _⟩ := clean_dropNatKnown_iff W S_drop F_ok
  cases f <;> simp only [CleanOutputs, hv]

/-- Masked open checker frame `Δ₀` via `maskLocal W' S_drop F_ok` (`F_ok := fun _ => True`
for open inductive-block contexts; coincides with `Δ` when `NoLocals Δ`). -/
noncomputable def maskCtx (W' : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (Δ : Ctx) : Ctx :=
  { Δ with locals := fun lid => (Δ.locals lid).map (maskLocal W' S_drop F_ok) }

theorem localsSubClosed_maskCtx {W' : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {Δ : Ctx}
    (hty : ∀ lid l, Δ.locals lid = some l → F_ok l.index → CleanVal W' S_drop F_ok l.ty)
    (hval : ∀ lid l e, Δ.locals lid = some l → F_ok l.index → l.value = some e →
      CleanTerm W' S_drop F_ok e) :
    LocalsSubClosed W' S_drop F_ok (maskCtx W' S_drop F_ok Δ) Δ where
  depth_eq := rfl
  params_eq := rfl
  scope_eq := rfl
  unsafe_eq := rfl
  partial_eq := rfl
  context_eq := rfl
  index_closed lid l hl _ := by simp [maskCtx, hl]
  clean_ty := hty
  clean_val := hval

theorem localsSubClosed_noLocals {W' : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {Δ : Ctx}
    (hnl : NoLocals Δ) :
    LocalsSubClosed W' S_drop F_ok Δ Δ where
  depth_eq := rfl
  params_eq := rfl
  scope_eq := rfl
  unsafe_eq := rfl
  partial_eq := rfl
  context_eq := rfl
  index_closed lid l hl := by rw [hnl lid] at hl; cases hl
  clean_ty lid l hl := by rw [hnl lid] at hl; cases hl
  clean_val lid l _ hl := by rw [hnl lid] at hl; cases hl

/-! ### 2. Usage-Conditional `KnownClean` Strengthening (`derives_strengthen_cond`) -/

/-- Whether a `.Nat` literal occurs in a term DAG `e`. -/
inductive CTermHasNat (node : U32 → Option expr_ast.Node) : U32 → Prop where
  | nat {e k} : node e = some (.Nat k) → CTermHasNat node e
  | projRecv {e owner idx recv} : node e = some (.Proj owner idx recv) →
      CTermHasNat node recv → CTermHasNat node e
  | appL {e f a} : node e = some (.App f a) → CTermHasNat node f → CTermHasNat node e
  | appR {e f a} : node e = some (.App f a) → CTermHasNat node a → CTermHasNat node e
  | lamDom {e d b} : node e = some (.Lam d b) → CTermHasNat node d → CTermHasNat node e
  | lamBody {e d b} : node e = some (.Lam d b) → CTermHasNat node b → CTermHasNat node e
  | piDom {e d b} : node e = some (.Pi d b) → CTermHasNat node d → CTermHasNat node e
  | piBody {e d b} : node e = some (.Pi d b) → CTermHasNat node b → CTermHasNat node e
  | letTy {e t v b} : node e = some (.Let t v b) → CTermHasNat node t → CTermHasNat node e
  | letVal {e t v b} : node e = some (.Let t v b) → CTermHasNat node v → CTermHasNat node e
  | letBody {e t v b} : node e = some (.Let t v b) → CTermHasNat node b → CTermHasNat node e

/-- Whether an authorized native `Nat` operation occurs in a term DAG `e`. -/
def CTermHasAuthNatOp (W : World) (e : U32) : Prop :=
  ∃ c, CTermNames W.node e c ∧ W.natOp c ≠ none ∧ W.authorized c

/-- A term DAG is free of `.Nat` literals, `.Str` literals, and authorized native `Nat` ops. -/
def NoNatTerm (W : World) (e : U32) : Prop :=
  ¬ CTermHasNat W.node e ∧ ¬ CTermHasStr W.node e ∧ ¬ CTermHasAuthNatOp W e

/-- Combined cleanliness and `NoNatTerm` predicate. -/
def CleanNoNatTerm (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (e : U32) : Prop :=
  CleanTerm W S_drop F_ok e ∧ NoNatTerm W e

theorem CleanNoNatTerm.mono_free {W : World} {S_drop : U32 → Bool} {F₁ F₂ : Nat → Prop} {e : U32}
    (hsub : ∀ i, F₁ i → F₂ i) (h : CleanNoNatTerm W S_drop F₁ e) : CleanNoNatTerm W S_drop F₂ e :=
  ⟨h.1.mono_free hsub, h.2⟩

/-- The three `Nat` constructor/type builtin slots are kept whenever safe-declared in `W`. -/
def NatKnownClean (W : World) (S_drop : U32 → Bool) : Prop :=
  (∀ n, W.ReservedSafe W.known.nat n → S_drop n = false) ∧
  (∀ n, W.ReservedSafe W.known.nat_zero n → S_drop n = false) ∧
  (∀ n, W.ReservedSafe W.known.nat_succ n → S_drop n = false)

mutual
def NoNatHead (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) : CHead → Prop
  | .rigid _ ty => NoNatVal W S_drop F_ok ty
  | .loc _ idx ty val => F_ok idx ∧ NoNatVal W S_drop F_ok ty ∧
      (∀ e, val = some e → CleanNoNatTerm W S_drop F_ok e)
  | .const n _ _ => S_drop n = false ∧ (W.natOp n = none ∨ ¬ W.authorized n)
  | .proj owner _ recv => S_drop owner = false ∧ NoNatVal W S_drop F_ok recv
  | .stuck fn => NoNatVal W S_drop F_ok fn

def NoNatVal (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) : CVal → Prop
  | .neutral h args => NoNatHead W S_drop F_ok h ∧ NoNatSpine W S_drop F_ok args
  | .lam d σ b =>
      CleanNoNatTerm W S_drop F_ok d ∧ CleanNoNatTerm W S_drop F_ok b ∧
      NoNatEnvFor W S_drop F_ok d σ ∧ NoNatEnvForBody W S_drop F_ok b σ
  | .pi d σ b =>
      CleanNoNatTerm W S_drop F_ok d ∧ CleanNoNatTerm W S_drop F_ok b ∧
      NoNatEnvFor W S_drop F_ok d σ ∧ NoNatEnvForBody W S_drop F_ok b σ
  | .lamType d σ b =>
      NoNatVal W S_drop F_ok d ∧ CleanNoNatTerm W S_drop F_ok b ∧
      NoNatEnvForBody W S_drop F_ok b σ
  | .sort _ => True
  | .nat _ => NatKnownClean W S_drop
  | .str _ => False
  | .unused => True

def NoNatSpine (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) : List CVal → Prop
  | [] => True
  | a :: rest => NoNatVal W S_drop F_ok a ∧ NoNatSpine W S_drop F_ok rest

def NoNatCellsFor (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop)
    (P : Nat → Prop) : Nat → List (Option CVal) → Prop
  | _, [] => True
  | k, none :: cs => NoNatCellsFor W S_drop F_ok P (k + 1) cs
  | k, some a :: cs => (P k → NoNatVal W S_drop F_ok a) ∧ NoNatCellsFor W S_drop F_ok P (k + 1) cs

def NoNatEnvFor (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (e : U32) : CEnv → Prop
  | .mk _ cs => NoNatCellsFor W S_drop F_ok (fun i => ¬ Avoids W e i) 0 cs

def NoNatEnvForBody (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (b : U32) : CEnv → Prop
  | .mk _ cs => NoNatCellsFor W S_drop F_ok (fun i => ¬ Avoids W b (i + 1)) 0 cs
end

theorem noNatSpine_iff {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {xs : List CVal} :
    NoNatSpine W S_drop F_ok xs ↔ ∀ a ∈ xs, NoNatVal W S_drop F_ok a := by
  induction xs with
  | nil => simp [NoNatSpine]
  | cons a rest ih => simp [NoNatSpine, ih]

theorem noNatCellsFor_iff {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
    NoNatCellsFor W S_drop F_ok P k cs ↔
      ∀ i v, cs[i]? = some (some v) → P (k + i) → NoNatVal W S_drop F_ok v
  | k, [] => by simp [NoNatCellsFor]
  | k, none :: cs => by
    simp only [NoNatCellsFor, noNatCellsFor_iff]
    constructor
    · intro h i v hg hp
      cases i with
      | zero => simp at hg
      | succ i => exact h i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h i v hg hp
      exact h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
  | k, some a :: cs => by
    simp only [NoNatCellsFor, noNatCellsFor_iff]
    constructor
    · rintro ⟨ha, hcs⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hcs i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

theorem noNatEnvFor_iff {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e : U32} {σ : CEnv} :
    NoNatEnvFor W S_drop F_ok e σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W e i → NoNatVal W S_drop F_ok v := by
  cases σ with | mk s cs =>
  simp only [NoNatEnvFor, noNatCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

theorem noNatEnvForBody_iff {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {b : U32} {σ : CEnv} :
    NoNatEnvForBody W S_drop F_ok b σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W b (i + 1) → NoNatVal W S_drop F_ok v := by
  cases σ with | mk s cs =>
  simp only [NoNatEnvForBody, noNatCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

theorem noNatEnvFor_empty (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (e : U32) :
    NoNatEnvFor W S_drop F_ok e CEnv.empty := trivial

theorem noNatEnvFor_of_isRoot {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e : U32} {σ : CEnv} {ps : List U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    NoNatEnvFor W S_drop F_ok e σ := by
  cases σ with | mk s cs => have : cs = [] := h.1; subst this; trivial

theorem noNatEnvFor_bound {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e idx : U32} {σ : CEnv} {v : CVal}
    (h1 : W.node e = some (.Bound idx)) (h2 : σ.cell idx.val = some v)
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatVal W S_drop F_ok v :=
  (noNatEnvFor_iff.mp hσ) idx.val v h2 fun hav => by
    cases hav with
    | bound hb hne => rw [h1] at hb; cases hb; exact hne rfl
    | _ => simp_all

theorem noNatEnvFor_push {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {b : U32} {σ : CEnv} {a : CVal}
    (hσ : NoNatEnvForBody W S_drop F_ok b σ) (ha : NoNatVal W S_drop F_ok a) :
    NoNatEnvFor W S_drop F_ok b (σ.push a) :=
  noNatEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero => cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
    | succ i =>
      cases σ; simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (noNatEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

theorem noNatEnvFor_agree {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e : U32} {σ' σ : CEnv} (ha : Agree W e σ' σ) (hσ : NoNatEnvFor W S_drop F_ok e σ) :
    NoNatEnvFor W S_drop F_ok e σ' :=
  noNatEnvFor_iff.mpr fun i v hc hna => (noNatEnvFor_iff.mp hσ) i v ((ha.2 i hna).symm.trans hc) hna

theorem noNatEnvFor_agree_symm {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e : U32} {σ σ' : CEnv} (ha : Agree W e σ σ') (hσ : NoNatEnvFor W S_drop F_ok e σ) :
    NoNatEnvFor W S_drop F_ok e σ' :=
  noNatEnvFor_iff.mpr fun i v hc hna => (noNatEnvFor_iff.mp hσ) i v ((ha.2 i hna).trans hc) hna

theorem noNatEnvFor_appL {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e f a : U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok f σ :=
  noNatEnvFor_iff.mpr fun i v hc hna =>
    (noNatEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with | app hb hf _ => rw [h1] at hb; cases hb; exact hf | _ => simp_all)

theorem noNatEnvFor_appR {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e f a : U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok a σ :=
  noNatEnvFor_iff.mpr fun i v hc hna =>
    (noNatEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with | app hb _ ha => rw [h1] at hb; cases hb; exact ha | _ => simp_all)

theorem noNatEnvFor_lamDom {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e d b : U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok d σ :=
  noNatEnvFor_iff.mpr fun i v hc hna =>
    (noNatEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with | lam hb hd _ => rw [h1] at hb; cases hb; exact hd | _ => simp_all)

theorem noNatEnvFor_lamBody {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e d b : U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvForBody W S_drop F_ok b σ :=
  noNatEnvForBody_iff.mpr fun i v hc hna =>
    (noNatEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with | lam hb _ hbd => rw [h1] at hb; cases hb; exact hbd | _ => simp_all)

theorem noNatEnvFor_piDom {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e d b : U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok d σ :=
  noNatEnvFor_iff.mpr fun i v hc hna =>
    (noNatEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with | pi hb hd _ => rw [h1] at hb; cases hb; exact hd | _ => simp_all)

theorem noNatEnvFor_piBody {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e d b : U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvForBody W S_drop F_ok b σ :=
  noNatEnvForBody_iff.mpr fun i v hc hna =>
    (noNatEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with | pi hb _ hbd => rw [h1] at hb; cases hb; exact hbd | _ => simp_all)

theorem noNatEnvFor_letTy {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok t σ :=
  noNatEnvFor_iff.mpr fun i x hc hna =>
    (noNatEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with | letE hb ht _ _ => rw [h1] at hb; cases hb; exact ht | _ => simp_all)

theorem noNatEnvFor_letVal {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok v σ :=
  noNatEnvFor_iff.mpr fun i x hc hna =>
    (noNatEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with | letE hb _ hv _ => rw [h1] at hb; cases hb; exact hv | _ => simp_all)

theorem noNatEnvFor_letBody {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvForBody W S_drop F_ok b σ :=
  noNatEnvForBody_iff.mpr fun i x hc hna =>
    (noNatEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with | letE hb _ _ hbd => rw [h1] at hb; cases hb; exact hbd | _ => simp_all)

theorem noNatEnvFor_projRecv {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {e o idx s : U32} {σ : CEnv} (h1 : W.node e = some (.Proj o idx s))
    (hσ : NoNatEnvFor W S_drop F_ok e σ) : NoNatEnvFor W S_drop F_ok s σ :=
  noNatEnvFor_iff.mpr fun i x hc hna =>
    (noNatEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with | proj hb hs => rw [h1] at hb; cases hb; exact hs | _ => simp_all)

theorem noNatSpine_append {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {xs ys : List CVal} (hx : NoNatSpine W S_drop F_ok xs) (hy : NoNatSpine W S_drop F_ok ys) :
    NoNatSpine W S_drop F_ok (xs ++ ys) :=
  noNatSpine_iff.mpr fun a ha =>
    (List.mem_append.mp ha).elim (noNatSpine_iff.mp hx a) (noNatSpine_iff.mp hy a)

theorem noNatSpine_take {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} (hx : NoNatSpine W S_drop F_ok xs) (n : Nat) :
    NoNatSpine W S_drop F_ok (xs.take n) :=
  noNatSpine_iff.mpr fun a ha => noNatSpine_iff.mp hx a (List.mem_of_mem_take ha)

theorem noNatSpine_drop {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} (hx : NoNatSpine W S_drop F_ok xs) (n : Nat) :
    NoNatSpine W S_drop F_ok (xs.drop n) :=
  noNatSpine_iff.mpr fun a ha => noNatSpine_iff.mp hx a (List.mem_of_mem_drop ha)

theorem noNatSpine_getElem? {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} {i : Nat} {a : CVal} (hx : NoNatSpine W S_drop F_ok xs) (hg : xs[i]? = some a) :
    NoNatVal W S_drop F_ok a :=
  noNatSpine_iff.mp hx a (List.mem_of_getElem? hg)

theorem noNatSpine_append_left {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {xs ys : List CVal} (h : NoNatSpine W S_drop F_ok (xs ++ ys)) : NoNatSpine W S_drop F_ok xs :=
  noNatSpine_iff.mpr fun v hv => noNatSpine_iff.mp h v (List.mem_append_left ys hv)

theorem noNatSpine_append_single {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} {a : CVal} (h : NoNatSpine W S_drop F_ok (xs ++ [a])) : NoNatVal W S_drop F_ok a :=
  noNatSpine_iff.mp h a (List.mem_append_right xs (List.mem_singleton_self a))

theorem noNatVal_snocApp {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {v a : CVal} (hv : NoNatVal W S_drop F_ok v) (ha : NoNatVal W S_drop F_ok a) :
    NoNatVal W S_drop F_ok (v.snocApp a) := by
  cases v with
  | neutral h args => exact ⟨hv.1, noNatSpine_append hv.2 ⟨ha, trivial⟩⟩
  | _ => exact hv

theorem noNatTerm_appL {W : World} {e f a : U32} (h1 : W.node e = some (.App f a)) (h : NoNatTerm W e) :
    NoNatTerm W f :=
  ⟨fun ht => h.1 (.appL h1 ht), fun hs => h.2.1 (.appL h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .appL h1 hc, ho, ha⟩⟩

theorem noNatTerm_appR {W : World} {e f a : U32} (h1 : W.node e = some (.App f a)) (h : NoNatTerm W e) :
    NoNatTerm W a :=
  ⟨fun ht => h.1 (.appR h1 ht), fun hs => h.2.1 (.appR h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .appR h1 hc, ho, ha⟩⟩

theorem noNatTerm_lamDom {W : World} {e d b : U32} (h1 : W.node e = some (.Lam d b)) (h : NoNatTerm W e) :
    NoNatTerm W d :=
  ⟨fun ht => h.1 (.lamDom h1 ht), fun hs => h.2.1 (.lamDom h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .lamDom h1 hc, ho, ha⟩⟩

theorem noNatTerm_lamBody {W : World} {e d b : U32} (h1 : W.node e = some (.Lam d b)) (h : NoNatTerm W e) :
    NoNatTerm W b :=
  ⟨fun ht => h.1 (.lamBody h1 ht), fun hs => h.2.1 (.lamBody h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .lamBody h1 hc, ho, ha⟩⟩

theorem noNatTerm_piDom {W : World} {e d b : U32} (h1 : W.node e = some (.Pi d b)) (h : NoNatTerm W e) :
    NoNatTerm W d :=
  ⟨fun ht => h.1 (.piDom h1 ht), fun hs => h.2.1 (.piDom h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .piDom h1 hc, ho, ha⟩⟩

theorem noNatTerm_piBody {W : World} {e d b : U32} (h1 : W.node e = some (.Pi d b)) (h : NoNatTerm W e) :
    NoNatTerm W b :=
  ⟨fun ht => h.1 (.piBody h1 ht), fun hs => h.2.1 (.piBody h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .piBody h1 hc, ho, ha⟩⟩

theorem noNatTerm_letTy {W : World} {e t v b : U32} (h1 : W.node e = some (.Let t v b)) (h : NoNatTerm W e) :
    NoNatTerm W t :=
  ⟨fun ht => h.1 (.letTy h1 ht), fun hs => h.2.1 (.letTy h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .letTy h1 hc, ho, ha⟩⟩

theorem noNatTerm_letVal {W : World} {e t v b : U32} (h1 : W.node e = some (.Let t v b)) (h : NoNatTerm W e) :
    NoNatTerm W v :=
  ⟨fun ht => h.1 (.letVal h1 ht), fun hs => h.2.1 (.letVal h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .letVal h1 hc, ho, ha⟩⟩

theorem noNatTerm_letBody {W : World} {e t v b : U32} (h1 : W.node e = some (.Let t v b)) (h : NoNatTerm W e) :
    NoNatTerm W b :=
  ⟨fun ht => h.1 (.letBody h1 ht), fun hs => h.2.1 (.letBody h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .letBody h1 hc, ho, ha⟩⟩

theorem noNatTerm_projRecv {W : World} {e o i s : U32} (h1 : W.node e = some (.Proj o i s)) (h : NoNatTerm W e) :
    NoNatTerm W s :=
  ⟨fun ht => h.1 (.projRecv h1 ht), fun hs => h.2.1 (.projRecv h1 hs),
   fun ⟨c, hc, ho, ha⟩ => h.2.2 ⟨c, .projRecv h1 hc, ho, ha⟩⟩

theorem cleanNoNatTerm_appL {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e f a : U32}
    (h1 : W.node e = some (.App f a)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok f :=
  ⟨⟨fun c hc => h.1.1 c (.appL h1 hc), fun i hi => h.1.2.1 i (.appL h1 hi),
    fun hs => h.1.2.2 (.appL h1 hs)⟩, noNatTerm_appL h1 h.2⟩

theorem cleanNoNatTerm_appR {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e f a : U32}
    (h1 : W.node e = some (.App f a)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok a :=
  ⟨⟨fun c hc => h.1.1 c (.appR h1 hc), fun i hi => h.1.2.1 i (.appR h1 hi),
    fun hs => h.1.2.2 (.appR h1 hs)⟩, noNatTerm_appR h1 h.2⟩

theorem cleanNoNatTerm_lamDom {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e d b : U32}
    (h1 : W.node e = some (.Lam d b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok d :=
  ⟨⟨fun c hc => h.1.1 c (.lamDom h1 hc), fun i hi => h.1.2.1 i (.lamDom h1 hi),
    fun hs => h.1.2.2 (.lamDom h1 hs)⟩, noNatTerm_lamDom h1 h.2⟩

theorem cleanNoNatTerm_lamBody {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e d b : U32}
    (h1 : W.node e = some (.Lam d b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok b :=
  ⟨⟨fun c hc => h.1.1 c (.lamBody h1 hc), fun i hi => h.1.2.1 i (.lamBody h1 hi),
    fun hs => h.1.2.2 (.lamBody h1 hs)⟩, noNatTerm_lamBody h1 h.2⟩

theorem cleanNoNatTerm_piDom {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e d b : U32}
    (h1 : W.node e = some (.Pi d b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok d :=
  ⟨⟨fun c hc => h.1.1 c (.piDom h1 hc), fun i hi => h.1.2.1 i (.piDom h1 hi),
    fun hs => h.1.2.2 (.piDom h1 hs)⟩, noNatTerm_piDom h1 h.2⟩

theorem cleanNoNatTerm_piBody {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e d b : U32}
    (h1 : W.node e = some (.Pi d b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok b :=
  ⟨⟨fun c hc => h.1.1 c (.piBody h1 hc), fun i hi => h.1.2.1 i (.piBody h1 hi),
    fun hs => h.1.2.2 (.piBody h1 hs)⟩, noNatTerm_piBody h1 h.2⟩

theorem cleanNoNatTerm_letTy {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e t v b : U32}
    (h1 : W.node e = some (.Let t v b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok t :=
  ⟨⟨fun c hc => h.1.1 c (.letTy h1 hc), fun i hi => h.1.2.1 i (.letTy h1 hi),
    fun hs => h.1.2.2 (.letTy h1 hs)⟩, noNatTerm_letTy h1 h.2⟩

theorem cleanNoNatTerm_letVal {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e t v b : U32}
    (h1 : W.node e = some (.Let t v b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok v :=
  ⟨⟨fun c hc => h.1.1 c (.letVal h1 hc), fun i hi => h.1.2.1 i (.letVal h1 hi),
    fun hs => h.1.2.2 (.letVal h1 hs)⟩, noNatTerm_letVal h1 h.2⟩

theorem cleanNoNatTerm_letBody {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e t v b : U32}
    (h1 : W.node e = some (.Let t v b)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok b :=
  ⟨⟨fun c hc => h.1.1 c (.letBody h1 hc), fun i hi => h.1.2.1 i (.letBody h1 hi),
    fun hs => h.1.2.2 (.letBody h1 hs)⟩, noNatTerm_letBody h1 h.2⟩

theorem cleanNoNatTerm_projRecv {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e o i s : U32}
    (h1 : W.node e = some (.Proj o i s)) (h : CleanNoNatTerm W S_drop F_ok e) :
    CleanNoNatTerm W S_drop F_ok s :=
  ⟨⟨fun c hc => h.1.1 c (.projRecv h1 hc), fun j hj => h.1.2.1 j (.projRecv h1 hj),
    fun hs => h.1.2.2 (.projRecv h1 hs)⟩, noNatTerm_projRecv h1 h.2⟩

/-- Input-side `NoNat` predicate on `Form`. -/
def NoNatInputs (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) : Form → Prop
  | .eval σ e _ => NoNatEnvFor W S_drop F_ok e σ ∧ CleanNoNatTerm W S_drop F_ok e
  | .apply f a _ => NoNatVal W S_drop F_ok f ∧ NoNatVal W S_drop F_ok a
  | .applySpine f args _ => NoNatVal W S_drop F_ok f ∧ NoNatSpine W S_drop F_ok args
  | .project s n _ _ => NoNatVal W S_drop F_ok s ∧ S_drop n = false
  | .strList .. => False
  | .strCtor .. => False
  | .stringType .. => False
  | .asNat v _ => NoNatVal W S_drop F_ok v
  | .whnf v _ => NoNatVal W S_drop F_ok v
  | .step v _ => NoNatVal W S_drop F_ok v
  | .iotaK _ induct _ m _ => S_drop induct = false ∧ NoNatVal W S_drop F_ok m
  | .iotaEta induct m _ => S_drop induct = false ∧ NoNatVal W S_drop F_ok m
  | .iotaLit m _ => NoNatVal W S_drop F_ok m
  | .iotaCheck _ _ n _ pre m => S_drop n = false ∧ NoNatSpine W S_drop F_ok pre ∧ NoNatVal W S_drop F_ok m
  | .quotCheck n _ pre m => S_drop n = false ∧ NoNatSpine W S_drop F_ok pre ∧ NoNatVal W S_drop F_ok m
  | .kCtor induct _ m _ => S_drop induct = false ∧ NoNatVal W S_drop F_ok m
  | .structEta induct m _ => S_drop induct = false ∧ NoNatVal W S_drop F_ok m
  | .etaProp ty induct _ targs _ => NoNatVal W S_drop F_ok ty ∧ S_drop induct = false ∧ NoNatSpine W S_drop F_ok targs
  | .etaFields m induct _ _ acc _ => NoNatVal W S_drop F_ok m ∧ S_drop induct = false ∧ NoNatVal W S_drop F_ok acc
  | .proofOnly induct _ targs => S_drop induct = false ∧ NoNatSpine W S_drop F_ok targs
  | .fieldsProofs T => NoNatVal W S_drop F_ok T
  | .instMany T args _ => NoNatVal W S_drop F_ok T ∧ NoNatSpine W S_drop F_ok args
  | .majorPremise n _ pre _ => S_drop n = false ∧ NoNatSpine W S_drop F_ok pre
  | .sameFamily a e => NoNatVal W S_drop F_ok a ∧ NoNatVal W S_drop F_ok e
  | .convArgs xs ys => NoNatSpine W S_drop F_ok xs ∧ NoNatSpine W S_drop F_ok ys
  | .conv x y => NoNatVal W S_drop F_ok x ∧ NoNatVal W S_drop F_ok y
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      CleanNoNatTerm W S_drop F_ok d₁ ∧ NoNatEnvFor W S_drop F_ok d₁ σ₁ ∧
      CleanNoNatTerm W S_drop F_ok b₁ ∧ NoNatEnvForBody W S_drop F_ok b₁ σ₁ ∧
      CleanNoNatTerm W S_drop F_ok d₂ ∧ NoNatEnvFor W S_drop F_ok d₂ σ₂ ∧
      CleanNoNatTerm W S_drop F_ok b₂ ∧ NoNatEnvForBody W S_drop F_ok b₂ σ₂ ∧
      NoNatVal W S_drop F_ok dx
  | .cong x y => NoNatVal W S_drop F_ok x ∧ NoNatVal W S_drop F_ok y
  | .congBody x y => NoNatVal W S_drop F_ok x ∧ NoNatVal W S_drop F_ok y
  | .congArgs xs ys => NoNatSpine W S_drop F_ok xs ∧ NoNatSpine W S_drop F_ok ys
  | .spines h xs ys => NoNatHead W S_drop F_ok h ∧ NoNatSpine W S_drop F_ok xs ∧ NoNatSpine W S_drop F_ok ys
  | .sigArg n _ => S_drop n = false
  | .teleArg T _ _ => NoNatVal W S_drop F_ok T
  | .etaConv x y => NoNatVal W S_drop F_ok x ∧ NoNatVal W S_drop F_ok y
  | .etaConvFields x induct _ args => NoNatVal W S_drop F_ok x ∧ S_drop induct = false ∧ NoNatSpine W S_drop F_ok args
  | .dom v _ => NoNatVal W S_drop F_ok v
  | .constType n _ _ => S_drop n = false
  | .headTy _ h _ => NoNatHead W S_drop F_ok h
  | .infer _ σ e _ => NoNatEnvFor W S_drop F_ok e σ ∧ CleanNoNatTerm W S_drop F_ok e
  | .vtype _ v _ => NoNatVal W S_drop F_ok v
  | .inst p a _ => NoNatVal W S_drop F_ok p ∧ NoNatVal W S_drop F_ok a
  | .spine _ k T args _ => NoNatVal W S_drop F_ok k ∧ NoNatVal W S_drop F_ok T ∧ NoNatSpine W S_drop F_ok args
  | .level T _ => NoNatVal W S_drop F_ok T
  | .isProp T _ => NoNatVal W S_drop F_ok T
  | .propGuard _ D => NoNatVal W S_drop F_ok D
  | .projProp _ st _ => NoNatVal W S_drop F_ok st
  | .projType _ s st n _ _ => NoNatVal W S_drop F_ok s ∧ NoNatVal W S_drop F_ok st ∧ S_drop n = false
  | .projFields s n _ _ _ T _ => NoNatVal W S_drop F_ok s ∧ S_drop n = false ∧ NoNatVal W S_drop F_ok T
  | .checkValue _ σ v t =>
      NoNatEnvFor W S_drop F_ok v σ ∧ CleanNoNatTerm W S_drop F_ok v ∧
      NoNatEnvFor W S_drop F_ok t σ ∧ CleanNoNatTerm W S_drop F_ok t

/-- Output-side `NoNat` predicate on `Form`. -/
def NoNatOutputs (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) : Form → Prop
  | .eval _ _ v => NoNatVal W S_drop F_ok v
  | .apply _ _ r => NoNatVal W S_drop F_ok r
  | .applySpine _ _ r => NoNatVal W S_drop F_ok r
  | .project _ _ _ r => NoNatVal W S_drop F_ok r
  | .strList _ _ r => NoNatVal W S_drop F_ok r
  | .strCtor _ r => NoNatVal W S_drop F_ok r
  | .stringType _ _ τ => NoNatVal W S_drop F_ok τ
  | .asNat _ _ => ∀ z, W.ReservedSafe W.known.nat_zero z → S_drop z = false
  | .whnf _ r => NoNatVal W S_drop F_ok r
  | .step _ r => NoNatVal W S_drop F_ok r
  | .iotaK _ _ _ _ m' => NoNatVal W S_drop F_ok m'
  | .iotaEta _ _ m' => NoNatVal W S_drop F_ok m'
  | .iotaLit _ m' => NoNatVal W S_drop F_ok m'
  | .kCtor _ _ _ k => NoNatVal W S_drop F_ok k
  | .structEta _ _ r => NoNatVal W S_drop F_ok r
  | .etaFields _ _ _ _ _ r => NoNatVal W S_drop F_ok r
  | .instMany _ _ R => NoNatVal W S_drop F_ok R
  | .majorPremise _ _ _ D => NoNatVal W S_drop F_ok D
  | .dom _ D => NoNatVal W S_drop F_ok D
  | .constType _ _ T => NoNatVal W S_drop F_ok T
  | .headTy _ _ τ => NoNatVal W S_drop F_ok τ
  | .infer _ _ _ τ => NoNatVal W S_drop F_ok τ
  | .vtype _ _ τ => NoNatVal W S_drop F_ok τ
  | .inst _ _ τ => NoNatVal W S_drop F_ok τ
  | .spine _ _ _ _ τ => NoNatVal W S_drop F_ok τ
  | .projType _ _ _ _ _ τ => NoNatVal W S_drop F_ok τ
  | .projFields _ _ _ _ _ _ R => NoNatVal W S_drop F_ok R
  | _ => True

/-- Every clean row (`S_drop n = false`) of `W` is closed under `CRowEdge` and satisfies
`CleanNoNatTerm` on its type, safe definition body, and recursor rule RHSes, and no clean row
is an authorized native `Nat` op. -/
def CleanNoNatWorld (W : World) (S_drop : U32 → Bool) : Prop :=
  (∀ n d m, W.decl n = some d → S_drop n = false → CRowEdge W n m → S_drop m = false) ∧
  (∀ n d, W.decl n = some d → S_drop n = false → CleanNoNatTerm W S_drop (fun _ => False) d.ty) ∧
  (∀ n d val hints, W.decl n = some d → S_drop n = false → d.Safe →
    d.kind = .Definition val hints → CleanNoNatTerm W S_drop (fun _ => False) val) ∧
  (∀ n d np ni nm nmin rules k ind r, W.decl n = some d → S_drop n = false →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
    CleanNoNatTerm W S_drop (fun _ => False) r.rhs) ∧
  (∀ n, S_drop n = false → W.natOp n = none ∨ ¬ W.authorized n)

/-- Every allowed local in `Δ` satisfies `NoNatVal` on its type and `CleanNoNatTerm` on its value. -/
def NoNatLocals (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) (Δ : Ctx) : Prop :=
  ∀ lid l, Δ.locals lid = some l → F_ok l.index →
    NoNatVal W S_drop F_ok l.ty ∧ (∀ e, l.value = some e → CleanNoNatTerm W S_drop F_ok e)

theorem noNatLocals_rescope {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {Δ : Ctx}
    (h : NoNatLocals W S_drop F_ok Δ) (ps : List U32) (sc : Nat) (u pa : Bool) :
    NoNatLocals W S_drop F_ok (Δ.rescope ps sc u pa) := h

theorem tagRel_noNat_iff {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    {k : TagKind} {x y : k.Code} (ht : TagRel W.ClassFits k x y) :
    match k, x, y with
    | .val, x, y => NoNatVal W S_drop F_ok x ↔ NoNatVal W S_drop F_ok y
    | .head, x, y => NoNatHead W S_drop F_ok x ↔ NoNatHead W S_drop F_ok y
    | .spine, x, y => NoNatSpine W S_drop F_ok x ↔ NoNatSpine W S_drop F_ok y
    | .env, x, y => ∀ P k, NoNatCellsFor W S_drop F_ok P k x.cells ↔ NoNatCellsFor W S_drop F_ok P k y.cells
    | .cells, x, y => ∀ P k, NoNatCellsFor W S_drop F_ok P k x ↔ NoNatCellsFor W S_drop F_ok P k y := by
  induction ht with
  | neutral _ _ ih1 ih2 => exact and_congr ih1 ih2
  | lam _ ih =>
    rename_i _ _ σ σ'; cases σ; cases σ'
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr (ih _ 0) (ih _ 0)
  | pi _ ih =>
    rename_i _ _ σ σ'; cases σ; cases σ'
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr (ih _ 0) (ih _ 0)
  | @lamType d d' σ σ' body _ _ ih1 ih2 =>
    cases σ; cases σ'
    exact and_congr ih1 (and_congr_right fun _ => ih2 _ 0)
  | sort => exact Iff.rfl
  | nat => exact Iff.rfl
  | str => exact Iff.rfl
  | unused => exact Iff.rfl
  | rigid _ ih => exact ih
  | loc _ ih => exact and_congr_right fun _ => and_congr_left fun _ => ih
  | const _ _ => exact Iff.rfl
  | proj _ ih => exact and_congr_right fun _ => ih
  | stuck _ ih => exact ih
  | nil => exact Iff.rfl
  | cons _ _ ih1 ih2 => exact and_congr ih1 ih2
  | env _ ih => exact ih
  | cellsNil => intro _ _; exact Iff.rfl
  | none _ ih => intro P k; exact ih P (k + 1)
  | some _ _ ih1 ih2 => intro P k; exact and_congr (imp_congr_right fun _ => ih1) (ih2 P (k + 1))

mutual
private theorem noNatVal_maskVal_aux (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ v : CVal, NoNatVal W S_drop F_ok v → NoNatVal W S_drop F_ok (maskVal W S_drop F_ok v)
  | .neutral hd args, h => ⟨noNatHead_maskHead_aux W S_drop F_ok hd h.1,
      noNatSpine_maskSpine_aux W S_drop F_ok args h.2⟩
  | .lam _ (.mk _ cs) _, h => ⟨h.1, h.2.1,
      noNatCells_maskCells_aux W S_drop F_ok _ 0 cs h.2.2.1,
      noNatCells_maskCells_aux W S_drop F_ok _ 0 cs h.2.2.2⟩
  | .pi _ (.mk _ cs) _, h => ⟨h.1, h.2.1,
      noNatCells_maskCells_aux W S_drop F_ok _ 0 cs h.2.2.1,
      noNatCells_maskCells_aux W S_drop F_ok _ 0 cs h.2.2.2⟩
  | .lamType d (.mk _ cs) _, h => ⟨noNatVal_maskVal_aux W S_drop F_ok d h.1, h.2.1,
      noNatCells_maskCells_aux W S_drop F_ok _ 0 cs h.2.2⟩
  | .sort _, _ => trivial
  | .nat _, h => h
  | .str _, h => h
  | .unused, _ => trivial

private theorem noNatHead_maskHead_aux (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ hd : CHead, NoNatHead W S_drop F_ok hd → NoNatHead W S_drop F_ok (maskHead W S_drop F_ok hd)
  | .rigid _ ty, h => noNatVal_maskVal_aux W S_drop F_ok ty h
  | .loc _ _ ty _, h => ⟨h.1, noNatVal_maskVal_aux W S_drop F_ok ty h.2.1, h.2.2⟩
  | .const _ _ _, h => h
  | .proj _ _ recv, h => ⟨h.1, noNatVal_maskVal_aux W S_drop F_ok recv h.2⟩
  | .stuck fn, h => noNatVal_maskVal_aux W S_drop F_ok fn h

private theorem noNatSpine_maskSpine_aux (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop) :
    ∀ sp : List CVal, NoNatSpine W S_drop F_ok sp → NoNatSpine W S_drop F_ok (maskSpine W S_drop F_ok sp)
  | [], _ => trivial
  | a :: rest, h => ⟨noNatVal_maskVal_aux W S_drop F_ok a h.1,
      noNatSpine_maskSpine_aux W S_drop F_ok rest h.2⟩

private theorem noNatCells_maskCells_aux (W : World) (S_drop : U32 → Bool) (F_ok : Nat → Prop)
    (P : Nat → Prop) : ∀ (k : Nat) (cs : List (Option CVal)),
    NoNatCellsFor W S_drop F_ok P k cs → NoNatCellsFor W S_drop F_ok P k (maskCells W S_drop F_ok cs)
  | _, [], _ => trivial
  | k, none :: rest, h => noNatCells_maskCells_aux W S_drop F_ok P (k + 1) rest h
  | k, some a :: rest, h => by
    simp only [maskCells]
    split
    · exact ⟨fun hp => noNatVal_maskVal_aux W S_drop F_ok a (h.1 hp),
        noNatCells_maskCells_aux W S_drop F_ok P (k + 1) rest h.2⟩
    · exact noNatCells_maskCells_aux W S_drop F_ok P (k + 1) rest h.2
end

theorem noNatVal_maskVal {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} :
    (∀ v, NoNatVal W S_drop F_ok v → NoNatVal W S_drop F_ok (maskVal W S_drop F_ok v)) ∧
    (∀ h, NoNatHead W S_drop F_ok h → NoNatHead W S_drop F_ok (maskHead W S_drop F_ok h)) ∧
    (∀ sp, NoNatSpine W S_drop F_ok sp → NoNatSpine W S_drop F_ok (maskSpine W S_drop F_ok sp)) ∧
    (∀ P k cs, NoNatCellsFor W S_drop F_ok P k cs →
      NoNatCellsFor W S_drop F_ok P k (maskCells W S_drop F_ok cs)) :=
  ⟨noNatVal_maskVal_aux W S_drop F_ok, noNatHead_maskHead_aux W S_drop F_ok,
   noNatSpine_maskSpine_aux W S_drop F_ok, noNatCells_maskCells_aux W S_drop F_ok⟩

theorem noNatInputs_maskForm {W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop} {f : Form}
    (h : NoNatInputs W S_drop F_ok f) : NoNatInputs W S_drop F_ok (maskForm W S_drop F_ok f) := by
  obtain ⟨hv, hh, hsp, hcs⟩ := noNatVal_maskVal (W := W) (S_drop := S_drop) (F_ok := F_ok)
  have hce : ∀ e σ, NoNatEnvFor W S_drop F_ok e σ → NoNatEnvFor W S_drop F_ok e (maskEnv W S_drop F_ok σ) := by
    intro e σ hσ; cases σ; exact hcs _ 0 _ hσ
  have hcb : ∀ b σ, NoNatEnvForBody W S_drop F_ok b σ → NoNatEnvForBody W S_drop F_ok b (maskEnv W S_drop F_ok σ) := by
    intro b σ hσ; cases σ; exact hcs _ 0 _ hσ
  cases f with
  | eval σ e _ => exact ⟨hce e σ h.1, h.2⟩
  | apply f a _ => exact ⟨hv f h.1, hv a h.2⟩
  | applySpine f args _ => exact ⟨hv f h.1, hsp args h.2⟩
  | project s n _ _ => exact ⟨hv s h.1, h.2⟩
  | strList _ _ _ => exact h
  | strCtor _ _ => exact h
  | stringType _ _ _ => exact h
  | asNat v _ => exact hv v h
  | whnf v _ => exact hv v h
  | step v _ => exact hv v h
  | iotaK _ _ _ m _ => exact ⟨h.1, hv m h.2⟩
  | iotaEta _ m _ => exact ⟨h.1, hv m h.2⟩
  | iotaLit m _ => exact hv m h
  | iotaCheck _ _ _ _ pre m => exact ⟨h.1, hsp pre h.2.1, hv m h.2.2⟩
  | quotCheck _ _ pre m => exact ⟨h.1, hsp pre h.2.1, hv m h.2.2⟩
  | kCtor _ _ m _ => exact ⟨h.1, hv m h.2⟩
  | structEta _ m _ => exact ⟨h.1, hv m h.2⟩
  | etaProp ty _ _ targs _ => exact ⟨hv ty h.1, h.2.1, hsp targs h.2.2⟩
  | etaFields m _ _ _ acc _ => exact ⟨hv m h.1, h.2.1, hv acc h.2.2⟩
  | proofOnly _ _ targs => exact ⟨h.1, hsp targs h.2⟩
  | fieldsProofs T => exact hv T h
  | instMany T args _ => exact ⟨hv T h.1, hsp args h.2⟩
  | majorPremise _ _ pre _ => exact ⟨h.1, hsp pre h.2⟩
  | sameFamily a e => exact ⟨hv a h.1, hv e h.2⟩
  | convArgs xs ys => exact ⟨hsp xs h.1, hsp ys h.2⟩
  | conv x y => exact ⟨hv x h.1, hv y h.2⟩
  | bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
    exact ⟨h.1, hce d₁ σ₁ h.2.1, h.2.2.1, hcb b₁ σ₁ h.2.2.2.1,
      h.2.2.2.2.1, hce d₂ σ₂ h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hcb b₂ σ₂ h.2.2.2.2.2.2.2.1,
      hv dx h.2.2.2.2.2.2.2.2⟩
  | cong x y => exact ⟨hv x h.1, hv y h.2⟩
  | congBody x y => exact ⟨hv x h.1, hv y h.2⟩
  | congArgs xs ys => exact ⟨hsp xs h.1, hsp ys h.2⟩
  | spines hd xs ys => exact ⟨hh hd h.1, hsp xs h.2.1, hsp ys h.2.2⟩
  | sigArg _ _ => exact h
  | teleArg T _ _ => exact hv T h
  | etaConv x y => exact ⟨hv x h.1, hv y h.2⟩
  | etaConvFields x _ _ args => exact ⟨hv x h.1, h.2.1, hsp args h.2.2⟩
  | dom v _ => exact hv v h
  | constType _ _ _ => exact h
  | headTy _ hd _ => exact hh hd h
  | infer _ σ e _ => exact ⟨hce e σ h.1, h.2⟩
  | vtype _ v _ => exact hv v h
  | inst p a _ => exact ⟨hv p h.1, hv a h.2⟩
  | spine _ k T args _ => exact ⟨hv k h.1, hv T h.2.1, hsp args h.2.2⟩
  | level T _ => exact hv T h
  | isProp T _ => exact hv T h
  | propGuard _ D => exact hv D h
  | projProp _ st _ => exact hv st h
  | projType _ s st _ _ _ => exact ⟨hv s h.1, hv st h.2.1, h.2.2⟩
  | projFields s _ _ _ _ T _ => exact ⟨hv s h.1, h.2.1, hv T h.2.2⟩
  | checkValue _ σ v t => exact ⟨hce v σ h.1, h.2.1, hce t σ h.2.2.1, h.2.2.2⟩

private theorem swap_known_pi_avoids {W₁ W₂ : World} (hNode : W₁.node = W₂.node) (v : CVal)
    (h : PiAvoids W₁ v) : PiAvoids W₂ v := by
  cases v <;> simp [PiAvoids] at h ⊢ <;> exact (avoids_world_eq hNode).mp h

private theorem swap_known_same_head {W₁ W₂ : World} (hcf : W₁.ClassFits = W₂.ClassFits)
    (x y : CHead) (h : SameHead W₁ x y) : SameHead W₂ x y := by
  cases x <;> cases y <;> simp only [SameHead, hcf] at h ⊢ <;> exact h

private theorem swap_known_same_closure {W₁ W₂ : World} (hNode : W₁.node = W₂.node)
    (x y : CVal) (h : SameClosure W₁ x y) : SameClosure W₂ x y := by
  cases x <;> cases y <;> simp only [SameClosure] at h ⊢
  all_goals exact ⟨h.1, h.2.1, fun i hna => h.2.2.1 i (fun hv => hna ((avoids_world_eq hNode).mp hv)),
    fun i hna => h.2.2.2.1 i (fun hv => hna ((avoids_world_eq hNode).mp hv)), h.2.2.2.2⟩

private theorem natZeroV_swap {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hZ : ∀ n, S_drop n = false → W₁.known.nat_zero = some n → W₂.known.nat_zero = some n)
    {v : CVal} (hv : NoNatVal W₁ S_drop F_ok v) (hnv : NatZeroV W₁ v) : NatZeroV W₂ v := by
  cases v with
  | nat k => cases k <;> exact hnv
  | neutral hd args =>
    cases hd with
    | const z _ cls =>
      cases cls with
      | Constructor =>
        cases args with
        | nil => exact hZ z hv.1.1 hnv
        | cons _ _ => exact hnv
      | _ => exact hnv
    | _ => exact hnv
  | _ => exact hnv

private theorem natPredV_swap {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hS : ∀ n, S_drop n = false → W₁.known.nat_succ = some n → W₂.known.nat_succ = some n)
    {v pv : CVal} (hv : NoNatVal W₁ S_drop F_ok v) (hnv : NatPredV W₁ v pv) :
    NatPredV W₂ v pv ∧ NoNatVal W₁ S_drop F_ok pv := by
  cases v with
  | nat k =>
    cases k with
    | zero => cases hnv
    | succ k => subst hnv; exact ⟨rfl, hv⟩
  | neutral hd args =>
    cases hd with
    | const s _ cls =>
      cases cls with
      | Constructor =>
        cases args with
        | nil => cases hnv
        | cons a rest =>
          cases rest with
          | nil => rcases hnv with ⟨hks, rfl⟩; exact ⟨⟨hS s hv.1.1 hks, rfl⟩, hv.2.1⟩
          | cons _ _ => cases hnv
      | _ => cases hnv
    | _ => cases hnv
  | _ => cases hnv

/-- **Symmetric `Nat`/`Bool` known-slot transfer:**
when two worlds `W₁` and `W₂` agree on everything except possibly the five `Nat`/`Bool` slots of
`known` on dropped names (`S_drop n = true`), any `Derives W₁ Δ f` over a `CleanNoNatWorld` and
`NoNatInputs` preserves `NoNatOutputs` and transfers verbatim to `Derives W₂ Δ f`. -/
theorem derives_swap_nat_known
    {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hNode : W₁.node = W₂.node) (hSrc : W₁.srcLevel = W₂.srcLevel)
    (hLvl : W₁.level = W₂.level) (hDecl : W₁.decl = W₂.decl)
    (hKnownClean : ∀ n, S_drop n = false →
      (W₁.known.nat = some n → W₂.known.nat = some n) ∧
      (W₁.known.nat_zero = some n → W₂.known.nat_zero = some n) ∧
      (W₁.known.nat_succ = some n → W₂.known.nat_succ = some n))
    (hW : CleanNoNatWorld W₁ S_drop)
    {Δ : Ctx} {f : Form} (h : Derives W₁ Δ f)
    (hLoc : NoNatLocals W₁ S_drop F_ok Δ)
    (hin : NoNatInputs W₁ S_drop F_ok f) :
    NoNatOutputs W₁ S_drop F_ok f ∧ Derives W₂ Δ f := by
  have hcls : W₁.cls = W₂.cls := by funext n; simp [World.cls, hDecl]
  have hcf : W₁.ClassFits = W₂.ClassFits := by funext n c; simp [World.ClassFits, hcls]
  have hci : W₁.ClassIs = W₂.ClassIs := by funext n c; simp [World.ClassIs, hcls]
  have hargs : W₁.args = W₂.args := by funext us; simp [World.args, hLvl]
  have hav : ∀ e i, Avoids W₁ e i ↔ Avoids W₂ e i := fun _ _ => avoids_world_eq hNode
  have hagr : ∀ e σ₁ σ₂, Agree W₁ e σ₁ σ₂ → Agree W₂ e σ₁ σ₂ := fun e _ _ ha =>
    ⟨ha.1, fun i hna => ha.2 i (fun h' => hna ((hav e i).mp h'))⟩
  have hpa := swap_known_pi_avoids hNode
  have hsh := swap_known_same_head hcf
  have hsc := swap_known_same_closure hNode
  have hnz : ∀ n, NeverZeroOwner W₁ n → NeverZeroOwner W₂ n := fun n h => by
    rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, u, hd, hk, hl, hp⟩
    exact ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, u, hDecl ▸ hd, hk, hLvl ▸ hl, hp⟩
  have hnrs : ∀ n, NonrecStructure W₁ n → NonrecStructure W₂ n := fun n h => by
    rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, hd, hk, hl⟩
    exact ⟨d, a1, a2, a3, a4, a5, a6, a7, hDecl ▸ hd, hk, hl⟩
  have hpos : ∀ n b, ProjectionOwnerSort W₁ n b → ProjectionOwnerSort W₂ n b := fun n b h => by
    rcases h with ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, u, hd, hk, hl, hp⟩
    exact ⟨d, a1, a2, a3, a4, a5, a6, a7, a8, a9, u, hDecl ▸ hd, hk, hLvl ▸ hl, hp⟩
  have hluo : ∀ l ps, W₁.LevelUsesOnly l ps → W₂.LevelUsesOnly l ps := by
    intro l ps hlu; induction hlu with
    | zero h1 => exact .zero (hSrc ▸ h1)
    | param h1 h2 => exact .param (hSrc ▸ h1) h2
    | succ h1 _ ih => exact .succ (hSrc ▸ h1) ih
    | max h1 _ _ ih1 ih2 => exact .max (hSrc ▸ h1) ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax (hSrc ▸ h1) ih1 ih2
  have habs : ∀ n k, AbsentArg W₁ n k → AbsentArg W₂ n k := fun n k h => by
    rcases h with ⟨d, val, hints, k', body, t, dom, rest, hd, hdk, hs, hl, hlt, ha1, hp, hnt, ha2⟩
    exact ⟨d, val, hints, k', body, t, dom, rest, hDecl ▸ hd, hdk, hs,
      (lamsTo_world_eq hNode).mp hl, hlt, (hav _ _).mp ha1,
      (pisTo_world_eq hNode).mp hp, hNode ▸ hnt, (hav _ _).mp ha2⟩
  have hnm : ∀ n us v, S_drop n = false → W₁.Named n us v →
      W₂.Named n us v ∧ NoNatVal W₁ S_drop F_ok v := by
    rintro n us v hfn ⟨c, hfit, rfl⟩
    exact ⟨⟨c, hcf ▸ hfit, rfl⟩, ⟨⟨hfn, hW.2.2.2.2 n hfn⟩, trivial⟩⟩
  induction h with
  | bound h1 h2 => exact ⟨noNatEnvFor_bound h1 h2 hin.1, .bound (hNode ▸ h1) h2⟩
  | free h1 h2 h3 =>
    have hfok : F_ok _ := hin.2.1.2.1 _ (.free h1)
    have hl := hLoc _ _ h2 (h3 ▸ hfok)
    exact ⟨⟨⟨h3 ▸ hfok, hl.1, hl.2⟩, trivial⟩, .free (hNode ▸ h1) h2 h3⟩
  | sort h1 h2 h3 => exact ⟨by subst h3; trivial, .sort (hNode ▸ h1) (hLvl ▸ h2) h3⟩
  | const h1 h2 h3 h4 =>
    have hfn : S_drop _ = false := hin.2.1.1 _ (.const h1)
    exact ⟨by subst h4; exact ⟨⟨hfn, hW.2.2.2.2 _ hfn⟩, trivial⟩,
      .const (hNode ▸ h1) (hargs ▸ h2) (hcf ▸ h3) h4⟩
  | nat h1 => exact False.elim (hin.2.2.1 (.nat h1))
  | str h1 => exact False.elim (hin.2.2.2.1 (.str h1))
  | lam h1 h2 h3 =>
    have hσ' := noNatEnvFor_agree_symm h2 hin.1
    exact ⟨⟨cleanNoNatTerm_lamDom h1 hin.2, cleanNoNatTerm_lamBody h1 hin.2,
        noNatEnvFor_lamDom h1 hσ', noNatEnvFor_lamBody h1 hσ'⟩,
      .lam (hNode ▸ h1) (hagr _ _ _ h2) h3⟩
  | pi h1 h2 h3 =>
    have hσ' := noNatEnvFor_agree_symm h2 hin.1
    exact ⟨⟨cleanNoNatTerm_piDom h1 hin.2, cleanNoNatTerm_piBody h1 hin.2,
        noNatEnvFor_piDom h1 hσ', noNatEnvFor_piBody h1 hσ'⟩,
      .pi (hNode ▸ h1) (hagr _ _ _ h2) h3⟩
  | app h1 _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cF, dF⟩ := ih1 hLoc ⟨noNatEnvFor_appL h1 hin.1, cleanNoNatTerm_appL h1 hin.2⟩
    obtain ⟨cA, dA⟩ := ih2 hLoc ⟨noNatEnvFor_appR h1 hin.1, cleanNoNatTerm_appR h1 hin.2⟩
    obtain ⟨cR, dR⟩ := ih3 hLoc ⟨cF, cA⟩
    exact ⟨cR, .app (hNode ▸ h1) dF dA dR⟩
  | letE h1 _ _ ih1 ih2 =>
    obtain ⟨cx, dx⟩ := ih1 hLoc ⟨noNatEnvFor_letVal h1 hin.1, cleanNoNatTerm_letVal h1 hin.2⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨noNatEnvFor_push (noNatEnvFor_letBody h1 hin.1) cx,
      cleanNoNatTerm_letBody h1 hin.2⟩
    exact ⟨cr, .letE (hNode ▸ h1) dx dr⟩
  | proj h1 _ _ ih1 ih2 =>
    have hfn := hin.2.1.1 _ (.projOwner h1)
    obtain ⟨cS, dS⟩ := ih1 hLoc ⟨noNatEnvFor_projRecv h1 hin.1, cleanNoNatTerm_projRecv h1 hin.2⟩
    obtain ⟨cR, dR⟩ := ih2 hLoc ⟨cS, hfn⟩
    exact ⟨cR, .proj (hNode ▸ h1) dS dR⟩
  | beta _ ih =>
    obtain ⟨cr, dr⟩ := ih hLoc ⟨noNatEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    exact ⟨cr, .beta dr⟩
  | stuckApp h1 => exact ⟨⟨hin.1, ⟨hin.2, trivial⟩⟩, .stuckApp h1⟩
  | neutralApp h1 =>
    refine ⟨⟨hin.1.1, noNatSpine_append hin.1.2 ⟨hin.2, trivial⟩⟩, .neutralApp ?_⟩
    intro n us k hn harg ha
    exact hci ▸ h1 n us k hn harg ha
  | applySpineNil => exact ⟨hin.1, .applySpineNil⟩
  | applySpineCons _ _ ih1 ih2 =>
    obtain ⟨cf', df'⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cf', hin.2.2⟩
    exact ⟨cr, .applySpineCons df' dr⟩
  | ctorProjNever h1 h2 h3 h4 h5 =>
    exact ⟨noNatSpine_getElem? hin.1.2 h4, .ctorProjNever (hDecl ▸ h1) h2 h3 h4 (hnz _ h5)⟩
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    obtain ⟨cA, dA⟩ := ih1 (noNatLocals_rescope hLoc _ _ _ _) hin.1
    have dT := (ih2 (noNatLocals_rescope hLoc _ _ _ _) ⟨hin.1, cA, hin.2⟩).2
    exact ⟨noNatSpine_getElem? hin.1.2 h4, .ctorProjChecked (hDecl ▸ h1) h2 h3 h4 dA dT⟩
  | @neutralProj _ s n i h1 =>
    refine ⟨⟨⟨hin.2, hin.1⟩, trivial⟩, .neutralProj ?_⟩
    cases s with
    | neutral hd args =>
      cases hd with
      | const c us cls =>
        cases cls with
        | Constructor => obtain ⟨d, hd, hbad⟩ := h1; exact ⟨d, hDecl ▸ hd, hbad⟩
        | _ => trivial
      | _ => trivial
    | str _ => exact False.elim hin.1
    | _ => exact h1
  | strProj _ _ _ _ _ _ => exact False.elim hin.1
  | strNil _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hin
  | strCons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hin
  | strCtor _ _ _ _ _ _ _ => exact False.elim hin
  | stringIO _ _ _ => exact False.elim hin
  | stringFullSchema _ _ _ => exact False.elim hin
  | asNatLit _ ih =>
    obtain ⟨cNat, d⟩ := ih hLoc hin
    exact ⟨cNat.2.1, .asNatLit d⟩
  | @asNatZero _ v z us c _ h2 ih =>
    obtain ⟨cZ, d⟩ := ih hLoc hin
    have hfz : S_drop z = false := cZ.1.1
    refine ⟨fun z' hz' => by rw [h2.1] at hz'; cases hz'.1; exact hfz,
      .asNatZero d ⟨(hKnownClean z hfz).2.1 h2.1, by rcases h2.2 with ⟨dz, hdz, hs⟩; exact ⟨dz, hDecl ▸ hdz, hs⟩⟩⟩
  | @asNatSucc _ v s us c a k _ h2 _ ih1 ih2 =>
    obtain ⟨cS, d1⟩ := ih1 hLoc hin
    have hfs : S_drop s = false := cS.1.1
    obtain ⟨oz, d2⟩ := ih2 hLoc cS.2.1
    exact ⟨oz, .asNatSucc d1
      ⟨(hKnownClean s hfs).2.2 h2.1, by rcases h2.2 with ⟨ds, hds, hs⟩; exact ⟨ds, hDecl ▸ hds, hs⟩⟩ d2⟩
  | whnfRefl => exact ⟨hin, .whnfRefl⟩
  | whnfStep _ _ ih1 ih2 =>
    obtain ⟨cv', d1⟩ := ih1 hLoc hin
    obtain ⟨cr, d2⟩ := ih2 hLoc cv'
    exact ⟨cr, .whnfStep d1 d2⟩
  | stepLocal _ _ h3 ih1 ih2 =>
    have hct := hin.1.2.2 _ rfl
    obtain ⟨ch, dh⟩ := ih1 hLoc ⟨noNatEnvFor_empty _ _ _ _, hct⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨ch, hin.2⟩
    exact ⟨cr, .stepLocal dh dr h3⟩
  | stepProj _ _ _ ih1 ih2 ih3 =>
    obtain ⟨crv', d1⟩ := ih1 hLoc hin.1.2
    obtain ⟨cg, d2⟩ := ih2 hLoc ⟨crv', hin.1.1⟩
    obtain ⟨cr, d3⟩ := ih3 hLoc ⟨cg, hin.2⟩
    exact ⟨cr, .stepProj d1 d2 d3⟩
  | @stepSucc _ s us c a k d ind p f h1 h2 h3 h4 h5 _ ih =>
    have hfs : S_drop s = false := hin.1.1
    have hfi : S_drop ind = false := hW.1 s d ind h3 hfs (.ctorInduct h3 h4)
    obtain ⟨oz, da⟩ := ih hLoc hin.2.1
    have hnk : NatKnownClean W₁ S_drop :=
      ⟨fun n hn => by rw [h5] at hn; cases hn.1; exact hfi,
       oz,
       fun s' hs' => by rw [h1] at hs'; cases hs'.1; exact hfs⟩
    exact ⟨hnk, .stepSucc ((hKnownClean s hfs).2.2 h1) (hci ▸ h2) (hDecl ▸ h3) h4 ((hKnownClean ind hfi).1 h5) da⟩
  | stepNative _ h2 h3 _ _ _ _ _ =>
    rcases hin.1.2 with hno | hna
    · rw [h2] at hno; cases hno
    · exact False.elim (hna h3)
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    have hval : CleanNoNatTerm W₁ S_drop F_ok _ :=
      (hW.2.2.1 _ _ _ _ h1 hin.1.1 h3 h2).mono_free (fun _ h => False.elim h)
    obtain ⟨ch, dh⟩ := ih1 hLoc ⟨noNatEnvFor_of_isRoot h5, hval⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨ch, hin.2⟩
    exact ⟨cr, .stepDelta (hDecl ▸ h1) h2 h3 h4 h5 dh dr⟩
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have hfi := hW.1 _ _ _ h1 hin.1.1 (.recInduct h1 h2)
    have cm0 := noNatSpine_getElem? hin.2 h4
    obtain ⟨cm1, d1⟩ := ih1 hLoc ⟨hfi, cm0⟩
    obtain ⟨cm2, d2⟩ := ih2 hLoc ⟨hfi, cm1⟩
    obtain ⟨cm3, d3⟩ := ih3 hLoc cm2
    obtain ⟨cc, d4⟩ := ih4 hLoc cm3
    have hruleMem := List.mem_of_find?_eq_some h9
    have hrhs : CleanNoNatTerm W₁ S_drop F_ok _ :=
      (hW.2.2.2.1 _ _ _ _ _ _ _ _ _ _ h1 hin.1.1 h2 hruleMem).mono_free (fun _ h => False.elim h)
    have d5 := (ih5 hLoc ⟨hin.1.1, noNatSpine_take hin.2 _, cc⟩).2
    obtain ⟨crhs, d6⟩ := ih6 hLoc ⟨noNatEnvFor_of_isRoot h15, hrhs⟩
    obtain ⟨cr, d7⟩ := ih7 hLoc ⟨crhs, noNatSpine_append (noNatSpine_append (noNatSpine_take hin.2 _)
      (noNatSpine_drop cc.2 _)) (noNatSpine_drop hin.2 _)⟩
    exact ⟨cr, .stepIota (hDecl ▸ h1) h2 h3 h4 d1 d2 d3 d4 h9 (hDecl ▸ h10) h11 h12 h13 d5 h15 d6 d7⟩
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    have cm0 := noNatSpine_getElem? hin.2 h3
    obtain ⟨cmk, d1⟩ := ih1 hLoc cm0
    have d2 := (ih2 hLoc ⟨hin.1.1, noNatSpine_take hin.2 _, cmk⟩).2
    have cf := noNatSpine_getElem? hin.2 h6
    have crep := cmk.2.2.2.1
    obtain ⟨cr1, d3⟩ := ih3 hLoc ⟨cf, crep⟩
    obtain ⟨cr, d4⟩ := ih4 hLoc ⟨cr1, noNatSpine_drop hin.2 _⟩
    exact ⟨cr, .stepQuot h1 (hci ▸ h2) h3 d1 d2 h6 d3 d4 (hci ▸ h9)⟩
  | iotaPlain => exact ⟨hin.2, .iotaPlain⟩
  | iotaKLike _ ih => exact let ⟨cc, dc⟩ := ih hLoc hin; ⟨cc, .iotaKLike dc⟩
  | etaSame => exact ⟨hin.2, .etaSame⟩
  | etaExpand h1 _ ih => exact let ⟨cr, dr⟩ := ih hLoc hin; ⟨cr, .etaExpand h1 dr⟩
  | litSame => exact ⟨hin, .litSame⟩
  | @litNat _ k c h1 =>
    cases k with
    | zero =>
      obtain ⟨z, hz, hnamed⟩ := h1
      have hfz : S_drop z = false := hin.2.1 z hz
      obtain ⟨hnamed2, hcv⟩ := hnm z List.nil c hfz hnamed
      exact ⟨hcv, .litNat ⟨z, ⟨(hKnownClean z hfz).2.1 hz.1, by rcases hz.2 with ⟨dz, hdz, hs⟩; exact ⟨dz, hDecl ▸ hdz, hs⟩⟩, hnamed2⟩⟩
    | succ k =>
      obtain ⟨s, hs, cls, hfit, rfl⟩ := h1
      have hfs : S_drop s = false := hin.2.2 s hs
      exact ⟨⟨⟨hfs, hW.2.2.2.2 s hfs⟩, ⟨hin, trivial⟩⟩,
        .litNat ⟨s, ⟨(hKnownClean s hfs).2.2 hs.1, by rcases hs.2 with ⟨ds, hds, hsafe⟩; exact ⟨ds, hDecl ▸ hds, hsafe⟩⟩,
          cls, hcf ▸ hfit, rfl⟩⟩
  | litStr _ _ _ _ => exact False.elim hin
  | checkK => exact ⟨trivial, .checkK⟩
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cS, d2⟩ := ih2 hLoc cE
    have d3 := (ih3 hLoc cS).2
    obtain ⟨cEw, d4⟩ := ih4 hLoc cE
    exact ⟨trivial, .checkPositive d1 d2 d3 h4 (hDecl ▸ h5) h6 h7 d4 h9
      (ih5 hLoc ⟨noNatSpine_take hin.2.2.2 _, noNatSpine_take cEw.2 _⟩).2⟩
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cS, d2⟩ := ih2 hLoc cE
    have d3 := (ih3 hLoc cS).2
    obtain ⟨cA, d4⟩ := ih4 (noNatLocals_rescope hLoc _ _ _ _) hin.2.2
    exact ⟨trivial, .checkFamily d1 d2 d3 d4 (ih5 hLoc ⟨cA, cE⟩).2⟩
  | quotPositive h1 h2 h3 _ ih =>
    have ca := noNatSpine_getElem? hin.2.1 h2
    have crel := noNatSpine_getElem? hin.2.1 h3
    exact ⟨trivial, .quotPositive h1 h2 h3 (ih hLoc ⟨⟨hin.2.2.2.1, hin.2.2.2.2.1, trivial⟩, ⟨ca, crel, trivial⟩⟩).2⟩
  | quotFamily _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cA, d2⟩ := ih2 (noNatLocals_rescope hLoc _ _ _ _) hin.2.2
    exact ⟨trivial, .quotFamily d1 d2 (ih3 hLoc ⟨cA, cE⟩).2⟩
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨cty, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cw, d2⟩ := ih2 hLoc cty
    have hfc := hW.1 _ _ _ h5 (h3 ▸ hin.1) (.indCtor h5 h6 (List.mem_of_head? h7))
    obtain ⟨h8', ccc⟩ := hnm _ _ _ hfc h8
    obtain ⟨cc, d3⟩ := ih3 hLoc ⟨ccc, noNatSpine_take cw.2 _⟩
    obtain ⟨cct, d4⟩ := ih4 hLoc cc
    exact ⟨cc, .kCtor d1 d2 h3 h4 (hDecl ▸ h5) h6 h7 h8' d3 d4
      (fun hd => (ih5 hd hLoc ⟨cct, cw⟩).2) (fun hd => (ih6 hd hLoc ⟨cw, cct⟩).2)⟩
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cty, d1⟩ := ih1 (noNatLocals_rescope hLoc _ _ _ _) hin.2
    obtain ⟨cw, d2⟩ := ih2 hLoc cty
    have d3 := (ih3 hLoc ⟨cw, hin.1, cw.2⟩).2
    have hfc := hW.1 _ _ _ h6 hin.1 (.indCtor h6 h7 (List.mem_of_getElem? h9))
    obtain ⟨h13', ccc⟩ := hnm _ _ _ hfc h13
    obtain ⟨cr0, d4⟩ := ih4 hLoc ⟨ccc, noNatSpine_take cw.2 _⟩
    obtain ⟨cr, d5⟩ := ih5 hLoc ⟨hin.2, hin.1, cr0⟩
    exact ⟨cr, .structEta (hnrs _ h1) h2 d1 d2 d3 (hDecl ▸ h6) h7
      (h8.imp id fun ⟨lv, hlv, hp⟩ => ⟨lv, hLvl ▸ hlv, hp⟩) h9 (hDecl ▸ h10) h11 h12 h13' d4 d5⟩
  | etaNotProp _ ih => exact ⟨trivial, .etaNotProp (ih hLoc hin.1).2⟩
  | etaProofOnly _ _ ih1 ih2 => exact ⟨trivial, .etaProofOnly (ih1 hLoc hin.1).2 (ih2 hLoc hin.2).2⟩
  | etaFieldsDone => exact ⟨hin.2.2, .etaFieldsDone⟩
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cp, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cacc', d2⟩ := ih2 hLoc ⟨hin.2.2, cp⟩
    obtain ⟨cr, d3⟩ := ih3 hLoc ⟨hin.1, hin.2.1, cacc'⟩
    exact ⟨cr, .etaFieldsNext h1 d1 d2 d3⟩
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    have hfc := hW.1 _ _ _ h1 hin.1 (.indCtor h1 h2 (List.mem_of_getElem? h3))
    obtain ⟨cT0, d1⟩ := ih1 hLoc hfc
    obtain ⟨cT, d2⟩ := ih2 hLoc ⟨cT0, noNatSpine_take hin.2 _⟩
    exact ⟨trivial, .proofOnly (hDecl ▸ h1) h2 h3 h4 d1 d2 (ih3 hLoc cT).2⟩
  | fieldsEnd _ h2 ih => exact ⟨trivial, .fieldsEnd (ih hLoc hin).2 h2⟩
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    have d3 := (ih3 hLoc cD).2
    obtain ⟨cB, d4⟩ := ih4 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .fieldsStep d1 h2 d2 d3 h5 h6 d4 (ih5 hLoc cB).2⟩
  | instManyNil => exact ⟨hin.1, .instManyNil⟩
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, hin.2.1⟩
    obtain ⟨cR, d3⟩ := ih3 hLoc ⟨cT', hin.2.2⟩
    exact ⟨cR, .instManyCons d1 h2 d2 d3⟩
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cT0, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cT, d2⟩ := ih2 hLoc ⟨cT0, hin.2⟩
    obtain ⟨cP, d3⟩ := ih3 hLoc cT
    obtain ⟨cD, d4⟩ := ih4 hLoc cP
    exact ⟨cD, .majorPremise d1 d2 d3 h4 d4⟩
  | sameFamily _ _ h3 _ ih1 ih2 ih3 =>
    obtain ⟨ca, d1⟩ := ih1 hLoc hin.1
    obtain ⟨ce, d2⟩ := ih2 hLoc hin.2
    exact ⟨trivial, .sameFamily d1 d2 h3 (ih3 hLoc ⟨ca.2, ce.2⟩).2⟩
  | convArgsNil => exact ⟨trivial, .convArgsNil⟩
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .convArgsCons (fun hd => (ih1 hd hLoc ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1, hin.1.1⟩).2) (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | convRefl => exact ⟨trivial, .convRefl⟩
  | convCong _ ih => exact ⟨trivial, .convCong (ih hLoc hin).2⟩
  | convStepL _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cx', d1⟩ := ih1 hLoc hin.1
    exact ⟨trivial, .convStepL d1 (fun hd => (ih2 hd hLoc ⟨cx', hin.2⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2, cx'⟩).2)⟩
  | convStepR _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cy', d1⟩ := ih1 hLoc hin.2
    exact ⟨trivial, .convStepR d1 (fun hd => (ih2 hd hLoc ⟨hin.1, cy'⟩).2)
      (fun hd => (ih3 hd hLoc ⟨cy', hin.1⟩).2)⟩
  | convWhnfL _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cx', d1⟩ := ih1 hLoc hin.1
    exact ⟨trivial, .convWhnfL d1 (fun hd => (ih2 hd hLoc ⟨cx', hin.2⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2, cx'⟩).2)⟩
  | convWhnfR _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cy', d1⟩ := ih1 hLoc hin.2
    exact ⟨trivial, .convWhnfR d1 (fun hd => (ih2 hd hLoc ⟨hin.1, cy'⟩).2)
      (fun hd => (ih3 hd hLoc ⟨cy', hin.1⟩).2)⟩
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    obtain ⟨_, d7⟩ := ih7 hLoc ⟨hin.1.1, hin.1.2.2.1, hin.1.2.1, hin.1.2.2.2,
      hin.2.1, hin.2.2.2.1, hin.2.2.1, hin.2.2.2.2, cdx⟩
    exact ⟨trivial, .convLam d1 d2 (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2)
      (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2) h5 h6 h7 h8 d5 d6 d7
      (fun hd => (ih8 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih9 hd hLoc ⟨cby, cbx⟩).2)⟩
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .convLamNested d1 d2 (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2)
      (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2) h5 h6 h7 h8 d5 d6 h11 h12
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨ct1, d1⟩ := ih1 (noNatLocals_rescope hLoc _ _ _ _)
      ⟨noNatEnvFor_push hin.2.2.2.1 ⟨hin.2.2.2.2.2.2.2.2, trivial⟩, hin.2.2.1⟩
    obtain ⟨ct2, d2⟩ := ih2 (noNatLocals_rescope hLoc _ _ _ _)
      ⟨noNatEnvFor_push hin.2.2.2.2.2.2.2.1 ⟨hin.2.2.2.2.2.2.2.2, trivial⟩, hin.2.2.2.2.2.2.1⟩
    exact ⟨trivial, .bodiesTyped d1 d2 (fun hd => (ih3 hd hLoc ⟨ct1, ct2⟩).2)
      (fun hd => (ih4 hd hLoc ⟨ct2, ct1⟩).2)⟩
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .convPi h1 h2 d1 d2 (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2)
      (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2) h7 h8 h9 h10 d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, trivial⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, trivial⟩
    exact ⟨trivial, .convPiUnused h1 h2 (hpa _ h3) (hpa _ h4) d1 d2
      (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2) d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | convNeutral h1 _ ih =>
    exact ⟨trivial, .convNeutral (hsh _ _ h1) (ih hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convProj _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .convProj (fun hd => (ih1 hd hLoc ⟨hin.1.1.2, hin.2.1.2⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1.2, hin.1.1.2⟩).2) (ih3 hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convStuck _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .convStuck (fun hd => (ih1 hd hLoc ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1, hin.1.1⟩).2) (ih3 hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convStrEq _ _ => exact False.elim hin.1
  | @convNatZero _ x y h1 h2 =>
    exact ⟨trivial, .convNatZero
      (natZeroV_swap (fun z hfz => (hKnownClean z hfz).2.1) hin.1 h1)
      (natZeroV_swap (fun z hfz => (hKnownClean z hfz).2.1) hin.2 h2)⟩
  | @convNatPred _ x y px py _ h1 h2 _ _ ih1 ih2 =>
    obtain ⟨h1', cpx⟩ := natPredV_swap (fun s hfs => (hKnownClean s hfs).2.2) hin.1 h1
    obtain ⟨h2', cpy⟩ := natPredV_swap (fun s hfs => (hKnownClean s hfs).2.2) hin.2 h2
    exact ⟨trivial, .convNatPred h1' h2' (fun hd => (ih1 hd hLoc ⟨cpx, cpy⟩).2)
      (fun hd => (ih2 hd hLoc ⟨cpy, cpx⟩).2)⟩
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
    have d2 := (ih2 hLoc ctx).2
    obtain ⟨cty, d3⟩ := ih3 hLoc hin.2
    exact ⟨trivial, .convProof h1 h2 d1 d2 d3 (fun hd => (ih4 hd hLoc ⟨ctx, cty⟩).2)
      (fun hd => (ih5 hd hLoc ⟨cty, ctx⟩).2)⟩
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    obtain ⟨ct, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cP, d2⟩ := ih2 hLoc ct
    obtain ⟨cdl, d3⟩ := ih3 hLoc hin.1
    obtain ⟨cdt, d4⟩ := ih4 hLoc cP
    obtain ⟨cbl, d7⟩ := ih7 hLoc ⟨hin.1, ⟨cdl, trivial⟩⟩
    obtain ⟨cbo, d8⟩ := ih8 hLoc ⟨hin.2, ⟨cdl, trivial⟩⟩
    obtain ⟨ctl, d9⟩ := ih9 (noNatLocals_rescope hLoc _ _ _ _)
      ⟨noNatEnvFor_push hin.1.2.2.2 ⟨cdl, trivial⟩, hin.1.2.1⟩
    obtain ⟨ctb, d10⟩ := ih10 (noNatLocals_rescope hLoc _ _ _ _) cbo
    exact ⟨trivial, .convEta d1 d2 h3 d3 d4 (fun hd => (ih5 hd hLoc ⟨cdl, cdt⟩).2)
      (fun hd => (ih6 hd hLoc ⟨cdt, cdl⟩).2) h8 h9 h10 h11 h12 d7 d8 d9 d10
      (fun hd => (ih11 hd hLoc ⟨ctl, ctb⟩).2) (fun hd => (ih12 hd hLoc ⟨ctb, ctl⟩).2)
      (fun hd => (ih13 hd hLoc ⟨cbl, cbo⟩).2) (fun hd => (ih14 hd hLoc ⟨cbo, cbl⟩).2)⟩
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    obtain ⟨ct, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cP, d2⟩ := ih2 hLoc ct
    obtain ⟨cdl, d3⟩ := ih3 hLoc hin.2
    obtain ⟨cdt, d4⟩ := ih4 hLoc cP
    obtain ⟨cbl, d7⟩ := ih7 hLoc ⟨hin.2, ⟨cdl, trivial⟩⟩
    obtain ⟨cbo, d8⟩ := ih8 hLoc ⟨hin.1, ⟨cdl, trivial⟩⟩
    obtain ⟨ctl, d9⟩ := ih9 (noNatLocals_rescope hLoc _ _ _ _)
      ⟨noNatEnvFor_push hin.2.2.2.2 ⟨cdl, trivial⟩, hin.2.2.1⟩
    obtain ⟨ctb, d10⟩ := ih10 (noNatLocals_rescope hLoc _ _ _ _) cbo
    exact ⟨trivial, .convEtaR d1 d2 h3 d3 d4 (fun hd => (ih5 hd hLoc ⟨cdl, cdt⟩).2)
      (fun hd => (ih6 hd hLoc ⟨cdt, cdl⟩).2) h8 h9 h10 h11 h12 d7 d8 d9 d10
      (fun hd => (ih11 hd hLoc ⟨ctl, ctb⟩).2) (fun hd => (ih12 hd hLoc ⟨ctb, ctl⟩).2)
      (fun hd => (ih13 hd hLoc ⟨cbl, cbo⟩).2) (fun hd => (ih14 hd hLoc ⟨cbo, cbl⟩).2)⟩
  | @convNatL _ k c h args h1 _ ih =>
    have ⟨h1', cc⟩ : NatCtor W₂ k c ∧ NoNatVal W₁ S_drop F_ok c := by
      cases k with
      | zero =>
        obtain ⟨z, hz, hnamed⟩ := h1
        have hfz : S_drop z = false := hin.1.2.1 z hz
        obtain ⟨hnamed2, hcv⟩ := hnm z List.nil c hfz hnamed
        exact ⟨⟨z, ⟨(hKnownClean z hfz).2.1 hz.1, by rcases hz.2 with ⟨dz, hdz, hs⟩; exact ⟨dz, hDecl ▸ hdz, hs⟩⟩, hnamed2⟩, hcv⟩
      | succ k =>
        obtain ⟨s, hs, cls, hfit, rfl⟩ := h1
        have hfs : S_drop s = false := hin.1.2.2 s hs
        exact ⟨⟨s, ⟨(hKnownClean s hfs).2.2 hs.1, by rcases hs.2 with ⟨ds, hds, hsafe⟩; exact ⟨ds, hDecl ▸ hds, hsafe⟩⟩,
          cls, hcf ▸ hfit, rfl⟩, ⟨⟨hfs, hW.2.2.2.2 s hfs⟩, ⟨hin.1, trivial⟩⟩⟩
    exact ⟨trivial, .convNatL h1' (ih hLoc ⟨cc, hin.2⟩).2⟩
  | @convNatR _ k c h args h1 _ ih =>
    have ⟨h1', cc⟩ : NatCtor W₂ k c ∧ NoNatVal W₁ S_drop F_ok c := by
      cases k with
      | zero =>
        obtain ⟨z, hz, hnamed⟩ := h1
        have hfz : S_drop z = false := hin.2.2.1 z hz
        obtain ⟨hnamed2, hcv⟩ := hnm z List.nil c hfz hnamed
        exact ⟨⟨z, ⟨(hKnownClean z hfz).2.1 hz.1, by rcases hz.2 with ⟨dz, hdz, hs⟩; exact ⟨dz, hDecl ▸ hdz, hs⟩⟩, hnamed2⟩, hcv⟩
      | succ k =>
        obtain ⟨s, hs, cls, hfit, rfl⟩ := h1
        have hfs : S_drop s = false := hin.2.2.2 s hs
        exact ⟨⟨s, ⟨(hKnownClean s hfs).2.2 hs.1, by rcases hs.2 with ⟨ds, hds, hsafe⟩; exact ⟨ds, hDecl ▸ hds, hsafe⟩⟩,
          cls, hcf ▸ hfit, rfl⟩, ⟨⟨hfs, hW.2.2.2.2 s hfs⟩, ⟨hin.2, trivial⟩⟩⟩
    exact ⟨trivial, .convNatR h1' (ih hLoc ⟨hin.1, cc⟩).2⟩
  | convStrL _ _ _ _ _ _ => exact False.elim hin.1
  | convStrR _ _ _ _ _ _ => exact False.elim hin.2
  | convStructEta _ ih => exact ⟨trivial, .convStructEta (ih hLoc hin).2⟩
  | convStructEtaR _ ih => exact ⟨trivial, .convStructEtaR (ih hLoc ⟨hin.2, hin.1⟩).2⟩
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨ct, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cw, d2⟩ := ih2 hLoc ct
    obtain ⟨cty, d3⟩ := ih3 hLoc hin.2
    exact ⟨trivial, .convUnit h1 h2 d1 d2 (hnrs _ h5) (hDecl ▸ h6) h7 h8 h9 (hDecl ▸ h10) h11 d3
      (fun hd => (ih4 hd hLoc ⟨cw, cty⟩).2) (fun hd => (ih5 hd hLoc ⟨cty, cw⟩).2)⟩
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfi := hW.1 _ _ _ h2 hin.2.1.1 (.ctorInduct h2 h3)
    obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cty, d2⟩ := ih2 hLoc hin.2
    exact ⟨trivial, .etaConv h1 (hDecl ▸ h2) h3 (hnrs _ h4) h5 d1 d2
      (fun hd => (ih3 hd hLoc ⟨ctx, cty⟩).2) (fun hd => (ih4 hd hLoc ⟨cty, ctx⟩).2)
      (ih5 hLoc ⟨hin.1, hfi, noNatSpine_drop hin.2.2 _⟩).2⟩
  | etaConvFieldsNil => exact ⟨trivial, .etaConvFieldsNil⟩
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cp, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    exact ⟨trivial, .etaConvFieldsCons d1 (fun hd => (ih2 hd hLoc ⟨cp, hin.2.2.1⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2.2.1, cp⟩).2) (ih4 hLoc ⟨hin.1, hin.2.1, hin.2.2.2⟩).2⟩
  | spinesNil => exact ⟨trivial, .spinesNil⟩
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    have cxs := noNatSpine_append_left hin.2.1
    have cys := noNatSpine_append_left hin.2.2
    have ca := noNatSpine_append_single hin.2.1
    have cb := noNatSpine_append_single hin.2.2
    exact ⟨trivial, .spinesApp (ih1 hLoc ⟨hin.1, cxs, cys⟩).2
      (fun hd => (ih2 hd hLoc ⟨ca, cb⟩).2) (fun hd => (ih3 hd hLoc ⟨cb, ca⟩).2)⟩
  | spinesProof _ h2 _ ih1 ih2 =>
    exact ⟨trivial, .spinesProof (ih1 hLoc ⟨hin.1, noNatSpine_append_left hin.2.1,
      noNatSpine_append_left hin.2.2⟩).2 h2 (ih2 hLoc hin.1.1).2⟩
  | spinesAbsent _ h2 h3 ih =>
    exact ⟨trivial, .spinesAbsent (ih hLoc ⟨hin.1, noNatSpine_append_left hin.2.1,
      noNatSpine_append_left hin.2.2⟩).2 h2 (habs _ _ h3)⟩
  | sigArg h1 _ _ ih1 ih2 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc hin
    exact ⟨trivial, .sigArg (hDecl ▸ h1) d1 (ih2 hLoc cT).2⟩
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    exact ⟨trivial, .teleHere d1 h2 d2 (ih3 hLoc cD).2 h5⟩
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .teleNext h1 d1 h3 d2 h5 h6 d3 (ih4 hLoc cB).2⟩
  | congRefl => exact ⟨trivial, .congRefl⟩
  | congClosure h1 => exact ⟨trivial, .congClosure (hsc _ _ h1)⟩
  | congConv _ _ ih1 ih2 =>
    exact ⟨trivial, .congConv (fun hd => (ih1 hd hLoc hin).2) (fun hd => (ih2 hd hLoc ⟨hin.2, hin.1⟩).2)⟩
  | congOfBody _ ih => exact ⟨trivial, .congOfBody (ih hLoc hin).2⟩
  | congNeutral h1 _ ih =>
    exact ⟨trivial, .congNeutral (hsh _ _ h1) (ih hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .congPi d1 d2 (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2)
      (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2) h5 h6 h7 h8 d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | congArgsNil => exact ⟨trivial, .congArgsNil⟩
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .congArgsCons (fun hd => (ih1 hd hLoc ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1, hin.1.1⟩).2) (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyRefl => exact ⟨trivial, .congBodyRefl⟩
  | congBodyClosure h1 => exact ⟨trivial, .congBodyClosure (hsc _ _ h1)⟩
  | congBodyNeutral h1 _ ih =>
    exact ⟨trivial, .congBodyNeutral (hsh _ _ h1) (ih hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .congBodyProj (fun hd => (ih1 hd hLoc ⟨hin.1.1.2, hin.2.1.2⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1.2, hin.1.1.2⟩).2) (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
    obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
    obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
    exact ⟨trivial, .congBodyLam d1 d2 (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2)
      (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2) h5 h6 h7 h8 d5 d6
      (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩
  | congBodyPi _ ih => exact ⟨trivial, .congBodyPi (ih hLoc hin).2⟩
  | domLam _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc ⟨hin.2.2.1, hin.1⟩
    exact ⟨cD, .domLam d1⟩
  | domPi _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc ⟨hin.2.2.1, hin.1⟩
    exact ⟨cD, .domPi d1⟩
  | domLamType => exact ⟨hin.1, .domLamType⟩
  | constType h1 h2 h3 _ ih =>
    have hty : CleanNoNatTerm W₁ S_drop F_ok _ :=
      (hW.2.1 _ _ h1 hin).mono_free (fun _ h => False.elim h)
    obtain ⟨cT, d1⟩ := ih hLoc ⟨noNatEnvFor_of_isRoot h3, hty⟩
    exact ⟨cT, .constType (hDecl ▸ h1) h2 h3 d1⟩
  | headRigid => exact ⟨hin, .headRigid⟩
  | headLoc => exact ⟨hin.2.1, .headLoc⟩
  | headConst h1 h2 h3 _ ih =>
    obtain ⟨cT, d1⟩ := ih hLoc hin.1
    exact ⟨cT, .headConst (hDecl ▸ h1) h2 h3 d1⟩
  | headProj _ _ ih1 ih2 =>
    obtain ⟨cst, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨hin.2, cst, hin.1⟩
    exact ⟨cτ, .headProj d1 d2⟩
  | headStuck _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc hin
    exact ⟨cτ, .headStuck d1⟩
  | inferBound h1 h2 _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc (noNatEnvFor_bound h1 h2 hin.1)
    exact ⟨cτ, .inferBound (hNode ▸ h1) h2 d1⟩
  | inferFree h1 h2 h3 =>
    have hfok : F_ok _ := hin.2.1.2.1 _ (.free h1)
    exact ⟨(hLoc _ _ h2 (h3 ▸ hfok)).1, .inferFree (hNode ▸ h1) h2 h3⟩
  | inferSort h1 h2 h3 =>
    exact ⟨trivial, .inferSort (hNode ▸ h1) (hLvl ▸ h2)
      (fun hg => ⟨(h3 hg).1, fun hns => hluo _ _ ((h3 hg).2 hns)⟩)⟩
  | inferConst h1 h2 h3 h4 h5 _ ih =>
    have hfn := hin.2.1.1 _ (.const h1)
    obtain ⟨cT, d1⟩ := ih hLoc hfn
    exact ⟨cT, .inferConst (hNode ▸ h1) (hargs ▸ h2) (hDecl ▸ h3) h4
      (fun hg => ⟨(h5 hg).1, (h5 hg).2.1, fun hns j hj => hluo _ _ ((h5 hg).2.2 hns j hj)⟩) d1⟩
  | inferNat h1 _ _ => exact False.elim (hin.2.2.1 (.nat h1))
  | inferStr h1 _ _ => exact False.elim (hin.2.2.2.1 (.str h1))
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨noNatEnvFor_appL h1 hin.1, cleanNoNatTerm_appL h1 hin.2⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cA, d3⟩ := ih3 hLoc ⟨noNatEnvFor_appR h1 hin.1, cleanNoNatTerm_appR h1 hin.2⟩
    obtain ⟨cτ, d4⟩ := ih4 hLoc ⟨cP, cA⟩
    exact ⟨cτ, .appIOUses (hNode ▸ h1) d1 d2 h4 d3 d4⟩
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨noNatEnvFor_appL h1 hin.1, cleanNoNatTerm_appL h1 hin.2⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨cP, trivial⟩
    exact ⟨cτ, .appIOAvoids (hNode ▸ h1) d1 d2 h4 (hpa _ h5) d3⟩
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨noNatEnvFor_appL h1 hin.1, cleanNoNatTerm_appL h1 hin.2⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cD, d3⟩ := ih3 hLoc cP
    obtain ⟨cta, d4⟩ := ih4 hLoc ⟨noNatEnvFor_appR h1 hin.1, cleanNoNatTerm_appR h1 hin.2⟩
    obtain ⟨cA, d7⟩ := ih7 hLoc ⟨noNatEnvFor_appR h1 hin.1, cleanNoNatTerm_appR h1 hin.2⟩
    obtain ⟨cτ, d8⟩ := ih8 hLoc ⟨cP, cA⟩
    exact ⟨cτ, .appFullUses (hNode ▸ h1) d1 d2 h4 d3 d4
      (fun hd => (ih5 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih6 hd hLoc ⟨cta, cD⟩).2) d7 d8⟩
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc ⟨noNatEnvFor_appL h1 hin.1, cleanNoNatTerm_appL h1 hin.2⟩
    obtain ⟨cP, d2⟩ := ih2 hLoc cT
    obtain ⟨cD, d3⟩ := ih3 hLoc cP
    obtain ⟨cta, d4⟩ := ih4 hLoc ⟨noNatEnvFor_appR h1 hin.1, cleanNoNatTerm_appR h1 hin.2⟩
    obtain ⟨cτ, d7⟩ := ih7 hLoc ⟨cP, trivial⟩
    exact ⟨cτ, .appFullAvoids (hNode ▸ h1) d1 d2 h4 d3 d4
      (fun hd => (ih5 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih6 hd hLoc ⟨cta, cD⟩).2) (hpa _ h9) d7⟩
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have hσf := noNatEnvFor_appL h1 hin.1
    have hf := cleanNoNatTerm_appL h1 hin.2
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨noNatEnvFor_lamDom h2 hσf, cleanNoNatTerm_lamDom h2 hf⟩
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cd, d3⟩ := ih3 hLoc ⟨noNatEnvFor_lamDom h2 hσf, cleanNoNatTerm_lamDom h2 hf⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨noNatEnvFor_push (noNatEnvFor_lamBody h2 hσf) ⟨cd, trivial⟩,
      cleanNoNatTerm_lamBody h2 hf⟩
    obtain ⟨cta, d5⟩ := ih5 hLoc ⟨noNatEnvFor_appR h1 hin.1, cleanNoNatTerm_appR h1 hin.2⟩
    exact ⟨cbt, .appFullLamClosed (hNode ▸ h1) (hNode ▸ h2) d1 d2 d3 h6 h7 d4 d5
      (fun hd => (ih6 hd hLoc ⟨cd, cta⟩).2) (fun hd => (ih7 hd hLoc ⟨cta, cd⟩).2) h12⟩
  | inferAgree h1 h2 _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨noNatEnvFor_agree h1 hin.1, hin.2⟩
    exact ⟨cτ, .inferAgree (hagr _ _ _ h1) h2 d1⟩
  | lamIO h1 _ h3 h4 ih =>
    obtain ⟨cd, d1⟩ := ih hLoc ⟨noNatEnvFor_lamDom h1 hin.1, cleanNoNatTerm_lamDom h1 hin.2⟩
    have hσ' := noNatEnvFor_agree_symm h3 hin.1
    exact ⟨⟨cd, cleanNoNatTerm_lamBody h1 hin.2, noNatEnvFor_lamBody h1 hσ'⟩,
      .lamIO (hNode ▸ h1) d1 (hagr _ _ _ h3) h4⟩
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨noNatEnvFor_lamDom h1 hin.1, cleanNoNatTerm_lamDom h1 hin.2⟩
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cd, d3⟩ := ih3 hLoc ⟨noNatEnvFor_lamDom h1 hin.1, cleanNoNatTerm_lamDom h1 hin.2⟩
    obtain ⟨_, d4⟩ := ih4 hLoc ⟨noNatEnvFor_push (noNatEnvFor_lamBody h1 hin.1) ⟨cd, trivial⟩,
      cleanNoNatTerm_lamBody h1 hin.2⟩
    have hσ' := noNatEnvFor_agree_symm h8 hin.1
    exact ⟨⟨cd, cleanNoNatTerm_lamBody h1 hin.2, noNatEnvFor_lamBody h1 hσ'⟩,
      .lamFull (hNode ▸ h1) d1 d2 d3 h5 h6 d4 (hagr _ _ _ h8) h9⟩
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨noNatEnvFor_piDom h1 hin.1, cleanNoNatTerm_piDom h1 hin.2⟩
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cd, d3⟩ := ih3 hLoc ⟨noNatEnvFor_piDom h1 hin.1, cleanNoNatTerm_piDom h1 hin.2⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨noNatEnvFor_push (noNatEnvFor_piBody h1 hin.1) ⟨cd, trivial⟩,
      cleanNoNatTerm_piBody h1 hin.2⟩
    have d5 := (ih5 hLoc cbt).2
    exact ⟨trivial, .inferPi (hNode ▸ h1) d1 d2 d3 h5 h6 d4 d5⟩
  | letIO h1 _ _ ih1 ih2 =>
    obtain ⟨cx, d1⟩ := ih1 hLoc ⟨noNatEnvFor_letVal h1 hin.1, cleanNoNatTerm_letVal h1 hin.2⟩
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨noNatEnvFor_push (noNatEnvFor_letBody h1 hin.1) cx,
      cleanNoNatTerm_letBody h1 hin.2⟩
    exact ⟨cτ, .letIO (hNode ▸ h1) d1 d2⟩
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨ctt, d1⟩ := ih1 hLoc ⟨noNatEnvFor_letTy h1 hin.1, cleanNoNatTerm_letTy h1 hin.2⟩
    have d2 := (ih2 hLoc ctt).2
    obtain ⟨cvt, d3⟩ := ih3 hLoc ⟨noNatEnvFor_letVal h1 hin.1, cleanNoNatTerm_letVal h1 hin.2⟩
    obtain ⟨ctv, d4⟩ := ih4 hLoc ⟨noNatEnvFor_letTy h1 hin.1, cleanNoNatTerm_letTy h1 hin.2⟩
    obtain ⟨cx, d7⟩ := ih7 hLoc ⟨noNatEnvFor_letVal h1 hin.1, cleanNoNatTerm_letVal h1 hin.2⟩
    obtain ⟨cτ, d8⟩ := ih8 hLoc ⟨noNatEnvFor_push (noNatEnvFor_letBody h1 hin.1) cx,
      cleanNoNatTerm_letBody h1 hin.2⟩
    exact ⟨cτ, .letFull (hNode ▸ h1) d1 d2 d3 d4 (fun hd => (ih5 hd hLoc ⟨ctv, cvt⟩).2)
      (fun hd => (ih6 hd hLoc ⟨cvt, ctv⟩).2) d7 d8⟩
  | inferProj h1 _ _ _ ih1 ih2 ih3 =>
    have hfn := hin.2.1.1 _ (.projOwner h1)
    obtain ⟨cst, d1⟩ := ih1 hLoc ⟨noNatEnvFor_projRecv h1 hin.1, cleanNoNatTerm_projRecv h1 hin.2⟩
    obtain ⟨csv, d2⟩ := ih2 hLoc ⟨noNatEnvFor_projRecv h1 hin.1, cleanNoNatTerm_projRecv h1 hin.2⟩
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨csv, cst, hfn⟩
    exact ⟨cτ, .inferProj (hNode ▸ h1) d1 d2 d3⟩
  | ioOfFull _ ih =>
    obtain ⟨cτ, d1⟩ := ih (noNatLocals_rescope hLoc _ _ _ _) hin
    exact ⟨cτ, .ioOfFull d1⟩
  | vSortIO => exact ⟨trivial, .vSortIO⟩
  | vSortFull h1 => exact ⟨trivial, .vSortFull h1⟩
  | @vNat _ g k n τ h1 h2 =>
    have hfn : S_drop n = false := hin.1 n h1
    obtain ⟨hn2, hcv⟩ := hnm n List.nil τ hfn h2
    exact ⟨hcv, .vNat ⟨(hKnownClean n hfn).1 h1.1, by rcases h1.2 with ⟨dn, hdn, hs⟩; exact ⟨dn, hDecl ▸ hdn, hs⟩⟩ hn2⟩
  | vStr _ _ => exact False.elim hin
  | vLamIO _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc hin
    exact ⟨⟨cD, hin.2.1, hin.2.2.2⟩, .vLamIO d1⟩
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨hin.2.2.1, hin.1⟩
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cD, d3⟩ := ih3 hLoc hin
    have d4 := (ih4 hLoc ⟨noNatEnvFor_push hin.2.2.2 ⟨cD, trivial⟩, hin.2.1⟩).2
    exact ⟨⟨cD, hin.2.1, hin.2.2.2⟩, .vLamFull d1 d2 d3 h4 h5 d4⟩
  | vPiIO h1 _ ih => exact ⟨trivial, .vPiIO h1 (ih hLoc hin).2⟩
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨hin.2.2.1, hin.1⟩
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cD, d3⟩ := ih3 hLoc hin
    obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨noNatEnvFor_push hin.2.2.2 ⟨cD, trivial⟩, hin.2.1⟩
    have d5 := (ih5 hLoc cbt).2
    exact ⟨trivial, .vPiFull d1 d2 d3 h4 h5 d4 d5⟩
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc hin.1
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨hin, ⟨hin.1, trivial⟩⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc cB
    have d5 := (ih5 hLoc cbt).2
    exact ⟨trivial, .vLamTypeFull d1 d2 h3 h4 d3 d4 d5⟩
  | vNeutral _ _ ih1 ih2 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨⟨hin.1, trivial⟩, cT, hin.2⟩
    exact ⟨cτ, .vNeutral d1 d2⟩
  | vtypeVariant h1 _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ((tagRel_noNat_iff h1).mp hin)
    exact ⟨cτ, .vtypeVariant (hcf ▸ h1) d1⟩
  | vtypeIOOfFull _ ih =>
    obtain ⟨cτ, d1⟩ := ih (noNatLocals_rescope hLoc _ _ _ _) hin
    exact ⟨cτ, .vtypeIOOfFull d1⟩
  | spineNil => exact ⟨hin.2.1, .spineNil⟩
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, hin.2.2.1⟩
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨noNatVal_snocApp hin.1 hin.2.2.1, cT', hin.2.2.2⟩
    exact ⟨cτ, .spineAppIO d1 h2 d2 d3⟩
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cta, d3⟩ := ih3 hLoc hin.2.2.1
    obtain ⟨cT', d6⟩ := ih6 hLoc ⟨cP, hin.2.2.1⟩
    obtain ⟨cτ, d7⟩ := ih7 hLoc ⟨noNatVal_snocApp hin.1 hin.2.2.1, cT', hin.2.2.2⟩
    exact ⟨cτ, .spineAppFull d1 h2 d2 d3 (fun hd => (ih4 hd hLoc ⟨cD, cta⟩).2)
      (fun hd => (ih5 hd hLoc ⟨cta, cD⟩).2) d6 d7⟩
  | instPi _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨noNatEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    exact ⟨cτ, .instPi d1⟩
  | instLamType _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨noNatEnvFor_push hin.1.2.2 hin.2, hin.1.2.1⟩
    exact ⟨cτ, .instLamType d1⟩
  | levelSort _ ih => exact ⟨trivial, .levelSort (ih hLoc hin).2⟩
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    have d3 := (ih3 hLoc cD).2
    obtain ⟨cB, d4⟩ := ih4 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .levelPi d1 h2 d2 d3 h5 h6 d4 (ih5 hLoc cB).2⟩
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cw, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cw
    exact ⟨trivial, .levelNeutral d1 d2 (ih3 hLoc cS).2⟩
  | propSort _ ih => exact ⟨trivial, .propSort (ih hLoc hin).2⟩
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .propPi d1 h2 d2 h4 h5 d3 (ih4 hLoc cB).2⟩
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    obtain ⟨cw, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cw
    exact ⟨trivial, .propYes d1 d2 (ih3 hLoc cS).2 h4⟩
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    obtain ⟨cw, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cw
    exact ⟨trivial, .propNo d1 d2 (ih3 hLoc cS).2 h4⟩
  | propGuardSkip => exact ⟨trivial, .propGuardSkip⟩
  | propGuardCheck _ ih => exact ⟨trivial, .propGuardCheck (ih hLoc hin).2⟩
  | projPropIO => exact ⟨trivial, .projPropIO⟩
  | projPropDeclared h1 => exact ⟨trivial, .projPropDeclared (hpos _ _ h1)⟩
  | projPropCheck h1 _ ih => exact ⟨trivial, .projPropCheck (hpos _ _ h1) (ih hLoc hin).2⟩
  | projType _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    obtain ⟨cw, d1⟩ := ih1 hLoc hin.2.1
    have d2 := (ih2 hLoc cw).2
    have hfc := hW.1 _ _ _ h2 hin.2.2 (.indCtor h2 h3 (by rw [h4]; exact List.mem_singleton_self _))
    obtain ⟨cT0, d3⟩ := ih3 hLoc hfc
    obtain ⟨cT1, d4⟩ := ih4 hLoc ⟨cT0, noNatSpine_take cw.2 _⟩
    obtain ⟨cT2, d5⟩ := ih5 hLoc ⟨hin.1, hin.2.2, cT1⟩
    obtain ⟨cP, d6⟩ := ih6 hLoc cT2
    obtain ⟨cτ, d7⟩ := ih7 hLoc cP
    exact ⟨cτ, .projType d1 (hDecl ▸ h2) hs h3 h4 h5 d2 d3 d4 d5 d6 h11 d7 (ih8 hLoc cτ).2⟩
  | projFieldsDone => exact ⟨hin.2.2, .projFieldsDone⟩
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
    obtain ⟨cfv, d4⟩ := ih4 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cT', d5⟩ := ih5 hLoc ⟨cP, cfv⟩
    obtain ⟨cR, d6⟩ := ih6 hLoc ⟨hin.1, hin.2.1, cT'⟩
    exact ⟨cR, .projFieldsUses h1 d1 h3 (fun hp => (ih2 hp hLoc cP).2)
      (fun hp => (ih3 hp hLoc (ih2 hp hLoc cP).1).2) d4 d5 d6⟩
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, trivial⟩
    obtain ⟨cR, d3⟩ := ih3 hLoc ⟨hin.1, hin.2.1, cT'⟩
    exact ⟨cR, .projFieldsAvoids h1 d1 h3 (hpa _ h4) d2 d3⟩
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cvt, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨ctv, d2⟩ := ih2 hLoc ⟨hin.2.2.1, hin.2.2.2⟩
    exact ⟨trivial, .checkValueBase d1 d2 (fun hd => (ih3 hd hLoc ⟨cvt, ctv⟩).2)
      (fun hd => (ih4 hd hLoc ⟨ctv, cvt⟩).2)⟩
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    obtain ⟨cdv, d1⟩ := ih1 hLoc ⟨noNatEnvFor_lamDom h1 hin.1, cleanNoNatTerm_lamDom h1 hin.2.1⟩
    exact ⟨trivial, .checkValueLamSame (hNode ▸ h1) (hNode ▸ h2) d1 h4 h5
      (ih2 hLoc ⟨noNatEnvFor_push (noNatEnvFor_lamBody h1 hin.1) ⟨cdv, trivial⟩,
        cleanNoNatTerm_lamBody h1 hin.2.1,
        noNatEnvFor_push (noNatEnvFor_piBody h2 hin.2.2.1) ⟨cdv, trivial⟩,
        cleanNoNatTerm_piBody h2 hin.2.2.2⟩).2⟩
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨noNatEnvFor_lamDom h1 hin.1, cleanNoNatTerm_lamDom h1 hin.2.1⟩
    have d2 := (ih2 hLoc cdt).2
    obtain ⟨cdv, d3⟩ := ih3 hLoc ⟨noNatEnvFor_lamDom h1 hin.1, cleanNoNatTerm_lamDom h1 hin.2.1⟩
    obtain ⟨cbv, d4⟩ := ih4 hLoc ⟨noNatEnvFor_piDom h2 hin.2.2.1, cleanNoNatTerm_piDom h2 hin.2.2.2⟩
    exact ⟨trivial, .checkValueLamDiff (hNode ▸ h1) (hNode ▸ h2) h3 d1 d2 d3 d4
      (fun hd => (ih5 hd hLoc ⟨cdv, cbv⟩).2) (fun hd => (ih6 hd hLoc ⟨cbv, cdv⟩).2) h10 h11
      (ih7 hLoc ⟨noNatEnvFor_push (noNatEnvFor_lamBody h1 hin.1) ⟨cdv, trivial⟩,
        cleanNoNatTerm_lamBody h1 hin.2.1,
        noNatEnvFor_push (noNatEnvFor_piBody h2 hin.2.2.1) ⟨cdv, trivial⟩,
        cleanNoNatTerm_piBody h2 hin.2.2.2⟩).2⟩

mutual
private theorem noNatVal_world_imp {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hNode : W₁.node = W₂.node) (hNatOp : W₁.natOp = W₂.natOp)
    (hAuth : ∀ n, S_drop n = false → (W₁.authorized n ↔ W₂.authorized n))
    (hSK : StringKnownClean W₁ S_drop → StringKnownClean W₂ S_drop)
    (hNK : NatKnownClean W₁ S_drop → NatKnownClean W₂ S_drop) :
    ∀ v : CVal, NoNatVal W₁ S_drop F_ok v → NoNatVal W₂ S_drop F_ok v
  | .neutral hd args, h =>
    ⟨noNatHead_world_imp hNode hNatOp hAuth hSK hNK hd h.1,
     noNatSpine_world_imp hNode hNatOp hAuth hSK hNK args h.2⟩
  | .lam d (.mk _ cs) b, h =>
    have hT : ∀ e, CleanNoNatTerm W₁ S_drop F_ok e → CleanNoNatTerm W₂ S_drop F_ok e :=
      fun e ⟨⟨hc1, hc2, hc3⟩, hn1, hn2, hn3⟩ =>
        ⟨⟨by simpa [hNode] using hc1, by simpa [hNode] using hc2,
          fun hs => hSK (hc3 (by simpa [hNode] using hs))⟩,
         by simpa [hNode] using hn1, by simpa [hNode] using hn2,
         fun ⟨c, hct, hop, hau⟩ =>
           have hct1 : CTermNames W₁.node e c := by simpa [hNode] using hct
           hn3 ⟨c, hct1, by simpa [hNatOp] using hop, (hAuth c (hc1 c hct1)).mpr hau⟩⟩
    ⟨hT d h.1, hT b h.2.1,
     noNatCells_world_imp hNode hNatOp hAuth hSK hNK _ _
       (fun _ hna hav => hna ((avoids_world_eq hNode).mp hav)) 0 cs h.2.2.1,
     noNatCells_world_imp hNode hNatOp hAuth hSK hNK _ _
       (fun _ hna hav => hna ((avoids_world_eq hNode).mp hav)) 0 cs h.2.2.2⟩
  | .pi d (.mk _ cs) b, h =>
    have hT : ∀ e, CleanNoNatTerm W₁ S_drop F_ok e → CleanNoNatTerm W₂ S_drop F_ok e :=
      fun e ⟨⟨hc1, hc2, hc3⟩, hn1, hn2, hn3⟩ =>
        ⟨⟨by simpa [hNode] using hc1, by simpa [hNode] using hc2,
          fun hs => hSK (hc3 (by simpa [hNode] using hs))⟩,
         by simpa [hNode] using hn1, by simpa [hNode] using hn2,
         fun ⟨c, hct, hop, hau⟩ =>
           have hct1 : CTermNames W₁.node e c := by simpa [hNode] using hct
           hn3 ⟨c, hct1, by simpa [hNatOp] using hop, (hAuth c (hc1 c hct1)).mpr hau⟩⟩
    ⟨hT d h.1, hT b h.2.1,
     noNatCells_world_imp hNode hNatOp hAuth hSK hNK _ _
       (fun _ hna hav => hna ((avoids_world_eq hNode).mp hav)) 0 cs h.2.2.1,
     noNatCells_world_imp hNode hNatOp hAuth hSK hNK _ _
       (fun _ hna hav => hna ((avoids_world_eq hNode).mp hav)) 0 cs h.2.2.2⟩
  | .lamType d (.mk _ cs) b, h =>
    have hT : ∀ e, CleanNoNatTerm W₁ S_drop F_ok e → CleanNoNatTerm W₂ S_drop F_ok e :=
      fun e ⟨⟨hc1, hc2, hc3⟩, hn1, hn2, hn3⟩ =>
        ⟨⟨by simpa [hNode] using hc1, by simpa [hNode] using hc2,
          fun hs => hSK (hc3 (by simpa [hNode] using hs))⟩,
         by simpa [hNode] using hn1, by simpa [hNode] using hn2,
         fun ⟨c, hct, hop, hau⟩ =>
           have hct1 : CTermNames W₁.node e c := by simpa [hNode] using hct
           hn3 ⟨c, hct1, by simpa [hNatOp] using hop, (hAuth c (hc1 c hct1)).mpr hau⟩⟩
    ⟨noNatVal_world_imp hNode hNatOp hAuth hSK hNK d h.1, hT b h.2.1,
     noNatCells_world_imp hNode hNatOp hAuth hSK hNK _ _
       (fun _ hna hav => hna ((avoids_world_eq hNode).mp hav)) 0 cs h.2.2⟩
  | .sort _, h => h
  | .nat _, h => hNK h
  | .str _, h => h
  | .unused, h => h

private theorem noNatHead_world_imp {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hNode : W₁.node = W₂.node) (hNatOp : W₁.natOp = W₂.natOp)
    (hAuth : ∀ n, S_drop n = false → (W₁.authorized n ↔ W₂.authorized n))
    (hSK : StringKnownClean W₁ S_drop → StringKnownClean W₂ S_drop)
    (hNK : NatKnownClean W₁ S_drop → NatKnownClean W₂ S_drop) :
    ∀ hd : CHead, NoNatHead W₁ S_drop F_ok hd → NoNatHead W₂ S_drop F_ok hd
  | .rigid _ ty, h => noNatVal_world_imp hNode hNatOp hAuth hSK hNK ty h
  | .loc _ _ ty _, h =>
    ⟨h.1, noNatVal_world_imp hNode hNatOp hAuth hSK hNK ty h.2.1, fun e he =>
      let ⟨⟨hc1, hc2, hc3⟩, hn1, hn2, hn3⟩ := h.2.2 e he
      ⟨⟨by simpa [hNode] using hc1, by simpa [hNode] using hc2,
        fun hs => hSK (hc3 (by simpa [hNode] using hs))⟩,
       by simpa [hNode] using hn1, by simpa [hNode] using hn2,
       fun ⟨c, hct, hop, hau⟩ =>
         have hct1 : CTermNames W₁.node e c := by simpa [hNode] using hct
         hn3 ⟨c, hct1, by simpa [hNatOp] using hop, (hAuth c (hc1 c hct1)).mpr hau⟩⟩⟩
  | .const n _ _, h => ⟨h.1, by simpa [hNatOp, hAuth n h.1] using h.2⟩
  | .proj _ _ recv, h => ⟨h.1, noNatVal_world_imp hNode hNatOp hAuth hSK hNK recv h.2⟩
  | .stuck fn, h => noNatVal_world_imp hNode hNatOp hAuth hSK hNK fn h

private theorem noNatSpine_world_imp {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hNode : W₁.node = W₂.node) (hNatOp : W₁.natOp = W₂.natOp)
    (hAuth : ∀ n, S_drop n = false → (W₁.authorized n ↔ W₂.authorized n))
    (hSK : StringKnownClean W₁ S_drop → StringKnownClean W₂ S_drop)
    (hNK : NatKnownClean W₁ S_drop → NatKnownClean W₂ S_drop) :
    ∀ sp : List CVal, NoNatSpine W₁ S_drop F_ok sp → NoNatSpine W₂ S_drop F_ok sp
  | [], _ => trivial
  | a :: rest, h => ⟨noNatVal_world_imp hNode hNatOp hAuth hSK hNK a h.1,
      noNatSpine_world_imp hNode hNatOp hAuth hSK hNK rest h.2⟩

private theorem noNatCells_world_imp {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hNode : W₁.node = W₂.node) (hNatOp : W₁.natOp = W₂.natOp)
    (hAuth : ∀ n, S_drop n = false → (W₁.authorized n ↔ W₂.authorized n))
    (hSK : StringKnownClean W₁ S_drop → StringKnownClean W₂ S_drop)
    (hNK : NatKnownClean W₁ S_drop → NatKnownClean W₂ S_drop)
    (P₁ P₂ : Nat → Prop) (hP : ∀ k, P₂ k → P₁ k) :
    ∀ (k : Nat) (cs : List (Option CVal)),
      NoNatCellsFor W₁ S_drop F_ok P₁ k cs → NoNatCellsFor W₂ S_drop F_ok P₂ k cs
  | _, [], _ => trivial
  | k, none :: rest, h => noNatCells_world_imp hNode hNatOp hAuth hSK hNK P₁ P₂ hP (k + 1) rest h
  | k, some a :: rest, h =>
    ⟨fun hp => noNatVal_world_imp hNode hNatOp hAuth hSK hNK a (h.1 (hP k hp)),
     noNatCells_world_imp hNode hNatOp hAuth hSK hNK P₁ P₂ hP (k + 1) rest h.2⟩
end

theorem noNatInputs_world_imp {W₁ W₂ : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hNode : W₁.node = W₂.node) (hNatOp : W₁.natOp = W₂.natOp)
    (hAuth : ∀ n, S_drop n = false → (W₁.authorized n ↔ W₂.authorized n))
    (hSK : StringKnownClean W₁ S_drop → StringKnownClean W₂ S_drop)
    (hNK : NatKnownClean W₁ S_drop → NatKnownClean W₂ S_drop)
    {f : Form} (h : NoNatInputs W₁ S_drop F_ok f) : NoNatInputs W₂ S_drop F_ok f := by
  have hSame := noNatVal_world_imp (F_ok := F_ok) hNode hNatOp hAuth hSK hNK
  have hH := noNatHead_world_imp (F_ok := F_ok) hNode hNatOp hAuth hSK hNK
  have hS := noNatSpine_world_imp (F_ok := F_ok) hNode hNatOp hAuth hSK hNK
  have hT : ∀ e, CleanNoNatTerm W₁ S_drop F_ok e → CleanNoNatTerm W₂ S_drop F_ok e :=
    fun e ⟨⟨hc1, hc2, hc3⟩, hn1, hn2, hn3⟩ =>
      ⟨⟨by simpa [hNode] using hc1, by simpa [hNode] using hc2,
        fun hs => hSK (hc3 (by simpa [hNode] using hs))⟩,
       by simpa [hNode] using hn1, by simpa [hNode] using hn2,
       fun ⟨c, hct, hop, hau⟩ =>
         have hct1 : CTermNames W₁.node e c := by simpa [hNode] using hct
         hn3 ⟨c, hct1, by simpa [hNatOp] using hop, (hAuth c (hc1 c hct1)).mpr hau⟩⟩
  have hE : ∀ e σ, NoNatEnvFor W₁ S_drop F_ok e σ → NoNatEnvFor W₂ S_drop F_ok e σ := fun e σ hσ =>
    noNatEnvFor_iff.mpr fun i a hc hna =>
      hSame a ((noNatEnvFor_iff.mp hσ) i a hc (fun hav => hna ((avoids_world_eq hNode).mp hav)))
  have hEB : ∀ b σ, NoNatEnvForBody W₁ S_drop F_ok b σ → NoNatEnvForBody W₂ S_drop F_ok b σ := fun b σ hσ =>
    noNatEnvForBody_iff.mpr fun i a hc hna =>
      hSame a ((noNatEnvForBody_iff.mp hσ) i a hc (fun hav => hna ((avoids_world_eq hNode).mp hav)))
  cases f with
  | eval σ e _ => exact ⟨hE e σ h.1, hT e h.2⟩
  | apply f a _ => exact ⟨hSame f h.1, hSame a h.2⟩
  | applySpine f args _ => exact ⟨hSame f h.1, hS args h.2⟩
  | project s _ _ _ => exact ⟨hSame s h.1, h.2⟩
  | strList _ _ _ => exact h
  | strCtor _ _ => exact h
  | stringType _ _ _ => exact h
  | asNat v _ => exact hSame v h
  | whnf v _ => exact hSame v h
  | step v _ => exact hSame v h
  | iotaK _ _ _ m _ => exact ⟨h.1, hSame m h.2⟩
  | iotaEta _ m _ => exact ⟨h.1, hSame m h.2⟩
  | iotaLit m _ => exact hSame m h
  | iotaCheck _ _ _ _ pre m => exact ⟨h.1, hS pre h.2.1, hSame m h.2.2⟩
  | quotCheck _ _ pre m => exact ⟨h.1, hS pre h.2.1, hSame m h.2.2⟩
  | kCtor _ _ m _ => exact ⟨h.1, hSame m h.2⟩
  | structEta _ m _ => exact ⟨h.1, hSame m h.2⟩
  | etaProp ty _ _ targs _ => exact ⟨hSame ty h.1, h.2.1, hS targs h.2.2⟩
  | etaFields m _ _ _ acc _ => exact ⟨hSame m h.1, h.2.1, hSame acc h.2.2⟩
  | proofOnly _ _ targs => exact ⟨h.1, hS targs h.2⟩
  | fieldsProofs T => exact hSame T h
  | instMany T args _ => exact ⟨hSame T h.1, hS args h.2⟩
  | majorPremise _ _ pre _ => exact ⟨h.1, hS pre h.2⟩
  | sameFamily a e => exact ⟨hSame a h.1, hSame e h.2⟩
  | convArgs xs ys => exact ⟨hS xs h.1, hS ys h.2⟩
  | conv x y => exact ⟨hSame x h.1, hSame y h.2⟩
  | bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
    exact ⟨hT d₁ h.1, hE d₁ σ₁ h.2.1, hT b₁ h.2.2.1, hEB b₁ σ₁ h.2.2.2.1,
      hT d₂ h.2.2.2.2.1, hE d₂ σ₂ h.2.2.2.2.2.1,
      hT b₂ h.2.2.2.2.2.2.1, hEB b₂ σ₂ h.2.2.2.2.2.2.2.1,
      hSame dx h.2.2.2.2.2.2.2.2⟩
  | cong x y => exact ⟨hSame x h.1, hSame y h.2⟩
  | congBody x y => exact ⟨hSame x h.1, hSame y h.2⟩
  | congArgs xs ys => exact ⟨hS xs h.1, hS ys h.2⟩
  | spines hd xs ys => exact ⟨hH hd h.1, hS xs h.2.1, hS ys h.2.2⟩
  | sigArg _ _ => exact h
  | teleArg T _ _ => exact hSame T h
  | etaConv x y => exact ⟨hSame x h.1, hSame y h.2⟩
  | etaConvFields x _ _ args => exact ⟨hSame x h.1, h.2.1, hS args h.2.2⟩
  | dom v _ => exact hSame v h
  | constType _ _ _ => exact h
  | headTy _ hd _ => exact hH hd h
  | infer _ σ e _ => exact ⟨hE e σ h.1, hT e h.2⟩
  | vtype _ v _ => exact hSame v h
  | inst p a _ => exact ⟨hSame p h.1, hSame a h.2⟩
  | spine _ k T args _ => exact ⟨hSame k h.1, hSame T h.2.1, hS args h.2.2⟩
  | level T _ => exact hSame T h
  | isProp T _ => exact hSame T h
  | propGuard _ D => exact hSame D h
  | projProp _ st _ => exact hSame st h
  | projType _ s st _ _ _ => exact ⟨hSame s h.1, hSame st h.2.1, h.2.2⟩
  | projFields s _ _ _ _ T _ => exact ⟨hSame s h.1, h.2.1, hSame T h.2.2⟩
  | checkValue _ σ v t => exact ⟨hE v σ h.1, hT v h.2.1, hE t σ h.2.2.1, hT t h.2.2.2⟩

/-- **Usage-conditional `KnownClean` strengthening (`derives_strengthen_cond`):**
strengthens `Derives W Δ f` to `Derives W' Δ₀ (maskForm W' S_drop F_ok f)` whenever EITHER
`KnownClean W' S_drop` holds OR kept rows / locals / inputs are free of `.Nat` literals, `.Str`
literals, and authorized native `Nat` operations. -/
theorem derives_strengthen_cond
    {W' W : World} {S_drop : U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W' W S_drop)
    {Δ Δ₀ : Ctx} {f : Form} (h : Derives W Δ f)
    (hLoc : LocalsSubClosed W' S_drop F_ok Δ₀ Δ)
    (hin : CleanInputs W' S_drop F_ok f)
    (hCond : KnownClean W' S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop F_ok Δ ∧ NoNatInputs W S_drop F_ok f ∧
       (∀ lid l, Δ₀.locals lid = some l → F_ok l.index →
          NoNatVal W' S_drop F_ok l.ty ∧ (∀ e, l.value = some e → CleanNoNatTerm W' S_drop F_ok e)))) :
    CleanOutputs W' S_drop F_ok f ∧ Derives W' Δ₀ (maskForm W' S_drop F_ok f) := by
  rcases hCond with hKnown | ⟨hNoNatW, hNoNatLoc, hNoNatIn, hNoNatLoc0⟩
  · exact derives_strengthen_stage1 hSub hKnown h hLoc hin
  · -- Step 1: Drop dropped Nat/Bool known slots in `W → dropNatKnownWorld W S_drop`
    have hD1 : Derives (dropNatKnownWorld W S_drop) Δ f :=
      (derives_swap_nat_known (W₁ := W) (W₂ := dropNatKnownWorld W S_drop) rfl rfl rfl rfl
        (fun n hfn => ⟨fun hn => option_filter_not_eq_some.mpr ⟨hn, hfn⟩,
          fun hz => option_filter_not_eq_some.mpr ⟨hz, hfn⟩,
          fun hs => option_filter_not_eq_some.mpr ⟨hs, hfn⟩⟩)
        hNoNatW h hNoNatLoc hNoNatIn).2
    -- Step 2: Apply existing `derives_strengthen_stage1` on `dropNatKnownWorld`
    have hSub1 := worldSubClosed_dropNatKnown hSub
    have hKnown1 := knownClean_dropNatKnownWorld W' S_drop
    have hLoc1 : LocalsSubClosed (dropNatKnownWorld W' S_drop) S_drop F_ok Δ₀ Δ :=
      ⟨hLoc.depth_eq, hLoc.params_eq, hLoc.scope_eq, hLoc.unsafe_eq, hLoc.partial_eq, hLoc.context_eq,
       fun lid l hl hf => by rw [maskLocal_dropNatKnown_eq]; exact hLoc.index_closed lid l hl hf,
       fun lid l hl hf => (clean_dropNatKnown_iff W' S_drop F_ok).1 _ |>.mpr (hLoc.clean_ty lid l hl hf),
       fun lid l e hl hf hv => hLoc.clean_val lid l e hl hf hv⟩
    have hin1 : CleanInputs (dropNatKnownWorld W' S_drop) S_drop F_ok f :=
      (cleanInputs_dropNatKnown_iff W' S_drop F_ok f).mpr hin
    obtain ⟨hout1, hD'1⟩ := derives_strengthen_stage1 hSub1 hKnown1 hD1 hLoc1 hin1
    rw [cleanOutputs_dropNatKnown_iff] at hout1
    rw [maskForm_dropNatKnown_eq] at hD'1
    -- Step 3: Restore LIVE `W'.known` via `derives_swap_nat_known` on `dropNatKnownWorld W' S_drop → W'`
    have hNoNatW' : CleanNoNatWorld (dropNatKnownWorld W' S_drop) S_drop := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro n d m hd _ hce
        exact hSub.row_closed n d m hd (cRowEdge_dropNatKnown_imp hce)
      · intro n d hd hfn
        have hdW : W.decl n = some d := (hSub.decl_clean n hfn).symm.trans hd
        have h1 := hNoNatW.2.1 n d hdW hfn
        have hcTy := hSub.decl_ty_clean n d hd
        refine ⟨hcTy, ?_, ?_, ?_⟩
        · simpa [dropNatKnownWorld, hSub.node_eq] using h1.2.1
        · simpa [dropNatKnownWorld, hSub.node_eq] using h1.2.2.1
        · rintro ⟨c, hct, hop, hau⟩
          have hct' : CTermNames W'.node d.ty c := hct
          exact h1.2.2.2 ⟨c, by simpa [hSub.node_eq] using hct',
            by simpa [dropNatKnownWorld, hSub.natOp_eq] using hop,
            (hSub.authorized_clean c (hcTy.1 c hct')).mp hau⟩
      · intro n d val hints hd hfn hs hk
        have hdW : W.decl n = some d := (hSub.decl_clean n hfn).symm.trans hd
        have h1 := hNoNatW.2.2.1 n d val hints hdW hfn hs hk
        have hcVal := hSub.decl_def_clean n d val hints hd hs hk
        refine ⟨hcVal, ?_, ?_, ?_⟩
        · simpa [dropNatKnownWorld, hSub.node_eq] using h1.2.1
        · simpa [dropNatKnownWorld, hSub.node_eq] using h1.2.2.1
        · rintro ⟨c, hct, hop, hau⟩
          have hct' : CTermNames W'.node val c := hct
          exact h1.2.2.2 ⟨c, by simpa [hSub.node_eq] using hct',
            by simpa [dropNatKnownWorld, hSub.natOp_eq] using hop,
            (hSub.authorized_clean c (hcVal.1 c hct')).mp hau⟩
      · intro n d np ni nm nmin rules k ind r hd hfn hk hr
        have hdW : W.decl n = some d := (hSub.decl_clean n hfn).symm.trans hd
        have h1 := hNoNatW.2.2.2.1 n d np ni nm nmin rules k ind r hdW hfn hk hr
        have hcRhs := hSub.decl_rec_clean n d np ni nm nmin rules k ind r hd hk hr
        refine ⟨hcRhs, ?_, ?_, ?_⟩
        · simpa [dropNatKnownWorld, hSub.node_eq] using h1.2.1
        · simpa [dropNatKnownWorld, hSub.node_eq] using h1.2.2.1
        · rintro ⟨c, hct, hop, hau⟩
          have hct' : CTermNames W'.node r.rhs c := hct
          exact h1.2.2.2 ⟨c, by simpa [hSub.node_eq] using hct',
            by simpa [dropNatKnownWorld, hSub.natOp_eq] using hop,
            (hSub.authorized_clean c (hcRhs.1 c hct')).mp hau⟩
      · intro n hfn
        simpa [dropNatKnownWorld, hSub.natOp_eq, hSub.authorized_clean n hfn] using hNoNatW.2.2.2.2 n hfn
    have hNatCleanDrop : NatKnownClean (dropNatKnownWorld W' S_drop) S_drop :=
      ⟨fun _ hn => (option_filter_not_eq_some.mp hn.1).2,
       fun _ hz => (option_filter_not_eq_some.mp hz.1).2,
       fun _ hs => (option_filter_not_eq_some.mp hs.1).2⟩
    have hNatCleanW' : NatKnownClean W' S_drop :=
      ⟨fun n hn => (by rcases hn.2 with ⟨d, hd, _⟩; cases hS : S_drop n with | false => rfl | true => rw [hSub.decl_new n hS] at hd; cases hd),
       fun n hz => (by rcases hz.2 with ⟨d, hd, _⟩; cases hS : S_drop n with | false => rfl | true => rw [hSub.decl_new n hS] at hd; cases hd),
       fun n hs => (by rcases hs.2 with ⟨d, hd, _⟩; cases hS : S_drop n with | false => rfl | true => rw [hSub.decl_new n hS] at hd; cases hd)⟩
    have hNoNatLoc0' : NoNatLocals (dropNatKnownWorld W' S_drop) S_drop F_ok Δ₀ :=
      fun lid l hl hf =>
        ⟨noNatVal_world_imp (W₁ := W') (W₂ := dropNatKnownWorld W' S_drop) rfl rfl (fun _ _ => Iff.rfl) id
          (fun _ => hNatCleanDrop) _ (hNoNatLoc0 lid l hl hf).1,
         fun e he => (hNoNatLoc0 lid l hl hf).2 e he⟩
    have hNoNatInW' : NoNatInputs W' S_drop F_ok f :=
      noNatInputs_world_imp hSub.node_eq.symm hSub.natOp_eq.symm
        (fun n hfn => (hSub.authorized_clean n hfn).symm)
        (fun hsk => by unfold StringKnownClean at hsk ⊢; rwa [hSub.known_eq])
        (fun _ => hNatCleanW') hNoNatIn
    have hNoNatMask : NoNatInputs (dropNatKnownWorld W' S_drop) S_drop F_ok (maskForm W' S_drop F_ok f) :=
      noNatInputs_world_imp (W₁ := W') (W₂ := dropNatKnownWorld W' S_drop) rfl rfl (fun _ _ => Iff.rfl) id
        (fun _ => hNatCleanDrop) (noNatInputs_maskForm hNoNatInW')
    have hD' : Derives W' Δ₀ (maskForm W' S_drop F_ok f) :=
      (derives_swap_nat_known (W₁ := dropNatKnownWorld W' S_drop) (W₂ := W') rfl rfl rfl rfl
        (fun n _ => ⟨fun hn => (option_filter_not_eq_some.mp hn).1,
          fun hz => (option_filter_not_eq_some.mp hz).1,
          fun hs => (option_filter_not_eq_some.mp hs).1⟩)
        hNoNatW' hD'1 hNoNatLoc0' hNoNatMask).2
    exact ⟨hout1, hD'⟩

/-! ### 3. Direct Certificate Strengthening Helpers -/

/-- Strengthen a closed `NoLocals` type-formation + optional value-checking certificate from `W`
to `W' := maskWorld W S_drop` under usage-conditional `KnownClean`. -/
theorem closedDeclDerives_strengthen_cond
    {W' W : World} {S_drop : U32 → Bool}
    (hSub : WorldSubClosed W' W S_drop)
    {Δ : Ctx} (hnl : NoLocals Δ)
    {ty : U32} {val : Option U32} {τ : CVal} {u : Lvl}
    (hTyClean : CleanTerm W' S_drop (fun _ => False) ty)
    (hValClean : ∀ v, val = some v → CleanTerm W' S_drop (fun _ => False) v)
    (hInf : Derives W Δ (.infer .full CEnv.empty ty τ))
    (hWhnf : Derives W Δ (.whnf τ (.sort u)))
    (hCheck : ∀ v, val = some v → Derives W Δ (.checkValue true CEnv.empty v ty))
    (hCond : KnownClean W' S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatTerm W ty ∧ (∀ v, val = some v → NoNatTerm W v))) :
    Derives W' Δ (.infer .full CEnv.empty ty (maskVal W' S_drop (fun _ => False) τ)) ∧
    Derives W' Δ (.whnf (maskVal W' S_drop (fun _ => False) τ) (.sort u)) ∧
    (∀ v, val = some v → Derives W' Δ (.checkValue true CEnv.empty v ty)) := by
  have hLocSub := localsSubClosed_noLocals (W' := W') (S_drop := S_drop) (F_ok := fun _ => False) hnl
  have hNoNatLoc : ∀ W₀ : World, NoNatLocals W₀ S_drop (fun _ => False) Δ :=
    fun _ lid l hl => by rw [hnl lid] at hl; cases hl
  have hTyCleanW : CleanTerm W S_drop (fun _ => False) ty :=
    ⟨by simpa [hSub.node_eq] using hTyClean.1, by simpa [hSub.node_eq] using hTyClean.2.1,
     fun hs => by unfold StringKnownClean; rw [← hSub.known_eq]; exact hTyClean.2.2 (by simpa [hSub.node_eq] using hs)⟩
  have hInfCond : KnownClean W' S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => False) Δ ∧
       NoNatInputs W S_drop (fun _ => False) (.infer .full CEnv.empty ty τ) ∧
       ∀ lid l, Δ.locals lid = some l → False →
         NoNatVal W' S_drop (fun _ => False) l.ty ∧
         ∀ e, l.value = some e → CleanNoNatTerm W' S_drop (fun _ => False) e) :=
    hCond.imp id fun ⟨hW, htyN, _⟩ =>
      ⟨hW, hNoNatLoc W, ⟨noNatEnvFor_empty _ _ _ _, hTyCleanW, htyN⟩, fun _ _ _ hf => hf.elim⟩
  obtain ⟨cτ, hInf'⟩ := derives_strengthen_cond hSub hInf hLocSub
    ⟨cleanEnvFor_empty _ _ _ _, hTyClean⟩ hInfCond
  have hWhnfCond : KnownClean W' S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => False) Δ ∧
       NoNatInputs W S_drop (fun _ => False) (.whnf τ (.sort u)) ∧
       ∀ lid l, Δ.locals lid = some l → False →
         NoNatVal W' S_drop (fun _ => False) l.ty ∧
         ∀ e, l.value = some e → CleanNoNatTerm W' S_drop (fun _ => False) e) :=
    hCond.imp id fun ⟨hW, htyN, _⟩ => by
      have cτNoNat : NoNatVal W S_drop (fun _ => False) τ :=
        (derives_swap_nat_known rfl rfl rfl rfl
          (fun _ _ => ⟨id, id, id⟩) hW hInf (hNoNatLoc W) ⟨noNatEnvFor_empty _ _ _ _, hTyCleanW, htyN⟩).1
      exact ⟨hW, hNoNatLoc W, cτNoNat, fun _ _ _ hf => hf.elim⟩
  have hWhnf' := (derives_strengthen_cond hSub hWhnf hLocSub cτ hWhnfCond).2
  refine ⟨by simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hInf',
          by simpa [maskForm, maskVal] using hWhnf',
          fun v hv => ?_⟩
  have hvClean := hValClean v hv
  have hvCleanW : CleanTerm W S_drop (fun _ => False) v :=
    ⟨by simpa [hSub.node_eq] using hvClean.1, by simpa [hSub.node_eq] using hvClean.2.1,
     fun hs => by unfold StringKnownClean; rw [← hSub.known_eq]; exact hvClean.2.2 (by simpa [hSub.node_eq] using hs)⟩
  have hCvCond : KnownClean W' S_drop ∨
      (CleanNoNatWorld W S_drop ∧ NoNatLocals W S_drop (fun _ => False) Δ ∧
       NoNatInputs W S_drop (fun _ => False) (.checkValue true CEnv.empty v ty) ∧
       ∀ lid l, Δ.locals lid = some l → False →
         NoNatVal W' S_drop (fun _ => False) l.ty ∧
         ∀ e, l.value = some e → CleanNoNatTerm W' S_drop (fun _ => False) e) :=
    hCond.imp id fun ⟨hW, htyN, hvalN⟩ =>
      ⟨hW, hNoNatLoc W,
       ⟨noNatEnvFor_empty _ _ _ _, ⟨hvCleanW, hvalN v hv⟩,
        noNatEnvFor_empty _ _ _ _, ⟨hTyCleanW, htyN⟩⟩,
       fun _ _ _ hf => hf.elim⟩
  have hCv' := (derives_strengthen_cond hSub (hCheck v hv) hLocSub
    ⟨cleanEnvFor_empty _ _ _ _, cleanEnvFor_empty _ _ _ _, hvClean, hTyClean⟩ hCvCond).2
  simpa [maskForm, maskEnv, maskCells, CEnv.empty] using hCv'

/-! ### 4. Occurrence-Indexed `Keep` Helpers -/

/-- Active name filter induced by an occurrence assignment `resOcc` and `Keep : Occurrence → Bool`. -/
def KeepName (resOcc : U32 → Option Leap.EndStatement.Occurrence)
    (Keep : Leap.EndStatement.Occurrence → Bool) (n : U32) : Bool :=
  match resOcc n with
  | some occ => Keep occ
  | none => false

/-- Complement drop filter `S_drop n := !KeepName resOcc Keep n`. -/
def dropOfKeep (resOcc : U32 → Option Leap.EndStatement.Occurrence)
    (Keep : Leap.EndStatement.Occurrence → Bool) (n : U32) : Bool :=
  !KeepName resOcc Keep n

theorem dropOfKeep_eq_false_iff {resOcc : U32 → Option Leap.EndStatement.Occurrence}
    {Keep : Leap.EndStatement.Occurrence → Bool} {n : U32} :
    dropOfKeep resOcc Keep n = false ↔ ∃ occ, resOcc n = some occ ∧ Keep occ = true := by
  unfold dropOfKeep KeepName
  cases h : resOcc n with
  | none => simp
  | some occ => simp

theorem dropOfKeep_eq_true_iff {resOcc : U32 → Option Leap.EndStatement.Occurrence}
    {Keep : Leap.EndStatement.Occurrence → Bool} {n : U32} :
    dropOfKeep resOcc Keep n = true ↔ ∀ occ, resOcc n = some occ → Keep occ = false := by
  unfold dropOfKeep KeepName
  cases h : resOcc n with
  | none => simp
  | some occ => simp


end Layered.Check
