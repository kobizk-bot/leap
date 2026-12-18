import Layered.Nbe.KnownTransport

/-!
# Literal-free modes of `Derives`

A gate selects the literal kinds (`Nat`, `String`) a derivation must not reach. `LitTerm`, `LitVal` and
`LitEnv` say a term DAG, a value or an environment holds no literal of a gated kind; `LitInputs` and
`LitOutputs` lift them to the inputs and outputs of each judgment form, with the same modes as the
strengthening (`Layered.Check.CleanInputs`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-- The literal kinds a derivation must not reach. -/
structure LitGate where
  nat : Bool
  str : Bool

/-- Term DAG `e` reaches a literal of a gated kind. -/
inductive TermHasLit (node : Std.U32 → Option expr_ast.Node) (g : LitGate) : Std.U32 → Prop where
  | nat {e k} : g.nat = true → node e = some (.Nat k) → TermHasLit node g e
  | str {e s} : g.str = true → node e = some (.Str s) → TermHasLit node g e
  | projRecv {e owner idx recv} : node e = some (.Proj owner idx recv) →
      TermHasLit node g recv → TermHasLit node g e
  | appL {e f a} : node e = some (.App f a) → TermHasLit node g f → TermHasLit node g e
  | appR {e f a} : node e = some (.App f a) → TermHasLit node g a → TermHasLit node g e
  | lamDom {e d b} : node e = some (.Lam d b) → TermHasLit node g d → TermHasLit node g e
  | lamBody {e d b} : node e = some (.Lam d b) → TermHasLit node g b → TermHasLit node g e
  | piDom {e d b} : node e = some (.Pi d b) → TermHasLit node g d → TermHasLit node g e
  | piBody {e d b} : node e = some (.Pi d b) → TermHasLit node g b → TermHasLit node g e
  | letTy {e t v b} : node e = some (.Let t v b) → TermHasLit node g t → TermHasLit node g e
  | letVal {e t v b} : node e = some (.Let t v b) → TermHasLit node g v → TermHasLit node g e
  | letBody {e t v b} : node e = some (.Let t v b) → TermHasLit node g b → TermHasLit node g e

/-- Term DAG `e` reaches the free variable `i`. -/
inductive TermFree (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Nat → Prop where
  | free {e fv} : node e = some (.Free fv) → TermFree node e fv.val
  | projRecv {e owner idx recv i} : node e = some (.Proj owner idx recv) → TermFree node recv i → TermFree node e i
  | appL {e f a i} : node e = some (.App f a) → TermFree node f i → TermFree node e i
  | appR {e f a i} : node e = some (.App f a) → TermFree node a i → TermFree node e i
  | lamDom {e d b i} : node e = some (.Lam d b) → TermFree node d i → TermFree node e i
  | lamBody {e d b i} : node e = some (.Lam d b) → TermFree node b i → TermFree node e i
  | piDom {e d b i} : node e = some (.Pi d b) → TermFree node d i → TermFree node e i
  | piBody {e d b i} : node e = some (.Pi d b) → TermFree node b i → TermFree node e i
  | letTy {e t v b i} : node e = some (.Let t v b) → TermFree node t i → TermFree node e i
  | letVal {e t v b i} : node e = some (.Let t v b) → TermFree node v i → TermFree node e i
  | letBody {e t v b i} : node e = some (.Let t v b) → TermFree node b i → TermFree node e i

/-- Term DAG `e` holds no literal of a gated kind and reaches free variables in `F` only. -/
def LitTerm (W : World) (g : LitGate) (F : Nat → Prop) (e : Std.U32) : Prop :=
  ¬ TermHasLit W.node g e ∧ ∀ i, TermFree W.node e i → F i

mutual
def LitHead (W : World) (g : LitGate) (F : Nat → Prop) : CHead → Prop
  | .rigid _ ty => LitVal W g F ty
  | .loc _ idx ty val => F idx ∧ LitVal W g F ty ∧ ∀ e, val = some e → LitTerm W g F e
  | .const .. => True
  | .proj _ _ recv => LitVal W g F recv

def LitVal (W : World) (g : LitGate) (F : Nat → Prop) : CVal → Prop
  | .neutral h args => LitHead W g F h ∧ LitSpine W g F args
  | .lam d σ b => LitTerm W g F d ∧ LitTerm W g F b ∧ LitEnvFor W g F d σ ∧ LitEnvForBody W g F b σ
  | .pi d σ b => LitTerm W g F d ∧ LitTerm W g F b ∧ LitEnvFor W g F d σ ∧ LitEnvForBody W g F b σ
  | .lamType d σ b => LitVal W g F d ∧ LitTerm W g F b ∧ LitEnvForBody W g F b σ
  | .sort _ => True
  | .nat _ => g.nat = false
  | .str _ => g.str = false
  | .unused => True

def LitSpine (W : World) (g : LitGate) (F : Nat → Prop) : List CVal → Prop
  | [] => True
  | a :: rest => LitVal W g F a ∧ LitSpine W g F rest

def LitCellsFor (W : World) (g : LitGate) (F : Nat → Prop) (P : Nat → Prop) : Nat → List (Option CVal) → Prop
  | _, [] => True
  | k, none :: cs => LitCellsFor W g F P (k + 1) cs
  | k, some a :: cs => (P k → LitVal W g F a) ∧ LitCellsFor W g F P (k + 1) cs

/-- The cells of `σ` that term `e` reads hold no literal of a gated kind. -/
def LitEnvFor (W : World) (g : LitGate) (F : Nat → Prop) (e : Std.U32) : CEnv → Prop
  | .mk _ cs => LitCellsFor W g F (fun i => ¬ Avoids W e i) 0 cs

/-- The cells of `σ` that the body `b` of a binder reads hold no literal of a gated kind. -/
def LitEnvForBody (W : World) (g : LitGate) (F : Nat → Prop) (b : Std.U32) : CEnv → Prop
  | .mk _ cs => LitCellsFor W g F (fun i => ¬ Avoids W b (i + 1)) 0 cs
end

/-- Every row's type, definition value and recursor rule right-hand sides hold no literal of a gated kind. -/
def LitWorld (W : World) (g : LitGate) (F : Nat → Prop) : Prop :=
  ∀ n d, W.decl n = some d → LitTerm W g F d.ty ∧ (∀ v hints, d.kind = .Definition v hints → LitTerm W g F v) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, LitTerm W g F r.rhs

/-- The locals of a frame hold no literal of a gated kind. -/
def LitCtx (W : World) (g : LitGate) (F : Nat → Prop) (Δ : Ctx) : Prop :=
  ∀ lid l, Δ.locals lid = some l → F l.index → LitVal W g F l.ty ∧ ∀ e, l.value = some e → LitTerm W g F e

/-- The literal-free precondition on the inputs of a `Derives` judgment form. -/
def LitInputs (W : World) (g : LitGate) (F : Nat → Prop) : Form → Prop
  | .eval σ e _ => LitEnvFor W g F e σ ∧ LitTerm W g F e
  | .apply fn a _ => LitVal W g F fn ∧ LitVal W g F a
  | .applySpine fn args _ => LitVal W g F fn ∧ LitSpine W g F args
  | .project s _ _ _ => LitVal W g F s
  | .strList _ _ _ => g.str = false
  | .strCtor s _ => LitVal W g F s
  | .stringType _ s _ => LitVal W g F s
  | .asNat v _ => LitVal W g F v
  | .whnf v _ => LitVal W g F v
  | .step v _ => LitVal W g F v
  | .iotaK _ _ _ m _ => LitVal W g F m
  | .iotaEta _ m _ => LitVal W g F m
  | .iotaLit m _ => LitVal W g F m
  | .iotaCheck _ _ _ _ pre m => LitSpine W g F pre ∧ LitVal W g F m
  | .quotCheck _ _ pre m => LitSpine W g F pre ∧ LitVal W g F m
  | .kCtor _ _ m _ => LitVal W g F m
  | .structEta _ m _ => LitVal W g F m
  | .etaProp ty _ _ targs _ => LitVal W g F ty ∧ LitSpine W g F targs
  | .etaFields m _ _ _ acc _ => LitVal W g F m ∧ LitVal W g F acc
  | .proofOnly _ _ targs => LitSpine W g F targs
  | .fieldsProofs T => LitVal W g F T
  | .instMany T args _ => LitVal W g F T ∧ LitSpine W g F args
  | .majorPremise _ _ pre _ => LitSpine W g F pre
  | .sameFamily a e => LitVal W g F a ∧ LitVal W g F e
  | .convArgs xs ys => LitSpine W g F xs ∧ LitSpine W g F ys
  | .conv x y => LitVal W g F x ∧ LitVal W g F y
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      LitTerm W g F d₁ ∧ LitTerm W g F b₁ ∧ LitEnvForBody W g F b₁ σ₁ ∧
      LitTerm W g F d₂ ∧ LitTerm W g F b₂ ∧ LitEnvForBody W g F b₂ σ₂ ∧
      LitVal W g F dx
  | .cong x y => LitVal W g F x ∧ LitVal W g F y
  | .congBody x y => LitVal W g F x ∧ LitVal W g F y
  | .congArgs xs ys => LitSpine W g F xs ∧ LitSpine W g F ys
  | .spines h xs ys => LitHead W g F h ∧ LitSpine W g F xs ∧ LitSpine W g F ys
  | .sigArg _ _ => True
  | .teleArg T _ _ => LitVal W g F T
  | .etaConv x y => LitVal W g F x ∧ LitVal W g F y
  | .etaConvFields x _ _ args => LitVal W g F x ∧ LitSpine W g F args
  | .etaConvUnder x y t => LitVal W g F x ∧ LitVal W g F y ∧ LitVal W g F t
  | .dom v _ => LitVal W g F v
  | .constType _ _ _ => True
  | .headTy _ h _ => LitHead W g F h
  | .infer _ σ e _ => LitEnvFor W g F e σ ∧ LitTerm W g F e
  | .vtype _ v _ => LitVal W g F v
  | .inst p a _ => LitVal W g F p ∧ LitVal W g F a
  | .spine _ c T args _ => LitVal W g F c ∧ LitVal W g F T ∧ LitSpine W g F args
  | .level T _ => LitVal W g F T
  | .isProp T _ => LitVal W g F T
  | .propGuard _ D => LitVal W g F D
  | .projProp _ st _ => LitVal W g F st
  | .projType _ s st _ _ _ => LitVal W g F s ∧ LitVal W g F st
  | .projFields s _ _ _ _ T _ => LitVal W g F s ∧ LitVal W g F T
  | .checkValue _ σ v t =>
      LitEnvFor W g F v σ ∧ LitEnvFor W g F t σ ∧
      LitTerm W g F v ∧ LitTerm W g F t

/-- The literal-free postcondition on the outputs of a `Derives` judgment form. -/
def LitOutputs (W : World) (g : LitGate) (F : Nat → Prop) : Form → Prop
  | .eval _ _ v => LitVal W g F v
  | .apply _ _ r => LitVal W g F r
  | .applySpine _ _ r => LitVal W g F r
  | .project _ _ _ r => LitVal W g F r
  | .strList _ _ r => LitVal W g F r
  | .strCtor _ r => LitVal W g F r
  | .stringType _ _ τ => LitVal W g F τ
  | .asNat _ _ => g.nat = false
  | .whnf _ r => LitVal W g F r
  | .step _ r => LitVal W g F r
  | .iotaK _ _ _ _ m' => LitVal W g F m'
  | .iotaEta _ _ m' => LitVal W g F m'
  | .iotaLit _ m' => LitVal W g F m'
  | .iotaCheck .. => True
  | .quotCheck .. => True
  | .kCtor _ _ _ c => LitVal W g F c
  | .structEta _ _ r => LitVal W g F r
  | .etaProp .. => True
  | .etaFields _ _ _ _ _ r => LitVal W g F r
  | .proofOnly .. => True
  | .fieldsProofs .. => True
  | .instMany _ _ R => LitVal W g F R
  | .majorPremise _ _ _ D => LitVal W g F D
  | .sameFamily .. => True
  | .convArgs .. => True
  | .conv .. => True
  | .bodiesTyped .. => True
  | .cong .. => True
  | .congBody .. => True
  | .congArgs .. => True
  | .spines .. => True
  | .sigArg .. => True
  | .teleArg .. => True
  | .etaConv .. => True
  | .etaConvFields .. => True
  | .etaConvUnder .. => True
  | .dom _ D => LitVal W g F D
  | .constType _ _ T => LitVal W g F T
  | .headTy _ _ τ => LitVal W g F τ
  | .infer _ _ _ τ => LitVal W g F τ
  | .vtype _ _ τ => LitVal W g F τ
  | .inst _ _ τ => LitVal W g F τ
  | .spine _ _ _ _ τ => LitVal W g F τ
  | .level .. => True
  | .isProp .. => True
  | .propGuard .. => True
  | .projProp .. => True
  | .projType _ _ _ _ _ τ => LitVal W g F τ
  | .projFields _ _ _ _ _ _ R => LitVal W g F R
  | .checkValue .. => True

section Lemmas
variable {W : World} {g : LitGate} {F : Nat → Prop}

/-- Every cell of `σ` holds no literal of a gated kind. -/
def LitEnv (W : World) (g : LitGate) (F : Nat → Prop) : CEnv → Prop
  | .mk _ cs => LitCellsFor W g F (fun _ => True) 0 cs

theorem avoids_world_eq_lit {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e : Std.U32} {i : Nat} :
    Avoids W₁ e i ↔ Avoids W₂ e i :=
  ⟨Avoids.of_node hn.symm, Avoids.of_node hn⟩

theorem litCellsFor_iff {W : World} {g : LitGate} {F : Nat → Prop}
    {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
    LitCellsFor W g F P k cs ↔
      ∀ i v, cs[i]? = some (some v) → P (k + i) → LitVal W g F v
  | k, [] => by simp [LitCellsFor]
  | k, none :: cs => by
    simp only [LitCellsFor, litCellsFor_iff]
    constructor
    · intro h i v hg hp
      cases i with
      | zero => simp at hg
      | succ i => exact h i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h i v hg hp
      exact h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
  | k, some a :: cs => by
    simp only [LitCellsFor, litCellsFor_iff]
    constructor
    · rintro ⟨ha, hcs⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hcs i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

theorem litEnvFor_iff {W : World} {g : LitGate} {F : Nat → Prop}
    {e : Std.U32} {σ : CEnv} :
    LitEnvFor W g F e σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W e i → LitVal W g F v := by
  cases σ with | mk s cs =>
  simp only [LitEnvFor, litCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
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

theorem litEnvForBody_iff {W : World} {g : LitGate} {F : Nat → Prop}
    {b : Std.U32} {σ : CEnv} :
    LitEnvForBody W g F b σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W b (i + 1) → LitVal W g F v := by
  cases σ with | mk s cs =>
  simp only [LitEnvForBody, litCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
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

theorem litEnv_empty (W : World) (g : LitGate) (F : Nat → Prop) :
    LitEnv W g F CEnv.empty := trivial

theorem litEnvFor_empty (W : World) (g : LitGate) (F : Nat → Prop) (e : Std.U32) :
    LitEnvFor W g F e CEnv.empty := trivial

theorem litEnvFor_of_isRoot {W : World} {g : LitGate} {F : Nat → Prop}
    {e : Std.U32} {σ : CEnv} {ps : List Std.U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    LitEnvFor W g F e σ := by
  cases σ with | mk s cs =>
  have : cs = [] := h.1
  subst this; trivial

theorem litEnvFor_of_litEnv {W : World} {g : LitGate} {F : Nat → Prop}
    {e : Std.U32} {σ : CEnv} (h : LitEnv W g F σ) :
    LitEnvFor W g F e σ := by
  cases σ with | mk s cs =>
  rw [LitEnv, litCellsFor_iff] at h
  rw [LitEnvFor, litCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem litEnvForBody_of_litEnv {W : World} {g : LitGate} {F : Nat → Prop}
    {b : Std.U32} {σ : CEnv} (h : LitEnv W g F σ) :
    LitEnvForBody W g F b σ := by
  cases σ with | mk s cs =>
  rw [LitEnv, litCellsFor_iff] at h
  rw [LitEnvForBody, litCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem litEnvFor_bound {W : World} {g : LitGate} {F : Nat → Prop}
    {e idx : Std.U32} {σ : CEnv} {v : CVal}
    (h1 : W.node e = some (.Bound idx)) (h2 : σ.cell idx.val = some v)
    (hσ : LitEnvFor W g F e σ) :
    LitVal W g F v :=
  (litEnvFor_iff.mp hσ) idx.val v h2 fun hav => by
    cases hav with
    | bound hb hne => rw [h1] at hb; cases hb; exact hne rfl
    | _ => simp_all

theorem litEnvFor_appL {W : World} {g : LitGate} {F : Nat → Prop}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F f σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb hf _ => rw [h1] at hb; cases hb; exact hf
      | _ => simp_all)

theorem litEnvFor_appR {W : World} {g : LitGate} {F : Nat → Prop}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F a σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb _ ha => rw [h1] at hb; cases hb; exact ha
      | _ => simp_all)

theorem litEnvFor_lamDom {W : World} {g : LitGate} {F : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F d σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem litEnvFor_lamBody {W : World} {g : LitGate} {F : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : LitEnvFor W g F e σ) : LitEnvForBody W g F b σ :=
  litEnvForBody_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem litEnvFor_piDom {W : World} {g : LitGate} {F : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F d σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem litEnvFor_piBody {W : World} {g : LitGate} {F : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : LitEnvFor W g F e σ) : LitEnvForBody W g F b σ :=
  litEnvForBody_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem litEnvFor_letTy {W : World} {g : LitGate} {F : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F t σ :=
  litEnvFor_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb ht _ _ => rw [h1] at hb; cases hb; exact ht
      | _ => simp_all)

theorem litEnvFor_letVal {W : World} {g : LitGate} {F : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F v σ :=
  litEnvFor_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ hv _ => rw [h1] at hb; cases hb; exact hv
      | _ => simp_all)

theorem litEnvFor_letBody {W : World} {g : LitGate} {F : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : LitEnvFor W g F e σ) : LitEnvForBody W g F b σ :=
  litEnvForBody_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem litEnvFor_projRecv {W : World} {g : LitGate} {F : Nat → Prop}
    {e owner idx s : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Proj owner idx s))
    (hσ : LitEnvFor W g F e σ) : LitEnvFor W g F s σ :=
  litEnvFor_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | proj hb hs => rw [h1] at hb; cases hb; exact hs
      | _ => simp_all)

theorem litEnvFor_push {W : World} {g : LitGate} {F : Nat → Prop}
    {b : Std.U32} {σ : CEnv} {a : CVal}
    (hσ : LitEnvForBody W g F b σ) (ha : LitVal W g F a) :
    LitEnvFor W g F b (σ.push a) :=
  litEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero =>
      cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (litEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

theorem litEnvFor_agree {W₀ W : World} {g : LitGate} {F : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ' σ : CEnv}
    (ha : Agree W e σ' σ) (hσ : LitEnvFor W₀ g F e σ) :
    LitEnvFor W₀ g F e σ' :=
  litEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq_lit hn).mpr hav))
    exact (litEnvFor_iff.mp hσ) i v (heq.symm.trans hc) hna

theorem litEnvFor_agree_symm {W₀ W : World} {g : LitGate} {F : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ σ' : CEnv}
    (ha : Agree W e σ σ') (hσ : LitEnvFor W₀ g F e σ) :
    LitEnvFor W₀ g F e σ' :=
  litEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq_lit hn).mpr hav))
    exact (litEnvFor_iff.mp hσ) i v (heq.trans hc) hna

theorem litSpine_iff : ∀ {xs : List CVal}, LitSpine W g F xs ↔ ∀ x ∈ xs, LitVal W g F x
  | [] => by simp [LitSpine]
  | x :: xs => by rw [LitSpine, litSpine_iff]; simp

theorem LitTerm.app {e f a : Std.U32} (h : W.node e = some (.App f a)) (hl : LitTerm W g F e) :
    LitTerm W g F f ∧ LitTerm W g F a :=
  ⟨⟨fun h' => hl.1 (.appL h h'), fun i hi => hl.2 i (.appL h hi)⟩,
   ⟨fun h' => hl.1 (.appR h h'), fun i hi => hl.2 i (.appR h hi)⟩⟩

theorem LitTerm.lam {e d b : Std.U32} (h : W.node e = some (.Lam d b)) (hl : LitTerm W g F e) :
    LitTerm W g F d ∧ LitTerm W g F b :=
  ⟨⟨fun h' => hl.1 (.lamDom h h'), fun i hi => hl.2 i (.lamDom h hi)⟩,
   ⟨fun h' => hl.1 (.lamBody h h'), fun i hi => hl.2 i (.lamBody h hi)⟩⟩

theorem LitTerm.pi {e d b : Std.U32} (h : W.node e = some (.Pi d b)) (hl : LitTerm W g F e) :
    LitTerm W g F d ∧ LitTerm W g F b :=
  ⟨⟨fun h' => hl.1 (.piDom h h'), fun i hi => hl.2 i (.piDom h hi)⟩,
   ⟨fun h' => hl.1 (.piBody h h'), fun i hi => hl.2 i (.piBody h hi)⟩⟩

theorem LitTerm.letE {e t v b : Std.U32} (h : W.node e = some (.Let t v b)) (hl : LitTerm W g F e) :
    LitTerm W g F t ∧ LitTerm W g F v ∧ LitTerm W g F b :=
  ⟨⟨fun h' => hl.1 (.letTy h h'), fun i hi => hl.2 i (.letTy h hi)⟩,
   ⟨fun h' => hl.1 (.letVal h h'), fun i hi => hl.2 i (.letVal h hi)⟩,
   ⟨fun h' => hl.1 (.letBody h h'), fun i hi => hl.2 i (.letBody h hi)⟩⟩

theorem LitTerm.proj {e s : Std.U32} {n i : Std.U32} (h : W.node e = some (.Proj n i s)) (hl : LitTerm W g F e) :
    LitTerm W g F s :=
  ⟨fun h' => hl.1 (.projRecv h h'), fun j hj => hl.2 j (.projRecv h hj)⟩

/-- A free-variable node reads a local in `F`. -/
theorem LitTerm.free {e fv : Std.U32} (h : W.node e = some (.Free fv)) (hl : LitTerm W g F e) : F fv.val :=
  hl.2 _ (.free h)

theorem LitTerm.nat {e : Std.U32} {k : alloc.sync.Arc num_bigint.biguint.BigUint} (h : W.node e = some (.Nat k)) (hl : LitTerm W g F e) : g.nat = false := by
  cases hg : g.nat
  · rfl
  · exact absurd (.nat hg h) hl.1

theorem LitTerm.str {e : Std.U32} {s : alloc.sync.Arc String} (h : W.node e = some (.Str s)) (hl : LitTerm W g F e) : g.str = false := by
  cases hg : g.str
  · rfl
  · exact absurd (.str hg h) hl.1

end Lemmas

end Layered.Nbe
