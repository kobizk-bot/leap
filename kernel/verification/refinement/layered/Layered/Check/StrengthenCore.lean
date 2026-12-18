import Layered.Nbe.CTermNames
import Layered.Nbe.Motives

/-!
# Strengthening Operational Derivations

Any `Derives W Δ f` on inputs clean of the names `S_new` and of the locals outside `F_ok` produces clean
outputs and replays as `Derives W₀ Δ₀ f` in a world `W₀` without `S_new` and a local table without the
dropped locals (`derives_strengthen_stage1`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Layered.Nbe

namespace Layered.Check

theorem avoids_world_eq {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e : Std.U32} {i : Nat} :
    Avoids W₁ e i ↔ Avoids W₂ e i := by
  constructor
  · intro h; induction h with
    | bound h1 h2 => exact .bound (hn ▸ h1) h2
    | free h1 => exact .free (hn ▸ h1)
    | sort h1 => exact .sort (hn ▸ h1)
    | const h1 => exact .const (hn ▸ h1)
    | nat h1 => exact .nat (hn ▸ h1)
    | str h1 => exact .str (hn ▸ h1)
    | app h1 _ _ ih1 ih2 => exact .app (hn ▸ h1) ih1 ih2
    | lam h1 _ _ ih1 ih2 => exact .lam (hn ▸ h1) ih1 ih2
    | pi h1 _ _ ih1 ih2 => exact .pi (hn ▸ h1) ih1 ih2
    | letE h1 _ _ _ ih1 ih2 ih3 => exact .letE (hn ▸ h1) ih1 ih2 ih3
    | proj h1 _ ih => exact .proj (hn ▸ h1) ih
  · intro h; induction h with
    | bound h1 h2 => exact .bound (hn.symm ▸ h1) h2
    | free h1 => exact .free (hn.symm ▸ h1)
    | sort h1 => exact .sort (hn.symm ▸ h1)
    | const h1 => exact .const (hn.symm ▸ h1)
    | nat h1 => exact .nat (hn.symm ▸ h1)
    | str h1 => exact .str (hn.symm ▸ h1)
    | app h1 _ _ ih1 ih2 => exact .app (hn.symm ▸ h1) ih1 ih2
    | lam h1 _ _ ih1 ih2 => exact .lam (hn.symm ▸ h1) ih1 ih2
    | pi h1 _ _ ih1 ih2 => exact .pi (hn.symm ▸ h1) ih1 ih2
    | letE h1 _ _ _ ih1 ih2 ih3 => exact .letE (hn.symm ▸ h1) ih1 ih2 ih3
    | proj h1 _ ih => exact .proj (hn.symm ▸ h1) ih

theorem lamsTo_world_eq {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e r : Std.U32} {k : Nat} :
    LamsTo W₁ e k r ↔ LamsTo W₂ e k r := by
  constructor
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn ▸ h1) ih
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn.symm ▸ h1) ih

theorem pisTo_world_eq {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e r : Std.U32} {k : Nat} :
    PisTo W₁ e k r ↔ PisTo W₂ e k r := by
  constructor
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn ▸ h1) ih
  · intro h; induction h with
    | zero => exact .zero
    | succ h1 _ ih => exact .succ (hn.symm ▸ h1) ih

/-! ### 3. B3-Opt1: Operational `Derives` Strengthening (`derives_strengthen_stage1`) -/

/-- Free-variable indices reachable in a term DAG `e`. -/
inductive CTermFrees (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Nat → Prop where
  | free {e i} : node e = some (.Free i) → CTermFrees node e i.val
  | projRecv {e owner idx recv i} : node e = some (.Proj owner idx recv) →
      CTermFrees node recv i → CTermFrees node e i
  | appL {e f a i} : node e = some (.App f a) → CTermFrees node f i → CTermFrees node e i
  | appR {e f a i} : node e = some (.App f a) → CTermFrees node a i → CTermFrees node e i
  | lamDom {e d b i} : node e = some (.Lam d b) → CTermFrees node d i → CTermFrees node e i
  | lamBody {e d b i} : node e = some (.Lam d b) → CTermFrees node b i → CTermFrees node e i
  | piDom {e d b i} : node e = some (.Pi d b) → CTermFrees node d i → CTermFrees node e i
  | piBody {e d b i} : node e = some (.Pi d b) → CTermFrees node b i → CTermFrees node e i
  | letTy {e t v b i} : node e = some (.Let t v b) → CTermFrees node t i → CTermFrees node e i
  | letVal {e t v b i} : node e = some (.Let t v b) → CTermFrees node v i → CTermFrees node e i
  | letBody {e t v b i} : node e = some (.Let t v b) → CTermFrees node b i → CTermFrees node e i

/-- Whether a string literal `.Str` occurs in a term DAG `e`. -/
inductive CTermHasStr (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Prop where
  | str {e s} : node e = some (.Str s) → CTermHasStr node e
  | projRecv {e owner idx recv} : node e = some (.Proj owner idx recv) →
      CTermHasStr node recv → CTermHasStr node e
  | appL {e f a} : node e = some (.App f a) → CTermHasStr node f → CTermHasStr node e
  | appR {e f a} : node e = some (.App f a) → CTermHasStr node a → CTermHasStr node e
  | lamDom {e d b} : node e = some (.Lam d b) → CTermHasStr node d → CTermHasStr node e
  | lamBody {e d b} : node e = some (.Lam d b) → CTermHasStr node b → CTermHasStr node e
  | piDom {e d b} : node e = some (.Pi d b) → CTermHasStr node d → CTermHasStr node e
  | piBody {e d b} : node e = some (.Pi d b) → CTermHasStr node b → CTermHasStr node e
  | letTy {e t v b} : node e = some (.Let t v b) → CTermHasStr node t → CTermHasStr node e
  | letVal {e t v b} : node e = some (.Let t v b) → CTermHasStr node v → CTermHasStr node e
  | letBody {e t v b} : node e = some (.Let t v b) → CTermHasStr node b → CTermHasStr node e

/-- Cleanliness of `Nat`/`Bool` builtin slots (`S_new` does not contain `Nat`/`Bool` builtins;
`Nat` and `Bool` self-declaration use the Section 5 direct witnesses). -/
def KnownClean (W : World) (S_new : Std.U32 → Bool) : Prop :=
  (∀ n, W.known.nat = some n → S_new n = false) ∧
  (∀ n, W.known.nat_zero = some n → S_new n = false) ∧
  (∀ n, W.known.nat_succ = some n → S_new n = false) ∧
  (∀ n, W.known.bool_true = some n → S_new n = false) ∧
  (∀ n, W.known.bool_false = some n → S_new n = false)

/-- Cleanliness of string-expansion builtin slots (required only when a `.Str` literal occurs). -/
def StringKnownClean (W : World) (S_new : Std.U32 → Bool) : Prop :=
  (∀ n, W.known.string = some n → S_new n = false) ∧
  (∀ n, W.known.string_of_list = some n → S_new n = false) ∧
  (∀ n, W.known.char_ = some n → S_new n = false) ∧
  (∀ n, W.known.char_of_nat = some n → S_new n = false) ∧
  (∀ n, W.known.list = some n → S_new n = false) ∧
  (∀ n, W.known.list_nil = some n → S_new n = false) ∧
  (∀ n, W.known.list_cons = some n → S_new n = false)

/-- A term DAG `e` avoids `S_new`, uses only allowed free-variable indices `F_ok`, and only uses
`.Str` when `StringKnownClean W S_new` holds. -/
def CleanTerm (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (e : Std.U32) : Prop :=
  (∀ c, CTermNames W.node e c → S_new c = false) ∧
  (∀ i, CTermFrees W.node e i → F_ok i) ∧
  (CTermHasStr W.node e → StringKnownClean W S_new)

theorem CleanTerm.mono_free {W : World} {S_new : Std.U32 → Bool} {F₁ F₂ : Nat → Prop} {e : Std.U32}
    (hsub : ∀ i, F₁ i → F₂ i) (h : CleanTerm W S_new F₁ e) : CleanTerm W S_new F₂ e :=
  ⟨h.1, fun i hi => hsub i (h.2.1 i hi), h.2.2⟩

mutual
def CleanHead (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CHead → Prop
  | .rigid _ ty => CleanVal W S_new F_ok ty
  | .loc _ idx ty val => F_ok idx ∧ CleanVal W S_new F_ok ty ∧ (∀ e, val = some e → CleanTerm W S_new F_ok e)
  | .const n _ _ => S_new n = false
  | .proj owner _ recv => S_new owner = false ∧ CleanVal W S_new F_ok recv

def CleanVal (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CVal → Prop
  | .neutral h args => CleanHead W S_new F_ok h ∧ CleanSpine W S_new F_ok args
  | .lam d σ b =>
      CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧
      CleanEnvFor W S_new F_ok d σ ∧ CleanEnvForBody W S_new F_ok b σ
  | .pi d σ b =>
      CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧
      CleanEnvFor W S_new F_ok d σ ∧ CleanEnvForBody W S_new F_ok b σ
  | .lamType d σ b =>
      CleanVal W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧
      CleanEnvForBody W S_new F_ok b σ
  | .sort _ => True
  | .nat _ => True
  | .str _ => StringKnownClean W S_new
  | .unused => True

def CleanSpine (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : List CVal → Prop
  | [] => True
  | a :: rest => CleanVal W S_new F_ok a ∧ CleanSpine W S_new F_ok rest

def CleanCellsFor (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (P : Nat → Prop) : Nat → List (Option CVal) → Prop
  | _, [] => True
  | k, none :: cs => CleanCellsFor W S_new F_ok P (k + 1) cs
  | k, some a :: cs => (P k → CleanVal W S_new F_ok a) ∧ CleanCellsFor W S_new F_ok P (k + 1) cs

def CleanEnvFor (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (e : Std.U32) : CEnv → Prop
  | .mk _ cs => CleanCellsFor W S_new F_ok (fun i => ¬ Avoids W e i) 0 cs

def CleanEnvForBody (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (b : Std.U32) : CEnv → Prop
  | .mk _ cs => CleanCellsFor W S_new F_ok (fun i => ¬ Avoids W b (i + 1)) 0 cs
end

/-- All-cells environment cleanliness (stronger than `CleanEnvFor`/`CleanEnvForBody`). -/
def CleanEnv (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) : Prop :=
  CleanCellsFor W S_new F_ok (fun _ => True) 0 σ.cells

theorem cleanSpine_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {xs : List CVal} :
    CleanSpine W S_new F_ok xs ↔ ∀ a ∈ xs, CleanVal W S_new F_ok a := by
  induction xs with
  | nil => simp [CleanSpine]
  | cons a rest ih => simp [CleanSpine, ih]

theorem cleanCellsFor_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
    CleanCellsFor W S_new F_ok P k cs ↔
      ∀ i v, cs[i]? = some (some v) → P (k + i) → CleanVal W S_new F_ok v
  | k, [] => by simp [CleanCellsFor]
  | k, none :: cs => by
    simp only [CleanCellsFor, cleanCellsFor_iff]
    constructor
    · intro h i v hg hp
      cases i with
      | zero => simp at hg
      | succ i => exact h i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h i v hg hp
      exact h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
  | k, some a :: cs => by
    simp only [CleanCellsFor, cleanCellsFor_iff]
    constructor
    · rintro ⟨ha, hcs⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hcs i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

theorem cleanEnvFor_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e : Std.U32} {σ : CEnv} :
    CleanEnvFor W S_new F_ok e σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W e i → CleanVal W S_new F_ok v := by
  cases σ with | mk s cs =>
  simp only [CleanEnvFor, cleanCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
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

theorem cleanEnvForBody_iff {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {b : Std.U32} {σ : CEnv} :
    CleanEnvForBody W S_new F_ok b σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W b (i + 1) → CleanVal W S_new F_ok v := by
  cases σ with | mk s cs =>
  simp only [CleanEnvForBody, cleanCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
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

theorem cleanEnv_empty (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    CleanEnv W S_new F_ok CEnv.empty := trivial

theorem cleanEnvFor_empty (W : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (e : Std.U32) :
    CleanEnvFor W S_new F_ok e CEnv.empty := trivial

theorem cleanEnvFor_of_isRoot {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e : Std.U32} {σ : CEnv} {ps : List Std.U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    CleanEnvFor W S_new F_ok e σ := by
  cases σ with | mk s cs =>
  have : cs = [] := h.1
  subst this; trivial

theorem cleanEnvFor_of_cleanEnv {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e : Std.U32} {σ : CEnv} (h : CleanEnv W S_new F_ok σ) :
    CleanEnvFor W S_new F_ok e σ := by
  cases σ with | mk s cs =>
  rw [CleanEnv, cleanCellsFor_iff] at h
  rw [CleanEnvFor, cleanCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem cleanEnvForBody_of_cleanEnv {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {b : Std.U32} {σ : CEnv} (h : CleanEnv W S_new F_ok σ) :
    CleanEnvForBody W S_new F_ok b σ := by
  cases σ with | mk s cs =>
  rw [CleanEnv, cleanCellsFor_iff] at h
  rw [CleanEnvForBody, cleanCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem cleanEnvFor_bound {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e idx : Std.U32} {σ : CEnv} {v : CVal}
    (h1 : W.node e = some (.Bound idx)) (h2 : σ.cell idx.val = some v)
    (hσ : CleanEnvFor W S_new F_ok e σ) :
    CleanVal W S_new F_ok v :=
  (cleanEnvFor_iff.mp hσ) idx.val v h2 fun hav => by
    cases hav with
    | bound hb hne => rw [h1] at hb; cases hb; exact hne rfl
    | _ => simp_all

theorem cleanEnvFor_appL {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok f σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb hf _ => rw [h1] at hb; cases hb; exact hf
      | _ => simp_all)

theorem cleanEnvFor_appR {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok a σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb _ ha => rw [h1] at hb; cases hb; exact ha
      | _ => simp_all)

theorem cleanEnvFor_lamDom {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok d σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem cleanEnvFor_lamBody {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvForBody W S_new F_ok b σ :=
  cleanEnvForBody_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem cleanEnvFor_piDom {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok d σ :=
  cleanEnvFor_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem cleanEnvFor_piBody {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvForBody W S_new F_ok b σ :=
  cleanEnvForBody_iff.mpr fun i v hc hna =>
    (cleanEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem cleanEnvFor_letTy {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok t σ :=
  cleanEnvFor_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb ht _ _ => rw [h1] at hb; cases hb; exact ht
      | _ => simp_all)

theorem cleanEnvFor_letVal {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok v σ :=
  cleanEnvFor_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ hv _ => rw [h1] at hb; cases hb; exact hv
      | _ => simp_all)

theorem cleanEnvFor_letBody {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvForBody W S_new F_ok b σ :=
  cleanEnvForBody_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem cleanEnvFor_projRecv {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {e owner idx s : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Proj owner idx s))
    (hσ : CleanEnvFor W S_new F_ok e σ) : CleanEnvFor W S_new F_ok s σ :=
  cleanEnvFor_iff.mpr fun i x hc hna =>
    (cleanEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | proj hb hs => rw [h1] at hb; cases hb; exact hs
      | _ => simp_all)

theorem cleanEnvFor_push {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {b : Std.U32} {σ : CEnv} {a : CVal}
    (hσ : CleanEnvForBody W S_new F_ok b σ) (ha : CleanVal W S_new F_ok a) :
    CleanEnvFor W S_new F_ok b (σ.push a) :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero =>
      cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (cleanEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

theorem cleanEnvFor_agree {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ' σ : CEnv}
    (ha : Agree W e σ' σ) (hσ : CleanEnvFor W₀ S_new F_ok e σ) :
    CleanEnvFor W₀ S_new F_ok e σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq hn).mpr hav))
    exact (cleanEnvFor_iff.mp hσ) i v (heq.symm.trans hc) hna

theorem cleanEnvFor_agree_symm {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ σ' : CEnv}
    (ha : Agree W e σ σ') (hσ : CleanEnvFor W₀ S_new F_ok e σ) :
    CleanEnvFor W₀ S_new F_ok e σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq hn).mpr hav))
    exact (cleanEnvFor_iff.mp hσ) i v (heq.trans hc) hna

theorem cleanSpine_append {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs ys : List CVal} (hx : CleanSpine W S_new F_ok xs) (hy : CleanSpine W S_new F_ok ys) :
    CleanSpine W S_new F_ok (xs ++ ys) := by
  rw [cleanSpine_iff] at hx hy ⊢
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

theorem cleanSpine_take {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} (hx : CleanSpine W S_new F_ok xs) (n : Nat) :
    CleanSpine W S_new F_ok (xs.take n) := by
  rw [cleanSpine_iff] at hx ⊢
  intro a ha; exact hx a (List.mem_of_mem_take ha)

theorem cleanSpine_drop {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} (hx : CleanSpine W S_new F_ok xs) (n : Nat) :
    CleanSpine W S_new F_ok (xs.drop n) := by
  rw [cleanSpine_iff] at hx ⊢
  intro a ha; exact hx a (List.mem_of_mem_drop ha)

theorem cleanSpine_getElem? {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} {i : Nat} {a : CVal} (hx : CleanSpine W S_new F_ok xs) (hg : xs[i]? = some a) :
    CleanVal W S_new F_ok a :=
  (cleanSpine_iff.mp hx) a (List.mem_of_getElem? hg)

theorem cleanVal_snocApp {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {v a : CVal} (hv : CleanVal W S_new F_ok v) (ha : CleanVal W S_new F_ok a) :
    CleanVal W S_new F_ok (v.snocApp a) := by
  cases v with
  | neutral h args => exact ⟨hv.1, cleanSpine_append hv.2 ⟨ha, trivial⟩⟩
  | _ => exact hv

/-! #### Avoided-Cell Masking (`maskVal`, `maskEnv`, `maskForm`) -/

mutual
/-- Mask every non-`CleanVal` cell in captured `CEnv`s inside a `CHead` to `none`. -/
noncomputable def maskHead (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CHead → CHead
  | .rigid k ty => .rigid k (maskVal W₀ S_new F_ok ty)
  | .loc lid idx ty val => .loc lid idx (maskVal W₀ S_new F_ok ty) val
  | .const n us cls => .const n us cls
  | .proj owner idx recv => .proj owner idx (maskVal W₀ S_new F_ok recv)

/-- Mask every non-`CleanVal` cell in captured `CEnv`s inside a `CVal` to `none`. -/
noncomputable def maskVal (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CVal → CVal
  | .neutral h args => .neutral (maskHead W₀ S_new F_ok h) (maskSpine W₀ S_new F_ok args)
  | .lam d σ b => .lam d (maskEnv W₀ S_new F_ok σ) b
  | .pi d σ b => .pi d (maskEnv W₀ S_new F_ok σ) b
  | .lamType d σ b => .lamType (maskVal W₀ S_new F_ok d) (maskEnv W₀ S_new F_ok σ) b
  | .sort u => .sort u
  | .nat k => .nat k
  | .str s => .str s
  | .unused => .unused

noncomputable def maskSpine (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    List CVal → List CVal
  | [] => []
  | a :: rest => maskVal W₀ S_new F_ok a :: maskSpine W₀ S_new F_ok rest

noncomputable def maskCells (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    List (Option CVal) → List (Option CVal)
  | [] => []
  | none :: cs => none :: maskCells W₀ S_new F_ok cs
  | some a :: cs =>
      (if @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _)
       then some (maskVal W₀ S_new F_ok a) else none) :: maskCells W₀ S_new F_ok cs

/-- Mask every non-`CleanVal` cell in `σ.cells` to `none`, keeping all clean cells masked recursively. -/
noncomputable def maskEnv (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : CEnv → CEnv
  | .mk sub cs => .mk sub (maskCells W₀ S_new F_ok cs)
end

noncomputable def maskLocal (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (l : LocalCode) :
    LocalCode :=
  { l with ty := maskVal W₀ S_new F_ok l.ty }

/-- Mask all values and environments inside a `Form` by dropping dirty avoided cells in `CEnv`s. -/
noncomputable def maskForm (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : Form → Form
  | .eval σ e v => .eval (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok v)
  | .apply fn a r => .apply (maskVal W₀ S_new F_ok fn) (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok r)
  | .applySpine fn args r =>
      .applySpine (maskVal W₀ S_new F_ok fn) (maskSpine W₀ S_new F_ok args) (maskVal W₀ S_new F_ok r)
  | .project s n i r => .project (maskVal W₀ S_new F_ok s) n i (maskVal W₀ S_new F_ok r)
  | .strList g bytes r => .strList g bytes (maskVal W₀ S_new F_ok r)
  | .strCtor s r => .strCtor (maskVal W₀ S_new F_ok s) (maskVal W₀ S_new F_ok r)
  | .stringType g s τ => .stringType g (maskVal W₀ S_new F_ok s) (maskVal W₀ S_new F_ok τ)
  | .asNat v k => .asNat (maskVal W₀ S_new F_ok v) k
  | .whnf v r => .whnf (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok r)
  | .step v r => .step (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok r)
  | .iotaK k ind us m m' => .iotaK k ind us (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok m')
  | .iotaEta ind m m' => .iotaEta ind (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok m')
  | .iotaLit m m' => .iotaLit (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok m')
  | .iotaCheck k ind n us pre m =>
      .iotaCheck k ind n us (maskSpine W₀ S_new F_ok pre) (maskVal W₀ S_new F_ok m)
  | .quotCheck n us pre m =>
      .quotCheck n us (maskSpine W₀ S_new F_ok pre) (maskVal W₀ S_new F_ok m)
  | .kCtor ind us m c => .kCtor ind us (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok c)
  | .structEta ind m r => .structEta ind (maskVal W₀ S_new F_ok m) (maskVal W₀ S_new F_ok r)
  | .etaProp ty ind us targs b =>
      .etaProp (maskVal W₀ S_new F_ok ty) ind us (maskSpine W₀ S_new F_ok targs) b
  | .etaFields m ind i nf acc r =>
      .etaFields (maskVal W₀ S_new F_ok m) ind i nf (maskVal W₀ S_new F_ok acc) (maskVal W₀ S_new F_ok r)
  | .proofOnly ind us targs => .proofOnly ind us (maskSpine W₀ S_new F_ok targs)
  | .fieldsProofs T => .fieldsProofs (maskVal W₀ S_new F_ok T)
  | .instMany T args R =>
      .instMany (maskVal W₀ S_new F_ok T) (maskSpine W₀ S_new F_ok args) (maskVal W₀ S_new F_ok R)
  | .majorPremise n us pre D =>
      .majorPremise n us (maskSpine W₀ S_new F_ok pre) (maskVal W₀ S_new F_ok D)
  | .sameFamily a e => .sameFamily (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok e)
  | .convArgs xs ys => .convArgs (maskSpine W₀ S_new F_ok xs) (maskSpine W₀ S_new F_ok ys)
  | .conv x y => .conv (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx =>
      .bodiesTyped d₁ (maskEnv W₀ S_new F_ok σ₁) b₁ d₂ (maskEnv W₀ S_new F_ok σ₂) b₂ k
        (maskVal W₀ S_new F_ok dx)
  | .cong x y => .cong (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .congBody x y => .congBody (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .congArgs xs ys => .congArgs (maskSpine W₀ S_new F_ok xs) (maskSpine W₀ S_new F_ok ys)
  | .spines h xs ys =>
      .spines (maskHead W₀ S_new F_ok h) (maskSpine W₀ S_new F_ok xs) (maskSpine W₀ S_new F_ok ys)
  | .sigArg n k => .sigArg n k
  | .teleArg T j k => .teleArg (maskVal W₀ S_new F_ok T) j k
  | .etaConv x y => .etaConv (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y)
  | .etaConvFields x ind f args =>
      .etaConvFields (maskVal W₀ S_new F_ok x) ind f (maskSpine W₀ S_new F_ok args)
  | .etaConvUnder x y t =>
      .etaConvUnder (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y) (maskVal W₀ S_new F_ok t)
  | .dom v D => .dom (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok D)
  | .constType n us T => .constType n us (maskVal W₀ S_new F_ok T)
  | .headTy g h τ => .headTy g (maskHead W₀ S_new F_ok h) (maskVal W₀ S_new F_ok τ)
  | .infer g σ e τ => .infer g (maskEnv W₀ S_new F_ok σ) e (maskVal W₀ S_new F_ok τ)
  | .vtype g v τ => .vtype g (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok τ)
  | .inst p a τ => .inst (maskVal W₀ S_new F_ok p) (maskVal W₀ S_new F_ok a) (maskVal W₀ S_new F_ok τ)
  | .spine g c T args τ =>
      .spine g (maskVal W₀ S_new F_ok c) (maskVal W₀ S_new F_ok T)
        (maskSpine W₀ S_new F_ok args) (maskVal W₀ S_new F_ok τ)
  | .level T u => .level (maskVal W₀ S_new F_ok T) u
  | .isProp T b => .isProp (maskVal W₀ S_new F_ok T) b
  | .propGuard g D => .propGuard g (maskVal W₀ S_new F_ok D)
  | .projProp g st b => .projProp g (maskVal W₀ S_new F_ok st) b
  | .projType g s st n i τ =>
      .projType g (maskVal W₀ S_new F_ok s) (maskVal W₀ S_new F_ok st) n i (maskVal W₀ S_new F_ok τ)
  | .projFields s n us nf i T R =>
      .projFields (maskVal W₀ S_new F_ok s) n us nf i (maskVal W₀ S_new F_ok T) (maskVal W₀ S_new F_ok R)
  | .checkValue g σ v t => .checkValue g (maskEnv W₀ S_new F_ok σ) v t

theorem maskSpine_eq_map (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) : maskSpine W₀ S_new F_ok xs = xs.map (maskVal W₀ S_new F_ok) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [maskSpine, ih]

theorem maskSpine_append (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs ys : List CVal) :
    maskSpine W₀ S_new F_ok (xs ++ ys) =
      maskSpine W₀ S_new F_ok xs ++ maskSpine W₀ S_new F_ok ys := by
  simp [maskSpine_eq_map]

theorem maskSpine_take (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) (n : Nat) :
    maskSpine W₀ S_new F_ok (xs.take n) = (maskSpine W₀ S_new F_ok xs).take n := by
  simp [maskSpine_eq_map, List.map_take]

theorem maskSpine_drop (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) (n : Nat) :
    maskSpine W₀ S_new F_ok (xs.drop n) = (maskSpine W₀ S_new F_ok xs).drop n := by
  simp [maskSpine_eq_map, List.map_drop]

theorem maskSpine_getElem? (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    {xs : List CVal} {i : Nat} {a : CVal} (h : xs[i]? = some a) :
    (maskSpine W₀ S_new F_ok xs)[i]? = some (maskVal W₀ S_new F_ok a) := by
  simp [maskSpine_eq_map, h]

theorem maskSpine_length (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (xs : List CVal) : (maskSpine W₀ S_new F_ok xs).length = xs.length := by
  simp [maskSpine_eq_map]

theorem maskVal_snocApp (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (v a : CVal) :
    maskVal W₀ S_new F_ok (v.snocApp a) = (maskVal W₀ S_new F_ok v).snocApp (maskVal W₀ S_new F_ok a) := by
  cases v with
  | neutral h args => simp [CVal.snocApp, maskVal, maskSpine_append, maskSpine]
  | _ => rfl

theorem maskEnv_empty (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    maskEnv W₀ S_new F_ok CEnv.empty = CEnv.empty := rfl

theorem maskEnv_subst (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) :
    (maskEnv W₀ S_new F_ok σ).subst = σ.subst := by
  cases σ; rfl

theorem maskEnv_noSubst (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) :
    (maskEnv W₀ S_new F_ok σ).noSubst = σ.noSubst := by
  cases σ; rfl

theorem maskEnv_isRoot {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {ps : List Std.U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    (maskEnv W₀ S_new F_ok σ).IsRoot ps us := by
  cases σ with | mk s cs =>
  rcases h with ⟨hcs, hs⟩
  subst hcs
  exact ⟨rfl, hs⟩

theorem maskEnv_push_clean {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {a : CVal} (ha : CleanVal W₀ S_new F_ok a) :
    maskEnv W₀ S_new F_ok (σ.push a) = (maskEnv W₀ S_new F_ok σ).push (maskVal W₀ S_new F_ok a) := by
  cases σ with | mk s cs =>
  have hdec : @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ha
  simp [CEnv.push, maskEnv, maskCells, hdec]
  exact ⟨rfl, rfl⟩

theorem maskCells_getElem? (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) :
    ∀ (cs : List (Option CVal)) (i : Nat),
      (maskCells W₀ S_new F_ok cs)[i]? =
        (cs[i]?).map (fun oc => match oc with
          | none => none
          | some a =>
            if @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _)
            then some (maskVal W₀ S_new F_ok a) else none)
  | [], _ => rfl
  | none :: _, 0 => rfl
  | none :: cs, i + 1 => maskCells_getElem? W₀ S_new F_ok cs i
  | some _ :: _, 0 => rfl
  | some _ :: cs, i + 1 => maskCells_getElem? W₀ S_new F_ok cs i

theorem maskEnv_cell_apply (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (σ : CEnv) (i : Nat) :
    (maskEnv W₀ S_new F_ok σ).cell i =
      match σ.cell i with
      | none => none
      | some a =>
        if @Decidable.decide (CleanVal W₀ S_new F_ok a) (Classical.propDecidable _)
        then some (maskVal W₀ S_new F_ok a) else none := by
  cases σ with | mk s cs =>
  simp only [CEnv.cell, CEnv.cells, maskEnv, maskCells_getElem?]
  cases cs[i]? with
  | none => rfl
  | some oc => cases oc <;> rfl

theorem maskEnv_cell_some {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {i : Nat} {v : CVal} (hc : σ.cell i = some v) (hv : CleanVal W₀ S_new F_ok v) :
    (maskEnv W₀ S_new F_ok σ).cell i = some (maskVal W₀ S_new F_ok v) := by
  have hdec : @Decidable.decide (CleanVal W₀ S_new F_ok v) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hv
  rw [maskEnv_cell_apply, hc]
  simp [hdec]

theorem maskEnv_cell_eq {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ₁ σ₂ : CEnv} {i : Nat} (h : σ₁.cell i = σ₂.cell i) :
    (maskEnv W₀ S_new F_ok σ₁).cell i = (maskEnv W₀ S_new F_ok σ₂).cell i := by
  rw [maskEnv_cell_apply, maskEnv_cell_apply, h]

theorem maskEnv_substOpt (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (σ : CEnv) :
    (maskEnv W₀ S_new F_ok σ).substOpt = σ.substOpt := by
  cases σ; rfl

theorem maskEnv_agree {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {e : Std.U32} {σ₁ σ₂ : CEnv} (ha : Agree W e σ₁ σ₂) :
    Agree W₀ e (maskEnv W₀ S_new F_ok σ₁) (maskEnv W₀ S_new F_ok σ₂) :=
  ⟨by rw [maskEnv_subst, maskEnv_subst]; exact ha.1,
    fun i hna => maskEnv_cell_eq (ha.2 i (fun hav => hna ((avoids_world_eq hn).mpr hav)))⟩

theorem maskEnv_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {σ₁ σ₂ : CEnv} (hr : σ₁.Restricts σ₂) :
    (maskEnv W₀ S_new F_ok σ₁).Restricts (maskEnv W₀ S_new F_ok σ₂) := by
  refine ⟨by rw [maskEnv_substOpt, maskEnv_substOpt]; exact hr.1, fun i w hw => ?_⟩
  rw [maskEnv_cell_apply] at hw ⊢
  cases hc : σ₁.cell i with
  | none => simp [hc] at hw
  | some v =>
    rw [hc] at hw
    rw [hr.2 i v hc]
    exact hw

theorem maskCells_mem_some {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {cs : List (Option CVal)} {a : CVal} (h : some a ∈ maskCells W₀ S_new F_ok cs) :
    ∃ b, some b ∈ cs ∧ a = maskVal W₀ S_new F_ok b := by
  induction cs with
  | nil => simp [maskCells] at h
  | cons c cs ih =>
    cases c with
    | none =>
      simp only [maskCells, List.mem_cons] at h
      rcases h with h | h
      · cases h
      · obtain ⟨b, hb, rfl⟩ := ih h
        exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
    | some b =>
      simp only [maskCells, List.mem_cons] at h
      rcases h with h | h
      · split at h
        · cases h; exact ⟨b, List.mem_cons_self .., rfl⟩
        · cases h
      · obtain ⟨b', hb', rfl⟩ := ih h
        exact ⟨b', List.mem_cons_of_mem _ hb', rfl⟩

theorem mask_below {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {k : Nat} :
    (∀ {v : CVal}, v.Below k → (maskVal W₀ S_new F_ok v).Below k) ∧
    (∀ {h : CHead}, h.Below k → (maskHead W₀ S_new F_ok h).Below k) ∧
    (∀ {σ : CEnv}, σ.Below k → (maskEnv W₀ S_new F_ok σ).Below k) := by
  have hv : ∀ {v : CVal}, v.Below k → (maskVal W₀ S_new F_ok v).Below k := by
    intro v hb
    refine @CVal.Below.rec k
      (fun v _ => (maskVal W₀ S_new F_ok v).Below k)
      (fun h _ => (maskHead W₀ S_new F_ok h).Below k)
      (fun σ _ => (maskEnv W₀ S_new F_ok σ).Below k)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v hb
    · intro h args _ _ ihh iha
      exact .neutral ihh (fun a ha => by
        rw [maskSpine_eq_map] at ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact iha b hb)
    · intro d σ b _ ih; exact .lam ih
    · intro d σ b _ ih; exact .pi ih
    · intro d σ b _ _ ihd ihσ; exact .lamType ihd ihσ
    · intro _; exact .sort
    · intro _; exact .nat
    · intro _; exact .str
    · exact .unused
    · intro j ty hlt _ ih; exact .rigid hlt ih
    · intro lid idx ty val _ ih; exact .loc ih
    · intro n us cls; exact .const
    · intro owner idx recv _ ih; exact .proj ih
    · intro s cs _ ih
      refine .mk (fun a ha => ?_)
      obtain ⟨b, hb, rfl⟩ := maskCells_mem_some ha
      exact ih b hb
  have hh : ∀ {h : CHead}, h.Below k → (maskHead W₀ S_new F_ok h).Below k := by
    intro h hb
    cases hb with
    | rigid hlt hty => exact .rigid hlt (hv hty)
    | loc hty => exact .loc (hv hty)
    | const => exact .const
    | proj hr => exact .proj (hv hr)
  have hσ : ∀ {σ : CEnv}, σ.Below k → (maskEnv W₀ S_new F_ok σ).Below k := by
    intro σ hb
    cases hb with
    | mk hcells =>
      refine .mk (fun a ha => ?_)
      obtain ⟨b, hb, rfl⟩ := maskCells_mem_some ha
      exact hv (hcells b hb)
  exact ⟨hv, hh, hσ⟩

/-- Predecessor-world sub-closure relation between `W₀` (before `S_new`) and `W` (after declaring `S_new`):
`W₀` agrees with `W` on everything outside `S_new`, has `W₀.decl n = none` on `S_new`, and every
existing declaration in `W₀` has closed terms (`F_ok := False`) avoiding `S_new` and closed under `CRowEdge`. -/
structure WorldSubClosed (W₀ W : World) (S_new : Std.U32 → Bool) : Prop where
  node_eq : W₀.node = W.node
  srcLevel_eq : W₀.srcLevel = W.srcLevel
  level_eq : W₀.level = W.level
  known_eq : W₀.known = W.known
  natOp_eq : W₀.natOp = W.natOp
  authorized_clean : ∀ n, S_new n = false → (W₀.authorized n ↔ W.authorized n)
  decl_clean : ∀ n, S_new n = false → W₀.decl n = W.decl n
  decl_new : ∀ n, S_new n = true → W₀.decl n = none
  row_closed : ∀ n d m, W₀.decl n = some d → CRowEdge W₀ n m → S_new m = false
  decl_ty_clean : ∀ n d, W₀.decl n = some d → CleanTerm W₀ S_new (fun _ => False) d.ty
  decl_def_clean : ∀ n d val hints, W₀.decl n = some d → d.Safe → d.kind = .Definition val hints →
    CleanTerm W₀ S_new (fun _ => False) val
  decl_rec_clean : ∀ n d np ni nm nmin rules k ind r, W₀.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
    CleanTerm W₀ S_new (fun _ => False) r.rhs

/-- Mask every dropped declaration (`S_drop n = true`) out of `W.decl`, keeping LIVE `W.known`,
`W.node`, `W.srcLevel`, `W.level`, `W.natOp`, and `W.authorized` intact. -/
def maskWorld (W : World) (S_drop : Std.U32 → Bool) : World :=
  { W with decl := fun n => if S_drop n then none else W.decl n }

theorem maskWorld_false (W : World) : maskWorld W (fun _ => false) = W := by
  cases W; rfl

/-- A world closed under its rows without `S_new` is its own `S_new`-masked world. -/
theorem WorldSubClosed.masked {W : World} {S_new : Std.U32 → Bool} (h : WorldSubClosed W W S_new) :
    WorldSubClosed (maskWorld W S_new) W S_new := by
  have hd : (fun n => if S_new n = true then none else W.decl n) = W.decl := by
    funext n
    cases hn : S_new n
    · simp
    · simpa using (h.decl_new n hn).symm
  have hm : maskWorld W S_new = W := by unfold maskWorld; rw [hd]
  rw [hm]; exact h

/-- Frame sub-closure relation between `Δ₀` (masked ordinary-only locals) and `Δ` (mixed locals
with earlier recursive fields dropped). -/
structure LocalsSubClosed (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) (Δ₀ Δ : Ctx) : Prop where
  depth_eq : Δ₀.depth = Δ.depth
  params_eq : Δ₀.params = Δ.params
  scope_eq : Δ₀.scope = Δ.scope
  unsafe_eq : Δ₀.unsafe_ = Δ.unsafe_
  partial_eq : Δ₀.partial_ = Δ.partial_
  context_eq : Δ₀.context = Δ.context
  index_closed : ∀ lid l, Δ.locals lid = some l → F_ok l.index →
    Δ₀.locals lid = some (maskLocal W₀ S_new F_ok l)
  clean_ty : ∀ lid l, Δ.locals lid = some l → F_ok l.index → CleanVal W₀ S_new F_ok l.ty
  clean_val : ∀ lid l e, Δ.locals lid = some l → F_ok l.index → l.value = some e →
    CleanTerm W₀ S_new F_ok e

theorem LocalsSubClosed.rescope {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {Δ₀ Δ : Ctx}
    (h : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ) (ps : List Std.U32) (sc : Nat) (u pa : Bool) :
    LocalsSubClosed W₀ S_new F_ok (Δ₀.rescope ps sc u pa) (Δ.rescope ps sc u pa) :=
  ⟨h.depth_eq, rfl, rfl, rfl, rfl, h.context_eq, h.index_closed, h.clean_ty, h.clean_val⟩

namespace WorldSubClosed

theorem decl_eq_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} (hfn : S_new n = false) : W₀.decl n = W.decl n := hSub.decl_clean n hfn

theorem cls_eq_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} (hfn : S_new n = false) : W₀.cls n = W.cls n := by
  simp [World.cls, hSub.decl_clean n hfn]

theorem classFits_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} {c : nbe.Class} (hfn : S_new n = false) (hf : W.ClassFits n c) : W₀.ClassFits n c := by
  simpa [World.ClassFits, hSub.cls_eq_of_clean hfn] using hf

theorem classIs_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {n : Std.U32} {c : nbe.Class} (hfn : S_new n = false) (hc : W.ClassIs n c) : W₀.ClassIs n c := by
  simpa [World.ClassIs, hSub.cls_eq_of_clean hfn] using hc

theorem args_eq {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {us : expr_ast.universe_args.UniverseArgs} : W₀.args us = W.args us := by
  simp [World.args, hSub.level_eq]

theorem levelUsesOnly_of {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {l : Std.U32} {ps : List Std.U32} (h : W.LevelUsesOnly l ps) : W₀.LevelUsesOnly l ps := by
  induction h with
  | zero h1 => exact .zero (hSub.srcLevel_eq ▸ h1)
  | param h1 h2 => exact .param (hSub.srcLevel_eq ▸ h1) h2
  | succ h1 _ ih => exact .succ (hSub.srcLevel_eq ▸ h1) ih
  | max h1 _ _ ih1 ih2 => exact .max (hSub.srcLevel_eq ▸ h1) ih1 ih2
  | imax h1 _ _ ih1 ih2 => exact .imax (hSub.srcLevel_eq ▸ h1) ih1 ih2

theorem known_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {k : Option Std.U32} {n : Std.U32} (hfn : S_new n = false) (h : W.Known k n) : W₀.Known k n :=
  ⟨h.1, by rw [hSub.decl_clean n hfn]; exact h.2⟩

theorem reservedSafe_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    {k : Option Std.U32} {n : Std.U32} (hfn : S_new n = false) (h : W.ReservedSafe k n) : W₀.ReservedSafe k n := by
  obtain ⟨hk, d, hd, hs⟩ := h
  exact ⟨hk, d, by rw [hSub.decl_clean n hfn]; exact hd, hs⟩

theorem named_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {n : Std.U32} {us : List Lvl} {v : CVal}
    (hfn : S_new n = false) (h : W.Named n us v) :
    W₀.Named n us (maskVal W₀ S_new F_ok v) ∧ CleanVal W₀ S_new F_ok v := by
  obtain ⟨c, hf, rfl⟩ := h
  exact ⟨⟨c, hSub.classFits_of_clean hfn hf, rfl⟩, ⟨hfn, trivial⟩⟩

theorem stringTypeSchema_of {W₀ W : World} {S_new : Std.U32 → Bool} (hSub : WorldSubClosed W₀ W S_new)
    (hK : KnownClean W₀ S_new) (hSK : StringKnownClean W₀ S_new) {e : Std.U32}
    (h : W.StringTypeSchema e) : W₀.StringTypeSchema e := by
  rcases h with ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, hd1, hs1, h2, hd2, hs2, h3, hd3, hs3, h4, hd4, hs4, h5, hd5, hs5,
    h6, hd6, hs6, h7, hd7, hs7, h8, hd8, hs8, h9, hd9, hs9, h10, hd10, hs10,
    s1, s2, s3, s4, s5, s6, s7⟩
  have hk := hSub.known_eq
  have hn := hSub.node_eq
  have hl := hSub.level_eq
  refine ⟨by rwa [hn], nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc, ?_⟩
  refine ⟨by rwa [hk], by rw [hSub.decl_clean _ (hSK.1 _ (hk ▸ h1))]; exact hd1, hs1,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.1 _ (hk ▸ h2))]; exact hd2, hs2,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.1 _ (hk ▸ h3))]; exact hd3, hs3,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.1 _ (hk ▸ h4))]; exact hd4, hs4,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.2.1 _ (hk ▸ h5))]; exact hd5, hs5,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.2.2.1 _ (hk ▸ h6))]; exact hd6, hs6,
    by rwa [hk], by rw [hSub.decl_clean _ (hSK.2.2.2.2.2.2 _ (hk ▸ h7))]; exact hd7, hs7,
    by rwa [hk], by rw [hSub.decl_clean _ (hK.1 _ (hk ▸ h8))]; exact hd8, hs8,
    by rwa [hk], by rw [hSub.decl_clean _ (hK.2.1 _ (hk ▸ h9))]; exact hd9, hs9,
    by rwa [hk], by rw [hSub.decl_clean _ (hK.2.2.1 _ (hk ▸ h10))]; exact hd10, hs10, ?_⟩
  simp only [World.SchemaTypeOne, World.SchemaDomain, World.SchemaListType, World.args, hn, hl] at *
  exact ⟨s1, s2, s3, s4, s5, s6, s7⟩

/-- `TagRel` preserves cleanliness unconditionally in both directions (since `CleanVal` never inspects
constant `Class` tags), and preserves `TagRel` after masking clean cells. -/
theorem tagRel_clean_and_mask {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {k : TagKind} {x y : k.Code}
    (ht : TagRel W.ClassFits k x y) :
    match k, x, y with
    | .val, x, y =>
        (CleanVal W₀ S_new F_ok x ↔ CleanVal W₀ S_new F_ok y) ∧
        (CleanVal W₀ S_new F_ok x →
          TagRel W₀.ClassFits .val (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y))
    | .head, x, y =>
        (CleanHead W₀ S_new F_ok x ↔ CleanHead W₀ S_new F_ok y) ∧
        (CleanHead W₀ S_new F_ok x →
          TagRel W₀.ClassFits .head (maskHead W₀ S_new F_ok x) (maskHead W₀ S_new F_ok y))
    | .spine, x, y =>
        (CleanSpine W₀ S_new F_ok x ↔ CleanSpine W₀ S_new F_ok y) ∧
        (CleanSpine W₀ S_new F_ok x →
          TagRel W₀.ClassFits .spine (maskSpine W₀ S_new F_ok x) (maskSpine W₀ S_new F_ok y))
    | .env, x, y =>
        (∀ P k, CleanCellsFor W₀ S_new F_ok P k x.cells ↔ CleanCellsFor W₀ S_new F_ok P k y.cells) ∧
        TagRel W₀.ClassFits .env (maskEnv W₀ S_new F_ok x) (maskEnv W₀ S_new F_ok y)
    | .cells, x, y =>
        (∀ P k, CleanCellsFor W₀ S_new F_ok P k x ↔ CleanCellsFor W₀ S_new F_ok P k y) ∧
        TagRel W₀.ClassFits .cells (maskCells W₀ S_new F_ok x) (maskCells W₀ S_new F_ok y) := by
  induction ht with
  | neutral _ _ ih1 ih2 =>
    exact ⟨⟨fun ⟨h1, h2⟩ => ⟨ih1.1.mp h1, ih2.1.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ih1.1.mpr h1, ih2.1.mpr h2⟩⟩,
      fun ⟨h1, h2⟩ => .neutral (ih1.2 h1) (ih2.2 h2)⟩
  | lam _ ih =>
    rename_i dom body σ σ'
    cases σ; cases σ'
    exact ⟨⟨fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mp h1, (ih.1 _ 0).mp h2⟩,
      fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mpr h1, (ih.1 _ 0).mpr h2⟩⟩,
      fun _ => .lam ih.2⟩
  | pi _ ih =>
    rename_i dom body σ σ'
    cases σ; cases σ'
    exact ⟨⟨fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mp h1, (ih.1 _ 0).mp h2⟩,
      fun ⟨hd, hb, h1, h2⟩ => ⟨hd, hb, (ih.1 _ 0).mpr h1, (ih.1 _ 0).mpr h2⟩⟩,
      fun _ => .pi ih.2⟩
  | lamType h1 h2 ih1 ih2 =>
    rename_i d d' σ σ' body
    cases σ; cases σ'
    exact ⟨⟨fun ⟨hd, hb, hσ⟩ => ⟨ih1.1.mp hd, hb, (ih2.1 _ 0).mp hσ⟩,
      fun ⟨hd, hb, hσ⟩ => ⟨ih1.1.mpr hd, hb, (ih2.1 _ 0).mpr hσ⟩⟩,
      fun ⟨hd, _, _⟩ => .lamType (ih1.2 hd) ih2.2⟩
  | sort => exact ⟨Iff.rfl, fun _ => .sort⟩
  | nat => exact ⟨Iff.rfl, fun _ => .nat⟩
  | str => exact ⟨Iff.rfl, fun _ => .str⟩
  | unused => exact ⟨Iff.rfl, fun _ => .unused⟩
  | rigid _ ih => exact ⟨ih.1, fun h => .rigid (ih.2 h)⟩
  | loc _ ih =>
    exact ⟨⟨fun ⟨hf, ht, hv⟩ => ⟨hf, ih.1.mp ht, hv⟩, fun ⟨hf, ht, hv⟩ => ⟨hf, ih.1.mpr ht, hv⟩⟩,
      fun ⟨_, ht, _⟩ => .loc (ih.2 ht)⟩
  | const hf1 hf2 =>
    exact ⟨Iff.rfl, fun hfn => .const (hSub.classFits_of_clean hfn hf1) (hSub.classFits_of_clean hfn hf2)⟩
  | proj _ ih =>
    exact ⟨⟨fun ⟨hf, hr⟩ => ⟨hf, ih.1.mp hr⟩, fun ⟨hf, hr⟩ => ⟨hf, ih.1.mpr hr⟩⟩,
      fun ⟨_, hr⟩ => .proj (ih.2 hr)⟩
  | nil => exact ⟨Iff.rfl, fun _ => .nil⟩
  | cons _ _ ih1 ih2 =>
    exact ⟨⟨fun ⟨h1, h2⟩ => ⟨ih1.1.mp h1, ih2.1.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ih1.1.mpr h1, ih2.1.mpr h2⟩⟩,
      fun ⟨h1, h2⟩ => .cons (ih1.2 h1) (ih2.2 h2)⟩
  | env _ ih => exact ⟨ih.1, .env ih.2⟩
  | cellsNil => exact ⟨fun _ _ => Iff.rfl, .cellsNil⟩
  | none _ ih => exact ⟨fun P k => ih.1 P (k + 1), .none ih.2⟩
  | some _ _ ih1 ih2 =>
    rename_i v₁ v₂ _ _ _ _
    refine ⟨fun P k => ⟨fun ⟨h1, h2⟩ => ⟨fun hp => ih1.1.mp (h1 hp), (ih2.1 P (k + 1)).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun hp => ih1.1.mpr (h1 hp), (ih2.1 P (k + 1)).mpr h2⟩⟩, ?_⟩
    simp only [maskCells]
    by_cases hv : CleanVal W₀ S_new F_ok v₁
    · have hv2 : CleanVal W₀ S_new F_ok v₂ := ih1.1.mp hv
      rw [@decide_eq_true _ (Classical.propDecidable _) hv, @decide_eq_true _ (Classical.propDecidable _) hv2]
      exact .some (ih1.2 hv) ih2.2
    · have hv2 : ¬ CleanVal W₀ S_new F_ok v₂ := fun h => hv (ih1.1.mpr h)
      rw [@decide_eq_false _ (Classical.propDecidable _) hv, @decide_eq_false _ (Classical.propDecidable _) hv2]
      exact .none ih2.2

theorem tagRel_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {x y : CVal}
    (ht : TagRel W.ClassFits .val x y) (hx : CleanVal W₀ S_new F_ok x) :
    CleanVal W₀ S_new F_ok y ∧
      TagRel W₀.ClassFits .val (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y) :=
  let h := hSub.tagRel_clean_and_mask (F_ok := F_ok) ht
  ⟨h.1.mp hx, h.2 hx⟩

end WorldSubClosed

/-- Cleanliness precondition on the inputs of a `Derives` judgment form (avoided-aware on `CEnv`). -/
def CleanInputs (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : Form → Prop
  | .eval σ e _ => CleanEnvFor W₀ S_new F_ok e σ ∧ CleanTerm W₀ S_new F_ok e
  | .apply fn a _ => CleanVal W₀ S_new F_ok fn ∧ CleanVal W₀ S_new F_ok a
  | .applySpine fn args _ => CleanVal W₀ S_new F_ok fn ∧ CleanSpine W₀ S_new F_ok args
  | .project s n _ _ => CleanVal W₀ S_new F_ok s ∧ S_new n = false
  | .strList _ _ _ => StringKnownClean W₀ S_new
  | .strCtor s _ => CleanVal W₀ S_new F_ok s
  | .stringType _ s _ => CleanVal W₀ S_new F_ok s
  | .asNat v _ => CleanVal W₀ S_new F_ok v
  | .whnf v _ => CleanVal W₀ S_new F_ok v
  | .step v _ => CleanVal W₀ S_new F_ok v
  | .iotaK _ ind _ m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .iotaEta ind m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .iotaLit m _ => CleanVal W₀ S_new F_ok m
  | .iotaCheck _ _ n _ pre m => S_new n = false ∧ CleanSpine W₀ S_new F_ok pre ∧ CleanVal W₀ S_new F_ok m
  | .quotCheck n _ pre m => S_new n = false ∧ CleanSpine W₀ S_new F_ok pre ∧ CleanVal W₀ S_new F_ok m
  | .kCtor ind _ m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .structEta ind m _ => S_new ind = false ∧ CleanVal W₀ S_new F_ok m
  | .etaProp ty ind _ targs _ => CleanVal W₀ S_new F_ok ty ∧ S_new ind = false ∧ CleanSpine W₀ S_new F_ok targs
  | .etaFields m ind _ _ acc _ => CleanVal W₀ S_new F_ok m ∧ S_new ind = false ∧ CleanVal W₀ S_new F_ok acc
  | .proofOnly ind _ targs => S_new ind = false ∧ CleanSpine W₀ S_new F_ok targs
  | .fieldsProofs T => CleanVal W₀ S_new F_ok T
  | .instMany T args _ => CleanVal W₀ S_new F_ok T ∧ CleanSpine W₀ S_new F_ok args
  | .majorPremise n _ pre _ => S_new n = false ∧ CleanSpine W₀ S_new F_ok pre
  | .sameFamily a e => CleanVal W₀ S_new F_ok a ∧ CleanVal W₀ S_new F_ok e
  | .convArgs xs ys => CleanSpine W₀ S_new F_ok xs ∧ CleanSpine W₀ S_new F_ok ys
  | .conv x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      CleanTerm W₀ S_new F_ok d₁ ∧ CleanTerm W₀ S_new F_ok b₁ ∧ CleanEnvForBody W₀ S_new F_ok b₁ σ₁ ∧
      CleanTerm W₀ S_new F_ok d₂ ∧ CleanTerm W₀ S_new F_ok b₂ ∧ CleanEnvForBody W₀ S_new F_ok b₂ σ₂ ∧
      CleanVal W₀ S_new F_ok dx
  | .cong x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .congBody x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .congArgs xs ys => CleanSpine W₀ S_new F_ok xs ∧ CleanSpine W₀ S_new F_ok ys
  | .spines h xs ys => CleanHead W₀ S_new F_ok h ∧ CleanSpine W₀ S_new F_ok xs ∧ CleanSpine W₀ S_new F_ok ys
  | .sigArg n _ => S_new n = false
  | .teleArg T _ _ => CleanVal W₀ S_new F_ok T
  | .etaConv x y => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y
  | .etaConvFields x ind _ args => CleanVal W₀ S_new F_ok x ∧ S_new ind = false ∧ CleanSpine W₀ S_new F_ok args
  | .etaConvUnder x y t => CleanVal W₀ S_new F_ok x ∧ CleanVal W₀ S_new F_ok y ∧ CleanVal W₀ S_new F_ok t
  | .dom v _ => CleanVal W₀ S_new F_ok v
  | .constType n _ _ => S_new n = false
  | .headTy _ h _ => CleanHead W₀ S_new F_ok h
  | .infer _ σ e _ => CleanEnvFor W₀ S_new F_ok e σ ∧ CleanTerm W₀ S_new F_ok e
  | .vtype _ v _ => CleanVal W₀ S_new F_ok v
  | .inst p a _ => CleanVal W₀ S_new F_ok p ∧ CleanVal W₀ S_new F_ok a
  | .spine _ c T args _ => CleanVal W₀ S_new F_ok c ∧ CleanVal W₀ S_new F_ok T ∧ CleanSpine W₀ S_new F_ok args
  | .level T _ => CleanVal W₀ S_new F_ok T
  | .isProp T _ => CleanVal W₀ S_new F_ok T
  | .propGuard _ D => CleanVal W₀ S_new F_ok D
  | .projProp _ st _ => CleanVal W₀ S_new F_ok st
  | .projType _ s st n _ _ => CleanVal W₀ S_new F_ok s ∧ CleanVal W₀ S_new F_ok st ∧ S_new n = false
  | .projFields s n _ _ _ T _ => CleanVal W₀ S_new F_ok s ∧ S_new n = false ∧ CleanVal W₀ S_new F_ok T
  | .checkValue _ σ v t =>
      CleanEnvFor W₀ S_new F_ok v σ ∧ CleanEnvFor W₀ S_new F_ok t σ ∧
      CleanTerm W₀ S_new F_ok v ∧ CleanTerm W₀ S_new F_ok t

/-- Cleanliness postcondition on the outputs of a `Derives` judgment form. -/
def CleanOutputs (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop) : Form → Prop
  | .eval _ _ v => CleanVal W₀ S_new F_ok v
  | .apply _ _ r => CleanVal W₀ S_new F_ok r
  | .applySpine _ _ r => CleanVal W₀ S_new F_ok r
  | .project _ _ _ r => CleanVal W₀ S_new F_ok r
  | .strList _ _ r => CleanVal W₀ S_new F_ok r
  | .strCtor _ r => CleanVal W₀ S_new F_ok r
  | .stringType _ _ τ => CleanVal W₀ S_new F_ok τ
  | .asNat _ _ => True
  | .whnf _ r => CleanVal W₀ S_new F_ok r
  | .step _ r => CleanVal W₀ S_new F_ok r
  | .iotaK _ _ _ _ m' => CleanVal W₀ S_new F_ok m'
  | .iotaEta _ _ m' => CleanVal W₀ S_new F_ok m'
  | .iotaLit _ m' => CleanVal W₀ S_new F_ok m'
  | .iotaCheck .. => True
  | .quotCheck .. => True
  | .kCtor _ _ _ c => CleanVal W₀ S_new F_ok c
  | .structEta _ _ r => CleanVal W₀ S_new F_ok r
  | .etaProp .. => True
  | .etaFields _ _ _ _ _ r => CleanVal W₀ S_new F_ok r
  | .proofOnly .. => True
  | .fieldsProofs .. => True
  | .instMany _ _ R => CleanVal W₀ S_new F_ok R
  | .majorPremise _ _ _ D => CleanVal W₀ S_new F_ok D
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
  | .dom _ D => CleanVal W₀ S_new F_ok D
  | .constType _ _ T => CleanVal W₀ S_new F_ok T
  | .headTy _ _ τ => CleanVal W₀ S_new F_ok τ
  | .infer _ _ _ τ => CleanVal W₀ S_new F_ok τ
  | .vtype _ _ τ => CleanVal W₀ S_new F_ok τ
  | .inst _ _ τ => CleanVal W₀ S_new F_ok τ
  | .spine _ _ _ _ τ => CleanVal W₀ S_new F_ok τ
  | .level .. => True
  | .isProp .. => True
  | .propGuard .. => True
  | .projProp .. => True
  | .projType _ _ _ _ _ τ => CleanVal W₀ S_new F_ok τ
  | .projFields _ _ _ _ _ _ R => CleanVal W₀ S_new F_ok R
  | .checkValue .. => True

theorem piAvoids_mask_world_eq {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {v : CVal} (h : PiAvoids W v) :
    PiAvoids W₀ (maskVal W₀ S_new F_ok v) := by
  cases v <;> simp [PiAvoids, maskVal] at h ⊢
  all_goals exact (avoids_world_eq hn).mpr h

private theorem sameHead_mask_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) {hx hy : CHead}
    (chx : CleanHead W₀ S_new F_ok hx) (h : SameHead W hx hy) :
    SameHead W₀ (maskHead W₀ S_new F_ok hx) (maskHead W₀ S_new F_ok hy) := by
  cases hx <;> cases hy <;> simp [SameHead, maskHead] at h ⊢
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases h with ⟨rfl, rfl, hf1, hf2⟩
    exact ⟨rfl, rfl, hSub.classFits_of_clean chx hf1, hSub.classFits_of_clean chx hf2⟩
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

private theorem sameClosure_mask_world_eq {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hn : W₀.node = W.node) {x y : CVal} (h : SameClosure W x y) :
    SameClosure W₀ (maskVal W₀ S_new F_ok x) (maskVal W₀ S_new F_ok y) := by
  cases x <;> cases y <;> simp [SameClosure, maskVal] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl, ha, hb, hs⟩
    exact ⟨rfl, rfl,
      fun i hna => maskEnv_cell_eq (ha i (fun h' => hna ((avoids_world_eq hn).mpr h'))),
      fun i hna => maskEnv_cell_eq (hb i (fun h' => hna ((avoids_world_eq hn).mpr h'))),
      by rw [maskEnv_subst, maskEnv_subst]; exact hs⟩

private theorem mask_isPi {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : IsPi v) : IsPi (maskVal W₀ S_new F_ok v) := by
  cases v <;> exact h

private theorem mask_isLam {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : IsLam v) : IsLam (maskVal W₀ S_new F_ok v) := by
  cases v <;> exact h

private theorem mask_not_isTypeV {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsTypeV v) : ¬ IsTypeV (maskVal W₀ S_new F_ok v) := fun hp => h (by cases v <;> exact hp)

private theorem mask_not_isTypeOrLit {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsTypeOrLit v) : ¬ IsTypeOrLit (maskVal W₀ S_new F_ok v) := fun hp => h (by cases v <;> exact hp)

private theorem mask_not_isCtorV {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop} {v : CVal}
    (h : ¬ IsCtorV v) : ¬ IsCtorV (maskVal W₀ S_new F_ok v) := fun hp => h (by
  cases v with
  | neutral hd args =>
    cases hd with
    | const _ _ cls => cases cls <;> exact hp
    | _ => exact hp
  | _ => exact hp)

private theorem mask_etaGrade {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {v : CVal} {g : Grade} (h : v.EtaGrade g) : (maskVal W₀ S_new F_ok v).EtaGrade g := by
  obtain ⟨head, args, rfl, rfl⟩ := h
  exact ⟨maskHead W₀ S_new F_ok head, maskSpine W₀ S_new F_ok args, rfl, by cases head <;> rfl⟩

private theorem absentArg_of_clean {W₀ W : World} {S_new : Std.U32 → Bool}
    (hSub : WorldSubClosed W₀ W S_new) {n : Std.U32} {k : Nat}
    (hfn : S_new n = false) (h : AbsentArg W n k) : AbsentArg W₀ n k := by
  obtain ⟨d, value, hints, k', body, t, dom, rest, hd, hdk, hs, hl_, hlt, hav, hp, hnt, hav2⟩ := h
  exact ⟨d, value, hints, k', body, t, dom, rest, (hSub.decl_clean _ hfn).trans hd, hdk, hs,
    (lamsTo_world_eq hSub.node_eq).mpr hl_, hlt, (avoids_world_eq hSub.node_eq).mpr hav,
    (pisTo_world_eq hSub.node_eq).mpr hp, hSub.node_eq.symm ▸ hnt,
    (avoids_world_eq hSub.node_eq).mpr hav2⟩

private theorem natCtor_of_clean {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new) (hKnown : KnownClean W₀ S_new) {k : Nat} {v : CVal}
    (h : NatCtor W k v) : NatCtor W₀ k (maskVal W₀ S_new F_ok v) ∧ CleanVal W₀ S_new F_ok v := by
  have hk := hSub.known_eq
  cases k with
  | zero =>
    obtain ⟨z, hrs, hnm⟩ := h
    have hfz := hKnown.2.1 z (hk ▸ hrs.1)
    obtain ⟨hnm', cc⟩ := hSub.named_of_clean (F_ok := F_ok) hfz hnm
    exact ⟨⟨z, hSub.reservedSafe_of_clean hfz ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cc⟩
  | succ k' =>
    obtain ⟨s, hrs, cls, hf, rfl⟩ := h
    have hfs := hKnown.2.2.1 s (hk ▸ hrs.1)
    exact ⟨⟨s, hSub.reservedSafe_of_clean hfs ⟨hk.symm ▸ hrs.1, hrs.2⟩,
      cls, hSub.classFits_of_clean hfs hf, rfl⟩, ⟨hfs, ⟨trivial, trivial⟩⟩⟩

private theorem cleanSpine_append_left {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs ys : List CVal} (h : CleanSpine W S_new F_ok (xs ++ ys)) : CleanSpine W S_new F_ok xs :=
  cleanSpine_iff.mpr fun v hv => (cleanSpine_iff.mp h) v (List.mem_append_left ys hv)

private theorem cleanSpine_append_single {W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {xs : List CVal} {a : CVal} (h : CleanSpine W S_new F_ok (xs ++ [a])) : CleanVal W S_new F_ok a :=
  (cleanSpine_iff.mp h) a (List.mem_append_right xs (List.mem_singleton_self a))

private theorem maskEnv_under (W₀ : World) (S_new : Std.U32 → Bool) (F_ok : Nat → Prop)
    (σ : CEnv) (u : Lvl) : u.under (maskEnv W₀ S_new F_ok σ) = u.under σ := by
  cases σ; rfl

private theorem strengthen_lam
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {σ : CEnv}
    {σ' : CEnv}
    {e : U32}
    {d : U32}
    {b : U32}
    (h1 : W.node e = some (expr_ast.Node.Lam d b))
    (h2 : Agree W e σ σ')
    (h3 : σ'.Restricts σ)
    {Δ₀ : Ctx}
    (hin : CleanInputs W₀ S_new F_ok (Form.eval σ e (CVal.lam d σ' b))) :
    CleanOutputs W₀ S_new F_ok (Form.eval σ e (CVal.lam d σ' b)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ e (CVal.lam d σ' b))) := by
  have h1' := hn.symm ▸ h1
  have hd : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1 i (.lamDom h1' hi),
      fun hs => hin.2.2.2 (.lamDom h1' hs)⟩
  have hb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1 i (.lamBody h1' hi),
      fun hs => hin.2.2.2 (.lamBody h1' hs)⟩
  have hσ' := cleanEnvFor_agree_symm hn h2 hin.1
  exact ⟨⟨hd, hb, cleanEnvFor_lamDom h1' hσ', cleanEnvFor_lamBody h1' hσ'⟩,
    .lam h1' (maskEnv_agree hn h2) (maskEnv_restricts h3)⟩

private theorem strengthen_pi
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {σ : CEnv}
    {σ' : CEnv}
    {e : U32}
    {d : U32}
    {b : U32}
    (h1 : W.node e = some (expr_ast.Node.Pi d b))
    (h2 : Agree W e σ σ')
    (h3 : σ'.Restricts σ)
    {Δ₀ : Ctx}
    (hin : CleanInputs W₀ S_new F_ok (Form.eval σ e (CVal.pi d σ' b))) :
    CleanOutputs W₀ S_new F_ok (Form.eval σ e (CVal.pi d σ' b)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ e (CVal.pi d σ' b))) := by
  have h1' := hn.symm ▸ h1
  have hd : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.piDom h1' hc), fun i hi => hin.2.2.1 i (.piDom h1' hi),
      fun hs => hin.2.2.2 (.piDom h1' hs)⟩
  have hb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.piBody h1' hc), fun i hi => hin.2.2.1 i (.piBody h1' hi),
      fun hs => hin.2.2.2 (.piBody h1' hs)⟩
  have hσ' := cleanEnvFor_agree_symm hn h2 hin.1
  exact ⟨⟨hd, hb, cleanEnvFor_piDom h1' hσ', cleanEnvFor_piBody h1' hσ'⟩,
    .pi h1' (maskEnv_agree hn h2) (maskEnv_restricts h3)⟩

private theorem strengthen_app
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {f : U32}
    {a : U32}
    {F : CVal}
    {A : CVal}
    {R : CVal}
    (h1 : W.node e = some (expr_ast.Node.App f a))
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ f F) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ f F) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ f F)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ a A) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ a A) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ a A)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply F A R) →
          CleanOutputs W₀ S_new F_ok (Form.apply F A R) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply F A R)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.eval σ e R)) :
    CleanOutputs W₀ S_new F_ok (Form.eval σ e R) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ e R)) := by
  have h1' := hn.symm ▸ h1
  have hf : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
      fun hs => hin.2.2.2 (.appL h1' hs)⟩
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
      fun hs => hin.2.2.2 (.appR h1' hs)⟩
  obtain ⟨cF, dF⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
  obtain ⟨cA, dA⟩ := ih2 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
  obtain ⟨cR, dR⟩ := ih3 hLoc ⟨cF, cA⟩
  exact ⟨cR, .app h1' dF dA dR⟩

private theorem strengthen_letE
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {t : U32}
    {v : U32}
    {b : U32}
    {x : CVal}
    {r : CVal}
    (h1 : W.node e = some (expr_ast.Node.Let t v b))
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ v x) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ v x) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ v x)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval (σ.push x) b r) →
          CleanOutputs W₀ S_new F_ok (Form.eval (σ.push x) b r) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval (σ.push x) b r)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.eval σ e r)) :
    CleanOutputs W₀ S_new F_ok (Form.eval σ e r) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ e r)) := by
  have h1' := hn.symm ▸ h1
  have hv : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letVal h1' hc), fun i hi => hin.2.2.1 i (.letVal h1' hi),
      fun hs => hin.2.2.2 (.letVal h1' hs)⟩
  have hb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letBody h1' hc), fun i hi => hin.2.2.1 i (.letBody h1' hi),
      fun hs => hin.2.2.2 (.letBody h1' hs)⟩
  obtain ⟨cx, dx⟩ := ih1 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
  obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cleanEnvFor_push (cleanEnvFor_letBody h1' hin.1) cx, hb⟩
  rw [maskForm, maskEnv_push_clean cx] at dr
  exact ⟨cr, .letE h1' dx dr⟩

private theorem strengthen_proj
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {n : U32}
    {ix4 : U32}
    {s : U32}
    {S : CVal}
    {R : CVal}
    (h1 : W.node e = some (expr_ast.Node.Proj n ix4 s))
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ s S) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ s S) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ s S)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.project S n (UScalar.val ix4) R) →
          CleanOutputs W₀ S_new F_ok (Form.project S n (UScalar.val ix4) R) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.project S n (UScalar.val ix4) R)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.eval σ e R)) :
    CleanOutputs W₀ S_new F_ok (Form.eval σ e R) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ e R)) := by
  have h1' := hn.symm ▸ h1
  have hfn := hin.2.1 _ (.projOwner h1')
  have hs : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.projRecv h1' hc), fun i hi => hin.2.2.1 i (.projRecv h1' hi),
      fun hst => hin.2.2.2 (.projRecv h1' hst)⟩
  obtain ⟨cS, dS⟩ := ih1 hLoc ⟨cleanEnvFor_projRecv h1' hin.1, hs⟩
  obtain ⟨cR, dR⟩ := ih2 hLoc ⟨cS, hfn⟩
  exact ⟨cR, .proj h1' dS dR⟩

private theorem strengthen_neutralApp
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {h_ : CHead}
    {args : List CVal}
    {a : CVal}
    (h1 : NeutralApplication W h_ args a)
    {Δ₀ : Ctx}
    (hin : CleanInputs W₀ S_new F_ok (Form.apply (CVal.neutral h_ args) a (CVal.neutral h_ (args ++ [a])))) :
    CleanOutputs W₀ S_new F_ok (Form.apply (CVal.neutral h_ args) a (CVal.neutral h_ (args ++ [a]))) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.neutral h_ args) a (CVal.neutral h_ (args ++ [a])))) := by
  refine ⟨⟨hin.1.1, cleanSpine_append hin.1.2 ⟨hin.2, trivial⟩⟩, ?_⟩
  change Derives W₀ Δ₀ (.apply (.neutral (maskHead W₀ S_new F_ok h_) (maskSpine W₀ S_new F_ok args))
    (maskVal W₀ S_new F_ok a)
    (.neutral (maskHead W₀ S_new F_ok h_) (maskSpine W₀ S_new F_ok (args ++ [a]))))
  rw [maskSpine_append, maskSpine, maskSpine]
  refine .neutralApp ?_
  intro n us k hhd hsp ha
  have hhd0 : h_ = .const n us .Constructor := by cases h_ <;> simp [maskHead] at hhd; rcases hhd with ⟨rfl, rfl, rfl⟩; rfl
  have hsp0 : args = [] := by cases args <;> simp [maskSpine] at hsp; rfl
  have ha0 : a = .nat k := by cases a <;> simp [maskVal] at ha; subst ha; rfl
  subst hhd0
  exact hSub.classIs_of_clean hin.1.1 (h1 n us k rfl hsp0 ha0)

private theorem strengthen_ctorProjNever
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hl : W₀.level = W.level)
    {c : U32}
    {us : List Lvl}
    {args : List CVal}
    {n : U32}
    {i : Nat}
    {d : DeclInfo}
    {p : Usize}
    {f : Usize}
    {r : CVal}
    (h1 : W.decl c = some d)
    (h2 : d.kind = env.Kind.Constructor n p f)
    (h3 : args.length = UScalar.val p + UScalar.val f)
    (h4 : args[UScalar.val p + i]? = some r)
    (h5 : NeverZeroOwner W n)
    {Δ₀ : Ctx}
    (hin : CleanInputs W₀ S_new F_ok (Form.project (CVal.neutral (CHead.const c us nbe.Class.Constructor) args) n i r)) :
    CleanOutputs W₀ S_new F_ok (Form.project (CVal.neutral (CHead.const c us nbe.Class.Constructor) args) n i r) ∧
      Derives W₀ Δ₀
        (maskForm W₀ S_new F_ok (Form.project (CVal.neutral (CHead.const c us nbe.Class.Constructor) args) n i r)) := by
  have hfc : S_new c = false := hin.1.1
  have hd0 : W₀.decl c = some d := (hSub.decl_clean c hfc).trans h1
  have hfn : S_new n = false := hin.2
  have h5' : NeverZeroOwner W₀ n := by
    obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u, hdn, hkn, hlv, hpos⟩ := h5
    exact ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u,
      (hSub.decl_clean n hfn).trans hdn, hkn, hl.symm ▸ hlv, hpos⟩
  exact ⟨cleanSpine_getElem? hin.1.2 h4, .ctorProjNever hd0 h2 (by rw [maskSpine_length]; exact h3) (maskSpine_getElem? W₀ S_new F_ok h4) h5'⟩

private theorem strengthen_neutralProj
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {s : CVal}
    {n : U32}
    {i : Nat}
    (h1 : ProjStuck W s n i)
    {Δ₀ : Ctx}
    (hin : CleanInputs W₀ S_new F_ok (Form.project s n i (CVal.neutral (CHead.proj n i s) ([])))) :
    CleanOutputs W₀ S_new F_ok (Form.project s n i (CVal.neutral (CHead.proj n i s) ([]))) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.project s n i (CVal.neutral (CHead.proj n i s) ([])))) := by
  refine ⟨⟨⟨hin.2, hin.1⟩, trivial⟩, .neutralProj ?_⟩
  cases s with
  | neutral hd args =>
    cases hd with
    | const c us cls =>
      cases cls with
      | Constructor =>
        obtain ⟨d, hd, hbad⟩ := h1
        exact ⟨d, (hSub.decl_clean c hin.1.1).trans hd, fun n' p f hdk => by
          rw [maskSpine_length]; exact hbad n' p f hdk⟩
      | _ => trivial
    | _ => trivial
  | str _ => trivial
  | _ => cases h1

private theorem strengthen_strNil
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hk : W₀.known = W.known)
    {Δ : Ctx}
    {check : Bool}
    {ch : U32}
    {ni : U32}
    {co : U32}
    {cn : U32}
    {ol : U32}
    {chC : CVal}
    {niC : CVal}
    {r : CVal}
    {T : CVal}
    (h1 : W.Known W.known.char_ ch)
    (h2 : W.Known W.known.list_nil ni)
    (h3 : W.known.list_cons = some co)
    (h4 : W.known.char_of_nat = some cn)
    (h5 : W.Known W.known.string_of_list ol)
    (h6 : W.Named ch ([]) chC)
    (h7 : W.Named ni ([Lvl.zero]) niC)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply niC chC r) →
          CleanOutputs W₀ S_new F_ok (Form.apply niC chC r) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply niC chC r)))
    (ih2 : check = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.vtype Grade.full r T) →
            CleanOutputs W₀ S_new F_ok (Form.vtype Grade.full r T) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.full r T)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.strList check ([]) r)) :
    CleanOutputs W₀ S_new F_ok (Form.strList check ([]) r) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.strList check ([]) r)) := by
  have hSK := hin
  have hfCh := hSK.2.2.1 _ (hk ▸ h1.1)
  have hfNi := hSK.2.2.2.2.2.1 _ (hk ▸ h2.1)
  have hfOl := hSK.2.1 _ (hk ▸ h5.1)
  obtain ⟨h6', cCh⟩ := hSub.named_of_clean (F_ok := F_ok) hfCh h6
  obtain ⟨h7', cNi⟩ := hSub.named_of_clean (F_ok := F_ok) hfNi h7
  obtain ⟨cr, dr⟩ := ih1 hLoc ⟨cNi, cCh⟩
  exact ⟨cr, .strNil (hSub.known_of_clean hfCh ⟨hk.symm ▸ h1.1, h1.2⟩)
    (hSub.known_of_clean hfNi ⟨hk.symm ▸ h2.1, h2.2⟩)
    (hk.symm ▸ h3) (hk.symm ▸ h4)
    (hSub.known_of_clean hfOl ⟨hk.symm ▸ h5.1, h5.2⟩)
    h6' h7' dr (fun hc => (ih2 hc hLoc cr).2)⟩

private theorem strengthen_strCons
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hk : W₀.known = W.known)
    {Δ : Ctx}
    {check : Bool}
    {c : Char}
    {cs : List Char}
    {ch : U32}
    {co : U32}
    {cn : U32}
    {chC : CVal}
    {coC : CVal}
    {cnC : CVal}
    {L : CVal}
    {C1 : CVal}
    {Ch : CVal}
    {P : CVal}
    {r : CVal}
    {T : CVal}
    (h2 : W.Known W.known.char_ ch)
    (h3 : W.Known W.known.list_cons co)
    (h4 : W.Known W.known.char_of_nat cn)
    (h5 : W.Named ch ([]) chC)
    (h6 : W.Named co ([Lvl.zero]) coC)
    (h7 : W.Named cn ([]) cnC)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.strList check cs L) →
          CleanOutputs W₀ S_new F_ok (Form.strList check cs L) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.strList check cs L)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply coC chC C1) →
          CleanOutputs W₀ S_new F_ok (Form.apply coC chC C1) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply coC chC C1)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply cnC (CVal.nat c.toNat) Ch) →
          CleanOutputs W₀ S_new F_ok (Form.apply cnC (CVal.nat c.toNat) Ch) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply cnC (CVal.nat c.toNat) Ch)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply C1 Ch P) →
          CleanOutputs W₀ S_new F_ok (Form.apply C1 Ch P) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply C1 Ch P)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply P L r) →
          CleanOutputs W₀ S_new F_ok (Form.apply P L r) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply P L r)))
    (ih6 : check = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.vtype Grade.full r T) →
            CleanOutputs W₀ S_new F_ok (Form.vtype Grade.full r T) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.full r T)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.strList check (c :: cs) r)) :
    CleanOutputs W₀ S_new F_ok (Form.strList check (c :: cs) r) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.strList check (c :: cs) r)) := by
  have hSK := hin
  have hfCh := hSK.2.2.1 _ (hk ▸ h2.1)
  have hfCo := hSK.2.2.2.2.2.2 _ (hk ▸ h3.1)
  have hfCn := hSK.2.2.2.1 _ (hk ▸ h4.1)
  obtain ⟨cL, dL⟩ := ih1 hLoc hSK
  obtain ⟨h5', cCh⟩ := hSub.named_of_clean (F_ok := F_ok) hfCh h5
  obtain ⟨h6', cCo⟩ := hSub.named_of_clean (F_ok := F_ok) hfCo h6
  obtain ⟨h7', cCn⟩ := hSub.named_of_clean (F_ok := F_ok) hfCn h7
  obtain ⟨c1, d1⟩ := ih2 hLoc ⟨cCo, cCh⟩
  obtain ⟨c2, d2⟩ := ih3 hLoc ⟨cCn, trivial⟩
  obtain ⟨c3, d3⟩ := ih4 hLoc ⟨c1, c2⟩
  obtain ⟨cr, dr⟩ := ih5 hLoc ⟨c3, cL⟩
  exact ⟨cr, .strCons dL
    (hSub.known_of_clean hfCh ⟨hk.symm ▸ h2.1, h2.2⟩)
    (hSub.known_of_clean hfCo ⟨hk.symm ▸ h3.1, h3.2⟩)
    (hSub.known_of_clean hfCn ⟨hk.symm ▸ h4.1, h4.2⟩)
    h5' h6' h7' d1 d2 d3 dr (fun hc => (ih6 hc hLoc cr).2)⟩

private theorem strengthen_strCtor
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hn : W₀.node = W.node)
    (hk : W₀.known = W.known)
    {Δ : Ctx}
    {e : U32}
    {s : alloc.sync.Arc String}
    {L : CVal}
    {ol : U32}
    {olC : CVal}
    {r : CVal}
    (h1 : W.node e = some (expr_ast.Node.Str s))
    (h3 : W.StringWrapper ol)
    (h4 : W.Named ol ([]) olC)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.strList false (String.toList s) L) →
          CleanOutputs W₀ S_new F_ok (Form.strList false (String.toList s) L) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.strList false (String.toList s) L)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply olC L r) →
          CleanOutputs W₀ S_new F_ok (Form.apply olC L r) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply olC L r)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.strCtor (CVal.str e) r)) :
    CleanOutputs W₀ S_new F_ok (Form.strCtor (CVal.str e) r) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.strCtor (CVal.str e) r)) := by
  have hSK := hin
  obtain ⟨hkn, d, value, hints, dom, body, hd, hdk, hs, hval⟩ := h3
  have hfOl := hSK.2.1 _ (hk ▸ hkn)
  obtain ⟨cL, dL⟩ := ih1 hLoc hSK
  obtain ⟨h4', cOl⟩ := hSub.named_of_clean (F_ok := F_ok) hfOl h4
  obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cOl, cL⟩
  exact ⟨cr, .strCtor (hn.symm ▸ h1) dL
    ⟨hk.symm ▸ hkn, d, value, hints, dom, body, (hSub.decl_clean _ hfOl).trans hd, hdk, hs, hn.symm ▸ hval⟩
    h4' dr⟩

private theorem strengthen_stepNative
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    (hk : W₀.known = W.known)
    {Δ : Ctx}
    {n : U32}
    {us : List Lvl}
    {a : CVal}
    {b : CVal}
    {op : native.Op}
    {x : Nat}
    {y : Nat}
    {r : CVal}
    (h1 : W.ClassIs n nbe.Class.Definition)
    (h2 : W.natOp n = some op)
    (h3 : W.authorized n)
    (h6 : NativeResult W op x y r)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.asNat a x) →
          CleanOutputs W₀ S_new F_ok (Form.asNat a x) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.asNat a x)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.asNat b y) →
          CleanOutputs W₀ S_new F_ok (Form.asNat b y) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.asNat b y)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us nbe.Class.Definition) ([a, b])) r)) :
    CleanOutputs W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us nbe.Class.Definition) ([a, b])) r) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us nbe.Class.Definition) ([a, b])) r)) := by
  have hfn : S_new n = false := hin.1
  obtain ⟨_, d1⟩ := ih1 hLoc hin.2.1
  obtain ⟨_, d2⟩ := ih2 hLoc hin.2.2.1
  have h6' : NativeResult W₀ op x y (maskVal W₀ S_new F_ok r) ∧ CleanVal W₀ S_new F_ok r := by
    cases op with
    | Beq =>
      simp only [NativeResult] at h6 ⊢
      by_cases hxy : (x == y) = true
      · simp only [hxy] at h6 ⊢
        obtain ⟨b', hrs, hnm⟩ := h6
        have hfb := hKnown.2.2.2.1 b' (hk ▸ hrs.1)
        obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
        exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
      · simp only [hxy] at h6 ⊢
        obtain ⟨b', hrs, hnm⟩ := h6
        have hfb := hKnown.2.2.2.2 b' (hk ▸ hrs.1)
        obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
        exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
    | Ble =>
      simp only [NativeResult] at h6 ⊢
      by_cases hxy : x ≤ y
      · simp only [hxy, ↓reduceIte] at h6 ⊢
        obtain ⟨b', hrs, hnm⟩ := h6
        have hfb := hKnown.2.2.2.1 b' (hk ▸ hrs.1)
        obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
        exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
      · simp only [hxy, ↓reduceIte] at h6 ⊢
        obtain ⟨b', hrs, hnm⟩ := h6
        have hfb := hKnown.2.2.2.2 b' (hk ▸ hrs.1)
        obtain ⟨hnm', cb⟩ := hSub.named_of_clean (F_ok := F_ok) hfb hnm
        exact ⟨⟨b', hSub.reservedSafe_of_clean hfb ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩, cb⟩
    | _ => simp only [NativeResult] at h6 ⊢; subst h6; exact ⟨rfl, trivial⟩
  exact ⟨h6'.2, .stepNative (hSub.classIs_of_clean hfn h1) (hSub.natOp_eq.symm ▸ h2)
    ((hSub.authorized_clean _ hfn).mpr h3) d1 d2 h6'.1⟩

private theorem strengthen_stepDelta
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {n : U32}
    {us : List Lvl}
    {args : List CVal}
    {d : DeclInfo}
    {value : U32}
    {hints : env.Hints}
    {σ₀ : CEnv}
    {hx8 : CVal}
    {r : CVal}
    (h1 : W.decl n = some d)
    (h2 : d.kind = env.Kind.Definition value hints)
    (h3 : d.Safe)
    (h4 : d.params.length = us.length)
    (h5 : σ₀.IsRoot d.params us)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ₀ value hx8) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ₀ value hx8) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ₀ value hx8)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.applySpine hx8 args r) →
          CleanOutputs W₀ S_new F_ok (Form.applySpine hx8 args r) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.applySpine hx8 args r)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us nbe.Class.Definition) args) r)) :
    CleanOutputs W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us nbe.Class.Definition) args) r) ∧
      Derives W₀ Δ₀
        (maskForm W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us nbe.Class.Definition) args) r)) := by
  have hfn : S_new _ = false := hin.1
  have hd0 := (hSub.decl_clean _ hfn).trans h1
  have hval : CleanTerm W₀ S_new F_ok _ :=
    (hSub.decl_def_clean _ _ _ _ hd0 h3 h2).mono_free (fun _ h => False.elim h)
  obtain ⟨ch, dh⟩ := ih1 hLoc ⟨cleanEnvFor_of_isRoot h5, hval⟩
  obtain ⟨cr, dr⟩ := ih2 hLoc ⟨ch, hin.2⟩
  exact ⟨cr, .stepDelta hd0 h2 h3 h4 (maskEnv_isRoot h5) dh dr⟩

private theorem strengthen_stepQuot
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {n : U32}
    {us : List Lvl}
    {c : nbe.Class}
    {args : List CVal}
    {m0 : CVal}
    {mc : U32}
    {mus : List Lvl}
    {x0 : CVal}
    {x1 : CVal}
    {rep : CVal}
    {f : CVal}
    {r1 : CVal}
    {r : CVal}
    (h1 : c = nbe.Class.QuotLift ∨ c = nbe.Class.QuotInd)
    (h2 : W.ClassIs n c)
    (h3 : args[quotMajor c]? = some m0)
    (h6 : args[OfNat.ofNat 3]? = some f)
    (h9 : W.ClassIs mc nbe.Class.QuotMk)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.whnf m0 (CVal.neutral (CHead.const mc mus nbe.Class.QuotMk) ([x0, x1, rep]))) →
          CleanOutputs W₀ S_new F_ok
              (Form.whnf m0 (CVal.neutral (CHead.const mc mus nbe.Class.QuotMk) ([x0, x1, rep]))) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.whnf m0 (CVal.neutral (CHead.const mc mus nbe.Class.QuotMk) ([x0, x1, rep])))))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.quotCheck n us (List.take (quotMajor c) args)
              (CVal.neutral (CHead.const mc mus nbe.Class.QuotMk) ([x0, x1, rep]))) →
          CleanOutputs W₀ S_new F_ok
              (Form.quotCheck n us (List.take (quotMajor c) args)
                (CVal.neutral (CHead.const mc mus nbe.Class.QuotMk) ([x0, x1, rep]))) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.quotCheck n us (List.take (quotMajor c) args)
                  (CVal.neutral (CHead.const mc mus nbe.Class.QuotMk) ([x0, x1, rep])))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply f rep r1) →
          CleanOutputs W₀ S_new F_ok (Form.apply f rep r1) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply f rep r1)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.applySpine r1 (List.drop (quotMajor c + OfNat.ofNat 1) args) r) →
          CleanOutputs W₀ S_new F_ok (Form.applySpine r1 (List.drop (quotMajor c + OfNat.ofNat 1) args) r) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok (Form.applySpine r1 (List.drop (quotMajor c + OfNat.ofNat 1) args) r)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us c) args) r)) :
    CleanOutputs W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us c) args) r) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.step (CVal.neutral (CHead.const n us c) args) r)) := by
  have hfn : S_new _ = false := hin.1
  have cm0 := cleanSpine_getElem? hin.2 h3
  obtain ⟨cmk, d1⟩ := ih1 hLoc cm0
  have hfmc : S_new _ = false := cmk.1
  obtain ⟨_, d2⟩ := ih2 hLoc ⟨hfn, cleanSpine_take hin.2 _, cmk⟩
  have cf := cleanSpine_getElem? hin.2 h6
  have crep := cmk.2.2.2.1
  obtain ⟨cr1, d3⟩ := ih3 hLoc ⟨cf, crep⟩
  obtain ⟨cr, d4⟩ := ih4 hLoc ⟨cr1, cleanSpine_drop hin.2 _⟩
  rw [maskForm, maskSpine_take] at d2
  rw [maskForm, maskSpine_drop] at d4
  exact ⟨cr, .stepQuot h1 (hSub.classIs_of_clean hfn h2) (maskSpine_getElem? W₀ S_new F_ok h3)
    d1 d2 (maskSpine_getElem? W₀ S_new F_ok h6) d3 d4 (hSub.classIs_of_clean hfmc h9)⟩

private theorem strengthen_litNat
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    (hk : W₀.known = W.known)
    {k : Nat}
    {c : CVal}
    (h1 : NatCtor W k c)
    {Δ₀ : Ctx} :
    CleanOutputs W₀ S_new F_ok (Form.iotaLit (CVal.nat k) c) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.iotaLit (CVal.nat k) c)) := by
  cases k with
  | zero =>
    obtain ⟨z, hrs, hnm⟩ := h1
    have hfz := hKnown.2.1 z (hk ▸ hrs.1)
    obtain ⟨hnm', cc⟩ := hSub.named_of_clean (F_ok := F_ok) hfz hnm
    exact ⟨cc, .litNat ⟨z, hSub.reservedSafe_of_clean hfz ⟨hk.symm ▸ hrs.1, hrs.2⟩, hnm'⟩⟩
  | succ k' =>
    obtain ⟨s, hrs, cls, hf, rfl⟩ := h1
    have hfs := hKnown.2.2.1 s (hk ▸ hrs.1)
    exact ⟨⟨hfs, ⟨trivial, trivial⟩⟩,
      .litNat ⟨s, hSub.reservedSafe_of_clean hfs ⟨hk.symm ▸ hrs.1, hrs.2⟩,
        cls, hSub.classFits_of_clean hfs hf, rfl⟩⟩

private theorem strengthen_checkPositive
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {n : U32}
    {us : List Lvl}
    {pre : List CVal}
    {E : CVal}
    {S : CVal}
    {l : Lvl}
    {c : U32}
    {cus : List Lvl}
    {cargs : List CVal}
    {cd : DeclInfo}
    {cparent : U32}
    {cparams : Usize}
    {fields : Usize}
    {cls : nbe.Class}
    {iargs : List CVal}
    {marked : Bool}
    (h4 : l.Positive)
    (h5 : W.decl c = some cd)
    (h6 : cd.kind = env.Kind.Constructor cparent cparams fields)
    (h7 : UScalar.val cparams ≤ cargs.length ∧ (marked = true → UScalar.val cparams = OfNat.ofNat 0))
    (h9 : UScalar.val cparams ≤ iargs.length)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.majorPremise n us pre E) →
          CleanOutputs W₀ S_new F_ok (Form.majorPremise n us pre E) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.majorPremise n us pre E)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io E S) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io E S) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io E S)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf S (CVal.sort l)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf S (CVal.sort l)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf S (CVal.sort l))))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf E (CVal.neutral (CHead.const cparent cus cls) iargs)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf E (CVal.neutral (CHead.const cparent cus cls) iargs)) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok (Form.whnf E (CVal.neutral (CHead.const cparent cus cls) iargs))))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.convArgs (List.take (UScalar.val cparams) cargs) (List.take (UScalar.val cparams) iargs)) →
          CleanOutputs W₀ S_new F_ok
              (Form.convArgs (List.take (UScalar.val cparams) cargs) (List.take (UScalar.val cparams) iargs)) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.convArgs (List.take (UScalar.val cparams) cargs) (List.take (UScalar.val cparams) iargs))))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok
      (Form.iotaCheck false marked n us pre (CVal.neutral (CHead.const c cus nbe.Class.Constructor) cargs))) :
    CleanOutputs W₀ S_new F_ok
        (Form.iotaCheck false marked n us pre
          (CVal.neutral (CHead.const c cus nbe.Class.Constructor) cargs)) ∧
      Derives W₀ Δ₀
        (maskForm W₀ S_new F_ok
          (Form.iotaCheck false marked n us pre
            (CVal.neutral (CHead.const c cus nbe.Class.Constructor) cargs))) := by
  obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
  obtain ⟨cS, d2⟩ := ih2 hLoc cE
  obtain ⟨_, d3⟩ := ih3 hLoc cS
  have hfc : S_new _ = false := hin.2.2.1
  have hcd0 := (hSub.decl_clean _ hfc).trans h5
  obtain ⟨cI, d4⟩ := ih4 hLoc cE
  obtain ⟨_, d5⟩ := ih5 hLoc ⟨cleanSpine_take hin.2.2.2 _, cleanSpine_take cI.2 _⟩
  rw [maskForm, maskSpine_take, maskSpine_take] at d5
  exact ⟨trivial, .checkPositive d1 d2 d3 h4 hcd0 h6 (by rw [maskSpine_length]; exact h7) d4
    (by rw [maskSpine_length]; exact h9) d5⟩

private theorem strengthen_quotPositive
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {n : U32}
    {l : Lvl}
    {us : List Lvl}
    {pre : List CVal}
    {mc : U32}
    {mus : List Lvl}
    {x0 : CVal}
    {x1 : CVal}
    {rep : CVal}
    {a : CVal}
    {rel : CVal}
    (h1 : l.Positive)
    (h2 : pre[OfNat.ofNat 0]? = some a)
    (h3 : pre[OfNat.ofNat 1]? = some rel)
    (ih : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.convArgs ([x0, x1]) ([a, rel])) →
          CleanOutputs W₀ S_new F_ok (Form.convArgs ([x0, x1]) ([a, rel])) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.convArgs ([x0, x1]) ([a, rel]))))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok
      (Form.quotCheck n (l :: us) pre
        (CVal.neutral (CHead.const mc (l :: mus) nbe.Class.QuotMk) ([x0, x1, rep])))) :
    CleanOutputs W₀ S_new F_ok
        (Form.quotCheck n (l :: us) pre
          (CVal.neutral (CHead.const mc (l :: mus) nbe.Class.QuotMk) ([x0, x1, rep]))) ∧
      Derives W₀ Δ₀
        (maskForm W₀ S_new F_ok
          (Form.quotCheck n (l :: us) pre
            (CVal.neutral (CHead.const mc (l :: mus) nbe.Class.QuotMk) ([x0, x1, rep])))) := by
  have ca := cleanSpine_getElem? hin.2.1 h2
  have cr := cleanSpine_getElem? hin.2.1 h3
  have cx0 := hin.2.2.2.1
  have cx1 := hin.2.2.2.2.1
  obtain ⟨_, d1⟩ := ih hLoc ⟨⟨cx0, cx1, trivial⟩, ⟨ca, cr, trivial⟩⟩
  exact ⟨trivial, .quotPositive h1 (maskSpine_getElem? W₀ S_new F_ok h2)
    (maskSpine_getElem? W₀ S_new F_ok h3) d1⟩

private theorem strengthen_kCtor
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {induct : U32}
    {np : Nat}
    {m : CVal}
    {ty : CVal}
    {i : U32}
    {ls : List Lvl}
    {ci : nbe.Class}
    {targs : List CVal}
    {id : DeclInfo}
    {inp : Usize}
    {ini : Usize}
    {ctors : alloc.vec.Vec U32}
    {rec : Bool}
    {refl : Bool}
    {nst : Usize}
    {all : alloc.vec.Vec U32}
    {res : U32}
    {idx : U32}
    {ctor : U32}
    {ccx20 : CVal}
    {c : CVal}
    {ct : CVal}
    {dir : Bool}
    (h3 : i = induct)
    (h4 : np ≤ targs.length)
    (h5 : W.decl i = some id)
    (h6 : id.kind = env.Kind.Inductive inp ini ctors rec refl nst all res idx)
    (h7 : ctors.val.head? = some ctor)
    (h8 : W.Named ctor ls ccx20)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io m ty) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io m ty) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io m ty)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf ty (CVal.neutral (CHead.const i ls ci) targs)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf ty (CVal.neutral (CHead.const i ls ci) targs)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf ty (CVal.neutral (CHead.const i ls ci) targs))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.applySpine ccx20 (List.take np targs) c) →
          CleanOutputs W₀ S_new F_ok (Form.applySpine ccx20 (List.take np targs) c) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.applySpine ccx20 (List.take np targs) c)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io c ct) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io c ct) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io c ct)))
    (ih5 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ct (CVal.neutral (CHead.const i ls ci) targs)) →
            CleanOutputs W₀ S_new F_ok (Form.conv ct (CVal.neutral (CHead.const i ls ci) targs)) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ct (CVal.neutral (CHead.const i ls ci) targs))))
    (ih6 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv (CVal.neutral (CHead.const i ls ci) targs) ct) →
            CleanOutputs W₀ S_new F_ok (Form.conv (CVal.neutral (CHead.const i ls ci) targs) ct) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv (CVal.neutral (CHead.const i ls ci) targs) ct)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.kCtor induct np m c)) :
    CleanOutputs W₀ S_new F_ok (Form.kCtor induct np m c) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.kCtor induct np m c)) := by
  subst h3
  have hfi : S_new _ = false := hin.1
  have hd0 := (hSub.decl_clean _ hfi).trans h5
  have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h6 (List.mem_of_head? h7))
  obtain ⟨cty, d1⟩ := ih1 hLoc hin.2
  obtain ⟨cI, d2⟩ := ih2 hLoc cty
  obtain ⟨h8', ccc⟩ := hSub.named_of_clean (F_ok := F_ok) hfc h8
  obtain ⟨cc, d3⟩ := ih3 hLoc ⟨ccc, cleanSpine_take cI.2 _⟩
  obtain ⟨cct, d4⟩ := ih4 hLoc cc
  rw [maskForm, maskSpine_take] at d3
  exact ⟨cc, .kCtor d1 d2 rfl (by rw [maskSpine_length]; exact h4) hd0 h6 h7 h8' d3 d4
    (fun hd => (ih5 hd hLoc ⟨cct, cI⟩).2) (fun hd => (ih6 hd hLoc ⟨cI, cct⟩).2)⟩

private theorem strengthen_structEta
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hl : W₀.level = W.level)
    {Δ : Ctx}
    {induct : U32}
    {m : CVal}
    {g : Grade}
    {ty : CVal}
    {ls : List Lvl}
    {ci : nbe.Class}
    {targs : List CVal}
    {isProp : Bool}
    {dx9 : DeclInfo}
    {paramsx10 : Usize}
    {ni : Usize}
    {ctors : alloc.vec.Vec U32}
    {rec : Bool}
    {refl : Bool}
    {nst : Usize}
    {all : alloc.vec.Vec U32}
    {res : U32}
    {idx : U32}
    {ctor : U32}
    {cd : DeclInfo}
    {cparent : U32}
    {cparams : Usize}
    {fields : Usize}
    {cc : CVal}
    {r0 : CVal}
    {r : CVal}
    {ps : List U32}
    {sc : Nat}
    {u : Bool}
    {pa : Bool}
    (h1 : NonrecStructure W induct)
    (h2 : m.EtaGrade g)
    (h6 : W.decl induct = some dx9)
    (h7 : dx9.kind = env.Kind.Inductive paramsx10 ni ctors rec refl nst all res idx)
    (h8 : isProp = true ∨ ∃ lv, W.level res = some lv ∧ (lv.under (CEnv.root dx9.params ls)).Positive)
    (h9 : ctors.val[OfNat.ofNat 0]? = some ctor)
    (h10 : W.decl ctor = some cd)
    (h11 : cd.kind = env.Kind.Constructor cparent cparams fields)
    (h12 : UScalar.val paramsx10 ≤ targs.length)
    (h13 : W.Named ctor ls cc)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ (Δ.rescope ps sc u pa) →
        CleanInputs W₀ S_new F_ok (Form.vtype g m ty) →
          CleanOutputs W₀ S_new F_ok (Form.vtype g m ty) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype g m ty)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf ty (CVal.neutral (CHead.const induct ls ci) targs)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf ty (CVal.neutral (CHead.const induct ls ci) targs)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf ty (CVal.neutral (CHead.const induct ls ci) targs))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.etaProp (CVal.neutral (CHead.const induct ls ci) targs) induct ls targs isProp) →
          CleanOutputs W₀ S_new F_ok
              (Form.etaProp (CVal.neutral (CHead.const induct ls ci) targs) induct ls targs isProp) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.etaProp (CVal.neutral (CHead.const induct ls ci) targs) induct ls targs isProp)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.applySpine cc (List.take (UScalar.val paramsx10) targs) r0) →
          CleanOutputs W₀ S_new F_ok (Form.applySpine cc (List.take (UScalar.val paramsx10) targs) r0) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.applySpine cc (List.take (UScalar.val paramsx10) targs) r0)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.etaFields m induct (OfNat.ofNat 0) (UScalar.val fields) r0 r) →
          CleanOutputs W₀ S_new F_ok (Form.etaFields m induct (OfNat.ofNat 0) (UScalar.val fields) r0 r) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok (Form.etaFields m induct (OfNat.ofNat 0) (UScalar.val fields) r0 r)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.structEta induct m r)) :
    CleanOutputs W₀ S_new F_ok (Form.structEta induct m r) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.structEta induct m r)) := by
  have hfi : S_new _ = false := hin.1
  have hd0 := (hSub.decl_clean _ hfi).trans h6
  have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h7 (List.mem_of_getElem? h9))
  have hcd0 := (hSub.decl_clean _ hfc).trans h10
  obtain ⟨cty, d1⟩ := ih1 (hLoc.rescope _ _ _ _) hin.2
  obtain ⟨cI, d2⟩ := ih2 hLoc cty
  obtain ⟨_, d3⟩ := ih3 hLoc ⟨cI, hfi, cI.2⟩
  obtain ⟨h13', ccc⟩ := hSub.named_of_clean (F_ok := F_ok) hfc h13
  obtain ⟨cr0, d4⟩ := ih4 hLoc ⟨ccc, cleanSpine_take cI.2 _⟩
  obtain ⟨cr, d5⟩ := ih5 hLoc ⟨hin.2, hfi, cr0⟩
  rw [maskForm, maskSpine_take] at d4
  exact ⟨cr, .structEta
    (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h1
        exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
    (mask_etaGrade h2) d1 d2 d3 hd0 h7
    (by rcases h8 with h | ⟨lv, hlv, hpos⟩
        · exact .inl h
        · exact .inr ⟨lv, hl.symm ▸ hlv, hpos⟩)
    h9 hcd0 h11 (by rw [maskSpine_length]; exact h12) h13' d4 d5⟩

private theorem strengthen_proofOnly
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {induct : U32}
    {us : List Lvl}
    {targs : List CVal}
    {d : DeclInfo}
    {params : Usize}
    {ni : Usize}
    {ctors : alloc.vec.Vec U32}
    {rec : Bool}
    {refl : Bool}
    {nst : Usize}
    {all : alloc.vec.Vec U32}
    {res : U32}
    {idx : U32}
    {ctor : U32}
    {T0 : CVal}
    {T : CVal}
    (h1 : W.decl induct = some d)
    (h2 : d.kind = env.Kind.Inductive params ni ctors rec refl nst all res idx)
    (h3 : ctors.val[OfNat.ofNat 0]? = some ctor)
    (h4 : UScalar.val params ≤ targs.length)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.constType ctor us T0) →
          CleanOutputs W₀ S_new F_ok (Form.constType ctor us T0) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.constType ctor us T0)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.instMany T0 (List.take (UScalar.val params) targs) T) →
          CleanOutputs W₀ S_new F_ok (Form.instMany T0 (List.take (UScalar.val params) targs) T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.instMany T0 (List.take (UScalar.val params) targs) T)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.fieldsProofs T) →
          CleanOutputs W₀ S_new F_ok (Form.fieldsProofs T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.fieldsProofs T)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.proofOnly induct us targs)) :
    CleanOutputs W₀ S_new F_ok (Form.proofOnly induct us targs) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.proofOnly induct us targs)) := by
  have hfi : S_new _ = false := hin.1
  have hd0 := (hSub.decl_clean _ hfi).trans h1
  have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h2 (List.mem_of_getElem? h3))
  obtain ⟨cT0, d1⟩ := ih1 hLoc hfc
  obtain ⟨cT, d2⟩ := ih2 hLoc ⟨cT0, cleanSpine_take hin.2 _⟩
  obtain ⟨_, d3⟩ := ih3 hLoc cT
  rw [maskForm, maskSpine_take] at d2
  exact ⟨trivial, .proofOnly hd0 h2 h3 (by rw [maskSpine_length]; exact h4) d1 d2 d3⟩

private theorem strengthen_convLam
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d₁ : U32}
    {σ₁ : CEnv}
    {b₁ : U32}
    {d₂ : U32}
    {σ₂ : CEnv}
    {b₂ : U32}
    {dx : CVal}
    {dy : CVal}
    {k : Nat}
    {bx : CVal}
    {by' : CVal}
    {dirD : Bool}
    {dirB : Bool}
    (h5 : CEnv.Below k σ₁)
    (h6 : CEnv.Below k σ₂)
    (h7 : CVal.Below k dx)
    (h8 : CVal.Below k dy)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy)))
    (ih3 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dx dy) →
            CleanOutputs W₀ S_new F_ok (Form.conv dx dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dx dy)))
    (ih4 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dy dx) →
            CleanOutputs W₀ S_new F_ok (Form.conv dy dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dy dx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by') →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by')))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx) →
          CleanOutputs W₀ S_new F_ok (Form.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx)))
    (ih8 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bx by') →
            CleanOutputs W₀ S_new F_ok (Form.conv bx by') ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bx by')))
    (ih9 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv by' bx) →
            CleanOutputs W₀ S_new F_ok (Form.conv by' bx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv by' bx)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂))) :
    CleanOutputs W₀ S_new F_ok (Form.conv (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂))) := by
  obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
  obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
  obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
  obtain ⟨_, d7⟩ := ih7 hLoc ⟨hin.1.1, hin.1.2.1, hin.1.2.2.2, hin.2.1, hin.2.2.1, hin.2.2.2.2, cdx⟩
  exact ⟨trivial, .convLam d1 d2
    (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
    (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6 d7
    (fun hd => (ih8 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih9 hd hLoc ⟨cby, cbx⟩).2)⟩

private theorem strengthen_convLamNested
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d₁ : U32}
    {σ₁ : CEnv}
    {b₁ : U32}
    {d₂ : U32}
    {σ₂ : CEnv}
    {b₂ : U32}
    {dx : CVal}
    {dy : CVal}
    {k : Nat}
    {bx : CVal}
    {by' : CVal}
    {dirD : Bool}
    {dirB : Bool}
    (h5 : CEnv.Below k σ₁)
    (h6 : CEnv.Below k σ₂)
    (h7 : CVal.Below k dx)
    (h8 : CVal.Below k dy)
    (h11 : IsLam bx)
    (h12 : IsLam by')
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy)))
    (ih3 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dx dy) →
            CleanOutputs W₀ S_new F_ok (Form.conv dx dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dx dy)))
    (ih4 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dy dx) →
            CleanOutputs W₀ S_new F_ok (Form.conv dy dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dy dx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by') →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by')))
    (ih7 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bx by') →
            CleanOutputs W₀ S_new F_ok (Form.conv bx by') ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bx by')))
    (ih8 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv by' bx) →
            CleanOutputs W₀ S_new F_ok (Form.conv by' bx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv by' bx)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂))) :
    CleanOutputs W₀ S_new F_ok (Form.conv (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂))) := by
  obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
  obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
  obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
  exact ⟨trivial, .convLamNested d1 d2
    (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
    (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6
    (mask_isLam h11) (mask_isLam h12)
    (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩

private theorem strengthen_convPi
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {x : CVal}
    {y : CVal}
    {dx : CVal}
    {dy : CVal}
    {k : Nat}
    {bx : CVal}
    {by' : CVal}
    {dirD : Bool}
    {dirB : Bool}
    (h1 : IsPi x)
    (h2 : IsPi y)
    (h7 : CVal.Below k x)
    (h8 : CVal.Below k y)
    (h9 : CVal.Below k dx)
    (h10 : CVal.Below k dy)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom x dx) →
          CleanOutputs W₀ S_new F_ok (Form.dom x dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom x dx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom y dy) →
          CleanOutputs W₀ S_new F_ok (Form.dom y dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom y dy)))
    (ih3 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dx dy) →
            CleanOutputs W₀ S_new F_ok (Form.conv dx dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dx dy)))
    (ih4 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dy dx) →
            CleanOutputs W₀ S_new F_ok (Form.conv dy dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dy dx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst x (CVal.rigidVar k dx) bx) →
          CleanOutputs W₀ S_new F_ok (Form.inst x (CVal.rigidVar k dx) bx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst x (CVal.rigidVar k dx) bx)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst y (CVal.rigidVar k dx) by') →
          CleanOutputs W₀ S_new F_ok (Form.inst y (CVal.rigidVar k dx) by') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst y (CVal.rigidVar k dx) by')))
    (ih7 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bx by') →
            CleanOutputs W₀ S_new F_ok (Form.conv bx by') ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bx by')))
    (ih8 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv by' bx) →
            CleanOutputs W₀ S_new F_ok (Form.conv by' bx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv by' bx)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv x y)) :
    CleanOutputs W₀ S_new F_ok (Form.conv x y) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv x y)) := by
  obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
  obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
  obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
  exact ⟨trivial, .convPi (mask_isPi h1) (mask_isPi h2) d1 d2
    (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
    (mask_below.1 h7) (mask_below.1 h8) (mask_below.1 h9) (mask_below.1 h10) d5 d6
    (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩

private theorem strengthen_convPiUnused
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {x : CVal}
    {y : CVal}
    {dx : CVal}
    {dy : CVal}
    {bx : CVal}
    {by' : CVal}
    {dirD : Bool}
    {dirB : Bool}
    (h1 : IsPi x)
    (h2 : IsPi y)
    (h3 : PiAvoids W x)
    (h4 : PiAvoids W y)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom x dx) →
          CleanOutputs W₀ S_new F_ok (Form.dom x dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom x dx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom y dy) →
          CleanOutputs W₀ S_new F_ok (Form.dom y dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom y dy)))
    (ih3 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dx dy) →
            CleanOutputs W₀ S_new F_ok (Form.conv dx dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dx dy)))
    (ih4 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dy dx) →
            CleanOutputs W₀ S_new F_ok (Form.conv dy dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dy dx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst x CVal.unused bx) →
          CleanOutputs W₀ S_new F_ok (Form.inst x CVal.unused bx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst x CVal.unused bx)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst y CVal.unused by') →
          CleanOutputs W₀ S_new F_ok (Form.inst y CVal.unused by') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst y CVal.unused by')))
    (ih7 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bx by') →
            CleanOutputs W₀ S_new F_ok (Form.conv bx by') ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bx by')))
    (ih8 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv by' bx) →
            CleanOutputs W₀ S_new F_ok (Form.conv by' bx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv by' bx)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv x y)) :
    CleanOutputs W₀ S_new F_ok (Form.conv x y) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv x y)) := by
  obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
  obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, trivial⟩
  obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, trivial⟩
  exact ⟨trivial, .convPiUnused (mask_isPi h1) (mask_isPi h2)
    (piAvoids_mask_world_eq hn h3) (piAvoids_mask_world_eq hn h4) d1 d2
    (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
    d5 d6
    (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩

private theorem strengthen_convNatZero
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hk : W₀.known = W.known)
    {x : CVal}
    {y : CVal}
    (h1 : NatZeroV W x)
    (h2 : NatZeroV W y)
    {Δ₀ : Ctx} :
    CleanOutputs W₀ S_new F_ok (Form.conv x y) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv x y)) := by
  have hz : ∀ v, NatZeroV W v → NatZeroV W₀ (maskVal W₀ S_new F_ok v) := fun v hv => by
    cases v with
    | nat k => cases k <;> exact hv
    | neutral hd args =>
      cases hd with
      | const z us cls =>
        cases cls <;> cases args <;> simp [NatZeroV, maskVal, maskHead, maskSpine, hk] at hv ⊢
        exact hv
      | _ => cases hv
    | _ => cases hv
  exact ⟨trivial, .convNatZero (hz _ h1) (hz _ h2)⟩

private theorem strengthen_convNatPred
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hk : W₀.known = W.known)
    {Δ : Ctx}
    {x : CVal}
    {y : CVal}
    {px : CVal}
    {py : CVal}
    {dir : Bool}
    (h1 : NatPredV W x px)
    (h2 : NatPredV W y py)
    (ih1 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv px py) →
            CleanOutputs W₀ S_new F_ok (Form.conv px py) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv px py)))
    (ih2 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv py px) →
            CleanOutputs W₀ S_new F_ok (Form.conv py px) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv py px)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv x y)) :
    CleanOutputs W₀ S_new F_ok (Form.conv x y) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv x y)) := by
  have hp : ∀ v p, CleanVal W₀ S_new F_ok v → NatPredV W v p →
      NatPredV W₀ (maskVal W₀ S_new F_ok v) (maskVal W₀ S_new F_ok p) ∧ CleanVal W₀ S_new F_ok p := by
    intro v p cv hnp
    cases v with
    | nat k =>
      cases k with
      | zero => cases hnp
      | succ k' => simp [NatPredV] at hnp; subst hnp; exact ⟨rfl, trivial⟩
    | neutral hd args =>
      cases hd with
      | const s us cls =>
        cases cls with
        | Constructor =>
          cases args with
          | cons a rest =>
            cases rest with
            | nil => rcases hnp with ⟨hkn, rfl⟩; exact ⟨⟨hk.symm ▸ hkn, rfl⟩, cv.2.1⟩
            | cons _ _ => cases hnp
          | nil => cases hnp
        | _ => cases hnp
      | _ => cases hnp
    | _ => cases hnp
  obtain ⟨h1', cpx⟩ := hp _ _ hin.1 h1
  obtain ⟨h2', cpy⟩ := hp _ _ hin.2 h2
  exact ⟨trivial, .convNatPred h1' h2'
    (fun hd => (ih1 hd hLoc ⟨cpx, cpy⟩).2) (fun hd => (ih2 hd hLoc ⟨cpy, cpx⟩).2)⟩

private theorem strengthen_convEta
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d : U32}
    {σ : CEnv}
    {b : U32}
    {h : CHead}
    {args : List CVal}
    {t : CVal}
    {P : CVal}
    {dl : CVal}
    {dt : CVal}
    {k : Nat}
    {bl : CVal}
    {bo : CVal}
    {ps : List U32}
    {sc : Nat}
    {u : Bool}
    {pa : Bool}
    {tl : CVal}
    {tb : CVal}
    {dirD : Bool}
    {dirT : Bool}
    {dirB : Bool}
    (h3 : IsPi P)
    (h8 : CEnv.Below k σ)
    (h9 : CVal.Below k (CVal.neutral h args))
    (h10 : CVal.Below k P)
    (h11 : CVal.Below k dl)
    (h12 : CVal.Below k dt)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io (CVal.neutral h args) t) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io (CVal.neutral h args) t) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io (CVal.neutral h args) t)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf t P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf t P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf t P)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d σ b) dl) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d σ b) dl) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d σ b) dl)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom P dt) →
          CleanOutputs W₀ S_new F_ok (Form.dom P dt) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P dt)))
    (ih5 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dl dt) →
            CleanOutputs W₀ S_new F_ok (Form.conv dl dt) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dl dt)))
    (ih6 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dt dl) →
            CleanOutputs W₀ S_new F_ok (Form.conv dt dl) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dt dl)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d σ b) (CVal.rigidVar k dl) bl) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d σ b) (CVal.rigidVar k dl) bl) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d σ b) (CVal.rigidVar k dl) bl)))
    (ih8 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.neutral h args) (CVal.rigidVar k dl) bo) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.neutral h args) (CVal.rigidVar k dl) bo) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.neutral h args) (CVal.rigidVar k dl) bo)))
    (ih9 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ (Δ.rescope ps sc u pa) →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k dl)) b tl) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k dl)) b tl) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k dl)) b tl)))
    (ih10 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ (Δ.rescope ps sc u pa) →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.full bo tb) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.full bo tb) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.full bo tb)))
    (ih11 : dirT = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tl tb) →
            CleanOutputs W₀ S_new F_ok (Form.conv tl tb) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tl tb)))
    (ih12 : dirT = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tb tl) →
            CleanOutputs W₀ S_new F_ok (Form.conv tb tl) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tb tl)))
    (ih13 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bl bo) →
            CleanOutputs W₀ S_new F_ok (Form.conv bl bo) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bl bo)))
    (ih14 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bo bl) →
            CleanOutputs W₀ S_new F_ok (Form.conv bo bl) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bo bl)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv (CVal.lam d σ b) (CVal.neutral h args))) :
    CleanOutputs W₀ S_new F_ok (Form.conv (CVal.lam d σ b) (CVal.neutral h args)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv (CVal.lam d σ b) (CVal.neutral h args))) := by
  obtain ⟨ct, d1⟩ := ih1 hLoc hin.2
  obtain ⟨cP, d2⟩ := ih2 hLoc ct
  obtain ⟨cdl, d3⟩ := ih3 hLoc hin.1
  obtain ⟨cdt, d4⟩ := ih4 hLoc cP
  obtain ⟨cbl, d7⟩ := ih7 hLoc ⟨hin.1, ⟨cdl, trivial⟩⟩
  obtain ⟨cbo, d8⟩ := ih8 hLoc ⟨hin.2, ⟨cdl, trivial⟩⟩
  obtain ⟨ctl, d9⟩ := ih9 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hin.1.2.2.2 ⟨cdl, trivial⟩, hin.1.2.1⟩
  obtain ⟨ctb, d10⟩ := ih10 (hLoc.rescope _ _ _ _) cbo
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdl, trivial⟩] at d9
  exact ⟨trivial, .convEta d1 d2 (mask_isPi h3) d3 d4
    (fun hd => (ih5 hd hLoc ⟨cdl, cdt⟩).2) (fun hd => (ih6 hd hLoc ⟨cdt, cdl⟩).2)
    (mask_below.2.2 h8) (mask_below.1 h9) (mask_below.1 h10) (mask_below.1 h11)
    (mask_below.1 h12) d7 d8 d9 d10
    (fun hd => (ih11 hd hLoc ⟨ctl, ctb⟩).2) (fun hd => (ih12 hd hLoc ⟨ctb, ctl⟩).2)
    (fun hd => (ih13 hd hLoc ⟨cbl, cbo⟩).2) (fun hd => (ih14 hd hLoc ⟨cbo, cbl⟩).2)⟩

private theorem strengthen_convEtaR
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d : U32}
    {σ : CEnv}
    {b : U32}
    {h : CHead}
    {args : List CVal}
    {t : CVal}
    {P : CVal}
    {dl : CVal}
    {dt : CVal}
    {k : Nat}
    {bl : CVal}
    {bo : CVal}
    {ps : List U32}
    {sc : Nat}
    {u : Bool}
    {pa : Bool}
    {tl : CVal}
    {tb : CVal}
    {dirD : Bool}
    {dirT : Bool}
    {dirB : Bool}
    (h3 : IsPi P)
    (h8 : CEnv.Below k σ)
    (h9 : CVal.Below k (CVal.neutral h args))
    (h10 : CVal.Below k P)
    (h11 : CVal.Below k dl)
    (h12 : CVal.Below k dt)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io (CVal.neutral h args) t) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io (CVal.neutral h args) t) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io (CVal.neutral h args) t)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf t P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf t P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf t P)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d σ b) dl) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d σ b) dl) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d σ b) dl)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom P dt) →
          CleanOutputs W₀ S_new F_ok (Form.dom P dt) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P dt)))
    (ih5 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dl dt) →
            CleanOutputs W₀ S_new F_ok (Form.conv dl dt) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dl dt)))
    (ih6 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv dt dl) →
            CleanOutputs W₀ S_new F_ok (Form.conv dt dl) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dt dl)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d σ b) (CVal.rigidVar k dl) bl) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d σ b) (CVal.rigidVar k dl) bl) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d σ b) (CVal.rigidVar k dl) bl)))
    (ih8 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.neutral h args) (CVal.rigidVar k dl) bo) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.neutral h args) (CVal.rigidVar k dl) bo) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.neutral h args) (CVal.rigidVar k dl) bo)))
    (ih9 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ (Δ.rescope ps sc u pa) →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k dl)) b tl) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k dl)) b tl) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k dl)) b tl)))
    (ih10 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ (Δ.rescope ps sc u pa) →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.full bo tb) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.full bo tb) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.full bo tb)))
    (ih11 : dirT = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tl tb) →
            CleanOutputs W₀ S_new F_ok (Form.conv tl tb) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tl tb)))
    (ih12 : dirT = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tb tl) →
            CleanOutputs W₀ S_new F_ok (Form.conv tb tl) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tb tl)))
    (ih13 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bl bo) →
            CleanOutputs W₀ S_new F_ok (Form.conv bl bo) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bl bo)))
    (ih14 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv bo bl) →
            CleanOutputs W₀ S_new F_ok (Form.conv bo bl) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bo bl)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv (CVal.neutral h args) (CVal.lam d σ b))) :
    CleanOutputs W₀ S_new F_ok (Form.conv (CVal.neutral h args) (CVal.lam d σ b)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv (CVal.neutral h args) (CVal.lam d σ b))) := by
  obtain ⟨ct, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cP, d2⟩ := ih2 hLoc ct
  obtain ⟨cdl, d3⟩ := ih3 hLoc hin.2
  obtain ⟨cdt, d4⟩ := ih4 hLoc cP
  obtain ⟨cbl, d7⟩ := ih7 hLoc ⟨hin.2, ⟨cdl, trivial⟩⟩
  obtain ⟨cbo, d8⟩ := ih8 hLoc ⟨hin.1, ⟨cdl, trivial⟩⟩
  obtain ⟨ctl, d9⟩ := ih9 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hin.2.2.2.2 ⟨cdl, trivial⟩, hin.2.2.1⟩
  obtain ⟨ctb, d10⟩ := ih10 (hLoc.rescope _ _ _ _) cbo
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdl, trivial⟩] at d9
  exact ⟨trivial, .convEtaR d1 d2 (mask_isPi h3) d3 d4
    (fun hd => (ih5 hd hLoc ⟨cdl, cdt⟩).2) (fun hd => (ih6 hd hLoc ⟨cdt, cdl⟩).2)
    (mask_below.2.2 h8) (mask_below.1 h9) (mask_below.1 h10) (mask_below.1 h11)
    (mask_below.1 h12) d7 d8 d9 d10
    (fun hd => (ih11 hd hLoc ⟨ctl, ctb⟩).2) (fun hd => (ih12 hd hLoc ⟨ctb, ctl⟩).2)
    (fun hd => (ih13 hd hLoc ⟨cbl, cbo⟩).2) (fun hd => (ih14 hd hLoc ⟨cbo, cbl⟩).2)⟩

private theorem strengthen_convUnit
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {x : CVal}
    {y : CVal}
    {t : CVal}
    {i : U32}
    {is : List Lvl}
    {targs : List CVal}
    {dx7 : DeclInfo}
    {np : Usize}
    {ni : Usize}
    {ctors : alloc.vec.Vec U32}
    {rec : Bool}
    {refl : Bool}
    {nst : Usize}
    {all : alloc.vec.Vec U32}
    {res : U32}
    {idx : U32}
    {ctor : U32}
    {cd : DeclInfo}
    {cparent : U32}
    {cparams : Usize}
    {ty : CVal}
    {dir : Bool}
    (h1 : ¬IsTypeV x)
    (h2 : ¬IsTypeV y)
    (h5 : NonrecStructure W i)
    (h6 : W.decl i = some dx7)
    (h7 : dx7.kind = env.Kind.Inductive np ni ctors rec refl nst all res idx)
    (h8 : targs.length = UScalar.val np)
    (h9 : ctors.val[OfNat.ofNat 0]? = some ctor)
    (h10 : W.decl ctor = some cd)
    (h11 : cd.kind = env.Kind.Constructor cparent cparams (OfNat.ofNat 0)#usize)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io x t) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io x t) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io x t)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf t (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf t (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs)) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok (Form.whnf t (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io y ty) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io y ty) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io y ty)))
    (ih4 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs) ty) →
            CleanOutputs W₀ S_new F_ok (Form.conv (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs) ty) ∧
              Derives W₀ Δ₀
                (maskForm W₀ S_new F_ok (Form.conv (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs) ty)))
    (ih5 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ty (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs)) →
            CleanOutputs W₀ S_new F_ok (Form.conv ty (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs)) ∧
              Derives W₀ Δ₀
                (maskForm W₀ S_new F_ok (Form.conv ty (CVal.neutral (CHead.const i is nbe.Class.Inductive) targs))))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.conv x y)) :
    CleanOutputs W₀ S_new F_ok (Form.conv x y) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv x y)) := by
  obtain ⟨ct, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cI, d2⟩ := ih2 hLoc ct
  have hfi : S_new _ = false := cI.1
  have hd0 := (hSub.decl_clean _ hfi).trans h6
  have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h7 (List.mem_of_getElem? h9))
  have hcd0 := (hSub.decl_clean _ hfc).trans h10
  obtain ⟨cty, d3⟩ := ih3 hLoc hin.2
  exact ⟨trivial, .convUnit (mask_not_isTypeV h1) (mask_not_isTypeV h2)
    d1 d2
    (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h5
        exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
    hd0 h7 (by rw [maskSpine_length]; exact h8) h9 hcd0 h11 d3
    (fun hd => (ih4 hd hLoc ⟨cI, cty⟩).2) (fun hd => (ih5 hd hLoc ⟨cty, cI⟩).2)⟩

private theorem strengthen_etaConv
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {x : CVal}
    {c : U32}
    {cus : List Lvl}
    {yargs : List CVal}
    {cd : DeclInfo}
    {induct : U32}
    {params : Usize}
    {fields : Usize}
    {tx : CVal}
    {ty : CVal}
    {dir : Bool}
    (h1 : ¬IsTypeV x)
    (h2 : W.decl c = some cd)
    (h3 : cd.kind = env.Kind.Constructor induct params fields)
    (h4 : NonrecStructure W induct)
    (h5 : yargs.length = UScalar.val params + UScalar.val fields)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io x tx) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io x tx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io x tx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.vtype Grade.io (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty) →
          CleanOutputs W₀ S_new F_ok
              (Form.vtype Grade.io (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.vtype Grade.io (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty)))
    (ih3 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tx ty) →
            CleanOutputs W₀ S_new F_ok (Form.conv tx ty) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tx ty)))
    (ih4 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ty tx) →
            CleanOutputs W₀ S_new F_ok (Form.conv ty tx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ty tx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.etaConvFields x induct (OfNat.ofNat 0) (List.drop (UScalar.val params) yargs)) →
          CleanOutputs W₀ S_new F_ok
              (Form.etaConvFields x induct (OfNat.ofNat 0) (List.drop (UScalar.val params) yargs)) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.etaConvFields x induct (OfNat.ofNat 0) (List.drop (UScalar.val params) yargs))))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.etaConv x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs))) :
    CleanOutputs W₀ S_new F_ok (Form.etaConv x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs)) ∧
      Derives W₀ Δ₀
        (maskForm W₀ S_new F_ok (Form.etaConv x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs))) := by
  have hfc : S_new _ = false := hin.2.1
  have hcd0 := (hSub.decl_clean _ hfc).trans h2
  have hfi := hSub.row_closed _ _ _ hcd0 (.ctorInduct hcd0 h3)
  obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cty, d2⟩ := ih2 hLoc hin.2
  have d5 := (ih5 hLoc ⟨hin.1, hfi, cleanSpine_drop hin.2.2 _⟩).2
  rw [maskForm, maskSpine_drop] at d5
  exact ⟨trivial, .etaConv (mask_not_isTypeV h1) hcd0 h3
    (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h4
        exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
    (by rw [maskSpine_length]; exact h5) d1 d2
    (fun hd => (ih3 hd hLoc ⟨ctx, cty⟩).2) (fun hd => (ih4 hd hLoc ⟨cty, ctx⟩).2) d5⟩

private theorem strengthen_etaConvPartial
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {x : CVal}
    {c : U32}
    {cus : List Lvl}
    {yargs : List CVal}
    {cd : DeclInfo}
    {induct : U32}
    {params : Usize}
    {fields : Usize}
    {tx : CVal}
    {ty : CVal}
    {dir : Bool}
    (h1 : ¬IsTypeV x)
    (h2 : W.decl c = some cd)
    (h3 : cd.kind = env.Kind.Constructor induct params fields)
    (h4 : NonrecStructure W induct)
    (h5 : yargs.length < UScalar.val params + UScalar.val fields)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.io x tx) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.io x tx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.io x tx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.vtype Grade.io (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty) →
          CleanOutputs W₀ S_new F_ok
              (Form.vtype Grade.io (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.vtype Grade.io (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty)))
    (ih3 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tx ty) →
            CleanOutputs W₀ S_new F_ok (Form.conv tx ty) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tx ty)))
    (ih4 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ty tx) →
            CleanOutputs W₀ S_new F_ok (Form.conv ty tx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ty tx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok
            (Form.etaConvUnder x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty) →
          CleanOutputs W₀ S_new F_ok
              (Form.etaConvUnder x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok
                (Form.etaConvUnder x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs) ty)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.etaConv x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs))) :
    CleanOutputs W₀ S_new F_ok (Form.etaConv x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs)) ∧
      Derives W₀ Δ₀
        (maskForm W₀ S_new F_ok (Form.etaConv x (CVal.neutral (CHead.const c cus nbe.Class.Constructor) yargs))) := by
  have hfc : S_new _ = false := hin.2.1
  have hcd0 := (hSub.decl_clean _ hfc).trans h2
  have hfi := hSub.row_closed _ _ _ hcd0 (.ctorInduct hcd0 h3)
  obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cty, d2⟩ := ih2 hLoc hin.2
  have d5 := (ih5 hLoc ⟨hin.1, hin.2, cty⟩).2
  exact ⟨trivial, .etaConvPartial (mask_not_isTypeV h1) hcd0 h3
    (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h4
        exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
    (by rw [maskSpine_length]; exact h5) d1 d2
    (fun hd => (ih3 hd hLoc ⟨ctx, cty⟩).2) (fun hd => (ih4 hd hLoc ⟨cty, ctx⟩).2) d5⟩

private theorem strengthen_congPi
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d₁ : U32}
    {σ₁ : CEnv}
    {b₁ : U32}
    {d₂ : U32}
    {σ₂ : CEnv}
    {b₂ : U32}
    {dx : CVal}
    {dy : CVal}
    {k : Nat}
    {bx : CVal}
    {by' : CVal}
    {dirD : Bool}
    {dirB : Bool}
    (h5 : CEnv.Below k σ₁)
    (h6 : CEnv.Below k σ₂)
    (h7 : CVal.Below k dx)
    (h8 : CVal.Below k dy)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.pi d₁ σ₁ b₁) dx) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.pi d₁ σ₁ b₁) dx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.pi d₁ σ₁ b₁) dx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.pi d₂ σ₂ b₂) dy) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.pi d₂ σ₂ b₂) dy) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.pi d₂ σ₂ b₂) dy)))
    (ih3 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.cong dx dy) →
            CleanOutputs W₀ S_new F_ok (Form.cong dx dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong dx dy)))
    (ih4 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.cong dy dx) →
            CleanOutputs W₀ S_new F_ok (Form.cong dy dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong dy dx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst (CVal.pi d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) →
          CleanOutputs W₀ S_new F_ok (Form.inst (CVal.pi d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst (CVal.pi d₁ σ₁ b₁) (CVal.rigidVar k dx) bx)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst (CVal.pi d₂ σ₂ b₂) (CVal.rigidVar k dx) by') →
          CleanOutputs W₀ S_new F_ok (Form.inst (CVal.pi d₂ σ₂ b₂) (CVal.rigidVar k dx) by') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst (CVal.pi d₂ σ₂ b₂) (CVal.rigidVar k dx) by')))
    (ih7 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.cong bx by') →
            CleanOutputs W₀ S_new F_ok (Form.cong bx by') ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong bx by')))
    (ih8 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.cong by' bx) →
            CleanOutputs W₀ S_new F_ok (Form.cong by' bx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong by' bx)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.cong (CVal.pi d₁ σ₁ b₁) (CVal.pi d₂ σ₂ b₂))) :
    CleanOutputs W₀ S_new F_ok (Form.cong (CVal.pi d₁ σ₁ b₁) (CVal.pi d₂ σ₂ b₂)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong (CVal.pi d₁ σ₁ b₁) (CVal.pi d₂ σ₂ b₂))) := by
  obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
  obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
  obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
  exact ⟨trivial, .congPi d1 d2
    (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
    (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6
    (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩

private theorem strengthen_congBodyLam
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d₁ : U32}
    {σ₁ : CEnv}
    {b₁ : U32}
    {d₂ : U32}
    {σ₂ : CEnv}
    {b₂ : U32}
    {dx : CVal}
    {dy : CVal}
    {k : Nat}
    {bx : CVal}
    {by' : CVal}
    {dirD : Bool}
    {dirB : Bool}
    (h5 : CEnv.Below k σ₁)
    (h6 : CEnv.Below k σ₂)
    (h7 : CVal.Below k dx)
    (h8 : CVal.Below k dy)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d₁ σ₁ b₁) dx)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.lam d₂ σ₂ b₂) dy)))
    (ih3 : dirD = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.cong dx dy) →
            CleanOutputs W₀ S_new F_ok (Form.cong dx dy) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong dx dy)))
    (ih4 : dirD = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.cong dy dx) →
            CleanOutputs W₀ S_new F_ok (Form.cong dy dx) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.cong dy dx)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d₁ σ₁ b₁) (CVal.rigidVar k dx) bx)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by') →
          CleanOutputs W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.apply (CVal.lam d₂ σ₂ b₂) (CVal.rigidVar k dx) by')))
    (ih7 : dirB = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.congBody bx by') →
            CleanOutputs W₀ S_new F_ok (Form.congBody bx by') ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.congBody bx by')))
    (ih8 : dirB = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.congBody by' bx) →
            CleanOutputs W₀ S_new F_ok (Form.congBody by' bx) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.congBody by' bx)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.congBody (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂))) :
    CleanOutputs W₀ S_new F_ok (Form.congBody (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.congBody (CVal.lam d₁ σ₁ b₁) (CVal.lam d₂ σ₂ b₂))) := by
  obtain ⟨cdx, d1⟩ := ih1 hLoc hin.1
  obtain ⟨cdy, d2⟩ := ih2 hLoc hin.2
  obtain ⟨cbx, d5⟩ := ih5 hLoc ⟨hin.1, ⟨cdx, trivial⟩⟩
  obtain ⟨cby, d6⟩ := ih6 hLoc ⟨hin.2, ⟨cdx, trivial⟩⟩
  exact ⟨trivial, .congBodyLam d1 d2
    (fun hd => (ih3 hd hLoc ⟨cdx, cdy⟩).2) (fun hd => (ih4 hd hLoc ⟨cdy, cdx⟩).2)
    (mask_below.2.2 h5) (mask_below.2.2 h6) (mask_below.1 h7) (mask_below.1 h8) d5 d6
    (fun hd => (ih7 hd hLoc ⟨cbx, cby⟩).2) (fun hd => (ih8 hd hLoc ⟨cby, cbx⟩).2)⟩

private theorem strengthen_inferSort
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hn : W₀.node = W.node)
    (hl : W₀.level = W.level)
    {Δ : Ctx}
    {g : Grade}
    {σ : CEnv}
    {e : U32}
    {j : U32}
    {u : Lvl}
    (h1 : W.node e = some (expr_ast.Node.Sort j))
    (h2 : W.level j = some u)
    (h3 : g = Grade.full → Δ.Allows (u.under σ) ∧ (σ.noSubst = true → W.LevelUsesOnly j Δ.params))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ) :
    CleanOutputs W₀ S_new F_ok (Form.infer g σ e (CVal.sort (u.under σ).succ)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g σ e (CVal.sort (u.under σ).succ))) := by
  have hsub := maskEnv_under W₀ S_new F_ok
  change CleanOutputs W₀ S_new F_ok _ ∧
    Derives W₀ Δ₀ (.infer _ (maskEnv W₀ S_new F_ok _) _ (.sort (Lvl.succ (Lvl.under _ _))))
  rw [← hsub]
  exact ⟨trivial, .inferSort (hn.symm ▸ h1) (hl.symm ▸ h2)
    (fun hg => ⟨by rw [Ctx.Allows, hLoc.params_eq, hsub]; exact (h3 hg).1,
      fun hns => by rw [hLoc.params_eq]; exact hSub.levelUsesOnly_of ((h3 hg).2 (by rwa [maskEnv_noSubst] at hns))⟩)⟩

private theorem strengthen_inferConst
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {g : Grade}
    {σx2 : CEnv}
    {e : U32}
    {n : U32}
    {us : expr_ast.universe_args.UniverseArgs}
    {lsx6 : List Lvl}
    {d : DeclInfo}
    {T : CVal}
    (h1 : W.node e = some (expr_ast.Node.Const n us))
    (h2 : W.args us = some lsx6)
    (h3 : W.decl n = some d)
    (h4 : d.params.length = lsx6.length)
    (h5 : g = Grade.full →
      (Δ.unsafe_ = false → d.Safe) ∧
        (∀ u ∈ List.map (fun x => x.under σx2) lsx6, Δ.Allows u) ∧
          (σx2.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params))
    (ih : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.constType n (List.map (fun x => x.under σx2) lsx6) T) →
          CleanOutputs W₀ S_new F_ok (Form.constType n (List.map (fun x => x.under σx2) lsx6) T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.constType n (List.map (fun x => x.under σx2) lsx6) T)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer g σx2 e T)) :
    CleanOutputs W₀ S_new F_ok (Form.infer g σx2 e T) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g σx2 e T)) := by
  have hfn := hin.2.1 _ (.const (hn.symm ▸ h1))
  have hd0 := (hSub.decl_clean _ hfn).trans h3
  obtain ⟨cT, d1⟩ := ih hLoc hfn
  have hmap : ∀ (σ : CEnv) (ls : List Lvl),
      ls.map (·.under (maskEnv W₀ S_new F_ok σ)) = ls.map (·.under σ) :=
    fun σ ls => List.map_congr_left fun u _ => maskEnv_under W₀ S_new F_ok σ u
  exact ⟨cT, .inferConst (hn.symm ▸ h1) (hSub.args_eq.trans h2) hd0 h4
    (fun hg => ⟨fun hu => (h5 hg).1 (hLoc.unsafe_eq ▸ hu),
      fun u hu => by rw [Ctx.Allows, hLoc.params_eq]; rw [hmap] at hu; exact (h5 hg).2.1 u hu,
      fun hns j hj => by rw [hLoc.params_eq]; exact hSub.levelUsesOnly_of ((h5 hg).2.2 (by rwa [maskEnv_noSubst] at hns) j hj)⟩)
    (by rw [hmap]; exact d1)⟩

private theorem strengthen_appIOUses
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {f : U32}
    {a : U32}
    {T : CVal}
    {P : CVal}
    {A : CVal}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.App f a))
    (h4 : IsPi P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.io σ f T) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.io σ f T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io σ f T)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T P)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ a A) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ a A) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ a A)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst P A τ) →
          CleanOutputs W₀ S_new F_ok (Form.inst P A τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst P A τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.io σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.io σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have hf : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
      fun hs => hin.2.2.2 (.appL h1' hs)⟩
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
      fun hs => hin.2.2.2 (.appR h1' hs)⟩
  obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
  obtain ⟨cP, d2⟩ := ih2 hLoc cT
  obtain ⟨cA, d3⟩ := ih3 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
  obtain ⟨cτ, d4⟩ := ih4 hLoc ⟨cP, cA⟩
  exact ⟨cτ, .appIOUses h1' d1 d2 (mask_isPi h4) d3 d4⟩

private theorem strengthen_appIOAvoids
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {f : U32}
    {a : U32}
    {T : CVal}
    {P : CVal}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.App f a))
    (h4 : IsPi P)
    (h5 : PiAvoids W P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.io σ f T) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.io σ f T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io σ f T)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T P)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst P CVal.unused τ) →
          CleanOutputs W₀ S_new F_ok (Form.inst P CVal.unused τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst P CVal.unused τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.io σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.io σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have hf : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
      fun hs => hin.2.2.2 (.appL h1' hs)⟩
  obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
  obtain ⟨cP, d2⟩ := ih2 hLoc cT
  obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨cP, trivial⟩
  exact ⟨cτ, .appIOAvoids h1' d1 d2 (mask_isPi h4) (piAvoids_mask_world_eq hn h5) d3⟩

private theorem strengthen_appFullUses
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {f : U32}
    {a : U32}
    {T : CVal}
    {P : CVal}
    {D : CVal}
    {ta : CVal}
    {dir : Bool}
    {A : CVal}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.App f a))
    (h4 : IsPi P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ f T) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ f T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ f T)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T P)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom P D) →
          CleanOutputs W₀ S_new F_ok (Form.dom P D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P D)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ a ta) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ a ta) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ a ta)))
    (ih5 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv D ta) →
            CleanOutputs W₀ S_new F_ok (Form.conv D ta) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv D ta)))
    (ih6 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ta D) →
            CleanOutputs W₀ S_new F_ok (Form.conv ta D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ta D)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ a A) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ a A) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ a A)))
    (ih8 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst P A τ) →
          CleanOutputs W₀ S_new F_ok (Form.inst P A τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst P A τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have hf : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
      fun hs => hin.2.2.2 (.appL h1' hs)⟩
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
      fun hs => hin.2.2.2 (.appR h1' hs)⟩
  obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
  obtain ⟨cP, d2⟩ := ih2 hLoc cT
  obtain ⟨cD, d3⟩ := ih3 hLoc cP
  obtain ⟨cta, d4⟩ := ih4 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
  obtain ⟨cA, d7⟩ := ih7 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
  obtain ⟨cτ, d8⟩ := ih8 hLoc ⟨cP, cA⟩
  exact ⟨cτ, .appFullUses h1' d1 d2 (mask_isPi h4) d3 d4
    (fun hd => (ih5 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih6 hd hLoc ⟨cta, cD⟩).2) d7 d8⟩

private theorem strengthen_appFullAvoids
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {f : U32}
    {a : U32}
    {T : CVal}
    {P : CVal}
    {D : CVal}
    {ta : CVal}
    {dir : Bool}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.App f a))
    (h4 : IsPi P)
    (h9 : PiAvoids W P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ f T) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ f T) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ f T)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T P)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom P D) →
          CleanOutputs W₀ S_new F_ok (Form.dom P D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P D)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ a ta) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ a ta) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ a ta)))
    (ih5 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv D ta) →
            CleanOutputs W₀ S_new F_ok (Form.conv D ta) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv D ta)))
    (ih6 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ta D) →
            CleanOutputs W₀ S_new F_ok (Form.conv ta D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ta D)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst P CVal.unused τ) →
          CleanOutputs W₀ S_new F_ok (Form.inst P CVal.unused τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst P CVal.unused τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have hf : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' hc), fun i hi => hin.2.2.1 i (.appL h1' hi),
      fun hs => hin.2.2.2 (.appL h1' hs)⟩
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
      fun hs => hin.2.2.2 (.appR h1' hs)⟩
  obtain ⟨cT, d1⟩ := ih1 hLoc ⟨cleanEnvFor_appL h1' hin.1, hf⟩
  obtain ⟨cP, d2⟩ := ih2 hLoc cT
  obtain ⟨cD, d3⟩ := ih3 hLoc cP
  obtain ⟨cta, d4⟩ := ih4 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
  obtain ⟨cτ, d7⟩ := ih7 hLoc ⟨cP, trivial⟩
  exact ⟨cτ, .appFullAvoids h1' d1 d2 (mask_isPi h4) d3 d4
    (fun hd => (ih5 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih6 hd hLoc ⟨cta, cD⟩).2)
    (piAvoids_mask_world_eq hn h9) d7⟩

private theorem strengthen_appFullLamClosed
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {f : U32}
    {dom : U32}
    {body : U32}
    {ax6 : U32}
    {dt : CVal}
    {u : Lvl}
    {d : CVal}
    {k : Nat}
    {bt : CVal}
    {ta : CVal}
    {dir : Bool}
    (h1 : W.node e = some (expr_ast.Node.App f ax6))
    (h2 : W.node f = some (expr_ast.Node.Lam dom body))
    (h6 : CEnv.Below k σ)
    (h7 : CVal.Below k d)
    (h12 : CVal.Below (OfNat.ofNat 0) bt)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ dom dt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ dom dt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ dom dt)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf dt (CVal.sort u))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ dom d) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ dom d) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ dom d)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k d)) body bt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k d)) body bt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k d)) body bt)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ ax6 ta) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ ax6 ta) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ ax6 ta)))
    (ih6 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv d ta) →
            CleanOutputs W₀ S_new F_ok (Form.conv d ta) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv d ta)))
    (ih7 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ta d) →
            CleanOutputs W₀ S_new F_ok (Form.conv ta d) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ta d)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ e bt)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ e bt) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ e bt)) := by
  have h1' := hn.symm ▸ h1
  have h2' := hn.symm ▸ h2
  have hdom : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' (.lamDom h2' hc)),
      fun i hi => hin.2.2.1 i (.appL h1' (.lamDom h2' hi)),
      fun hs => hin.2.2.2 (.appL h1' (.lamDom h2' hs))⟩
  have hbody : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appL h1' (.lamBody h2' hc)),
      fun i hi => hin.2.2.1 i (.appL h1' (.lamBody h2' hi)),
      fun hs => hin.2.2.2 (.appL h1' (.lamBody h2' hs))⟩
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.appR h1' hc), fun i hi => hin.2.2.1 i (.appR h1' hi),
      fun hs => hin.2.2.2 (.appR h1' hs)⟩
  have hσf := cleanEnvFor_appL h1' hin.1
  obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h2' hσf, hdom⟩
  obtain ⟨_, d2⟩ := ih2 hLoc cdt
  obtain ⟨cd, d3⟩ := ih3 hLoc ⟨cleanEnvFor_lamDom h2' hσf, hdom⟩
  obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h2' hσf) ⟨cd, trivial⟩, hbody⟩
  obtain ⟨cta, d5⟩ := ih5 hLoc ⟨cleanEnvFor_appR h1' hin.1, ha⟩
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩] at d4
  exact ⟨cbt, .appFullLamClosed h1' h2' d1 d2 d3 (mask_below.2.2 h6) (mask_below.1 h7) d4 d5
    (fun hd => (ih6 hd hLoc ⟨cd, cta⟩).2) (fun hd => (ih7 hd hLoc ⟨cta, cd⟩).2) (mask_below.1 h12)⟩

private theorem strengthen_lamIO
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {σ' : CEnv}
    {e : U32}
    {dom : U32}
    {body : U32}
    {d : CVal}
    (h1 : W.node e = some (expr_ast.Node.Lam dom body))
    (h3 : Agree W e σ σ')
    (h4 : σ'.Restricts σ)
    (ih : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ dom d) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ dom d) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ dom d)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.io σ e (d.lamType σ' body))) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.io σ e (d.lamType σ' body)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io σ e (d.lamType σ' body))) := by
  have h1' := hn.symm ▸ h1
  have hdom : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1 i (.lamDom h1' hi),
      fun hs => hin.2.2.2 (.lamDom h1' hs)⟩
  have hbody : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1 i (.lamBody h1' hi),
      fun hs => hin.2.2.2 (.lamBody h1' hs)⟩
  obtain ⟨cd, d1⟩ := ih hLoc ⟨cleanEnvFor_lamDom h1' hin.1, hdom⟩
  have hσ' := cleanEnvFor_agree_symm hn h3 hin.1
  exact ⟨⟨cd, hbody, cleanEnvFor_lamBody h1' hσ'⟩,
    .lamIO h1' d1 (maskEnv_agree hn h3) (maskEnv_restricts h4)⟩

private theorem strengthen_lamFull
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {σ' : CEnv}
    {e : U32}
    {dom : U32}
    {body : U32}
    {dt : CVal}
    {u : Lvl}
    {d : CVal}
    {k : Nat}
    {bt : CVal}
    (h1 : W.node e = some (expr_ast.Node.Lam dom body))
    (h5 : CEnv.Below k σ)
    (h6 : CVal.Below k d)
    (h8 : Agree W e σ σ')
    (h9 : σ'.Restricts σ)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ dom dt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ dom dt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ dom dt)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf dt (CVal.sort u))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ dom d) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ dom d) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ dom d)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k d)) body bt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k d)) body bt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k d)) body bt)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ e (d.lamType σ' body))) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ e (d.lamType σ' body)) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ e (d.lamType σ' body))) := by
  have h1' := hn.symm ▸ h1
  have hdom : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1 i (.lamDom h1' hi),
      fun hs => hin.2.2.2 (.lamDom h1' hs)⟩
  have hbody : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1 i (.lamBody h1' hi),
      fun hs => hin.2.2.2 (.lamBody h1' hs)⟩
  obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, hdom⟩
  obtain ⟨_, d2⟩ := ih2 hLoc cdt
  obtain ⟨cd, d3⟩ := ih3 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, hdom⟩
  obtain ⟨_, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h1' hin.1) ⟨cd, trivial⟩, hbody⟩
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩] at d4
  have hσ' := cleanEnvFor_agree_symm hn h8 hin.1
  exact ⟨⟨cd, hbody, cleanEnvFor_lamBody h1' hσ'⟩,
    .lamFull h1' d1 d2 d3 (mask_below.2.2 h5) (mask_below.1 h6) d4
      (maskEnv_agree hn h8) (maskEnv_restricts h9)⟩

private theorem strengthen_inferPi
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {g : Grade}
    {σ : CEnv}
    {e : U32}
    {dom : U32}
    {body : U32}
    {dt : CVal}
    {u₁ : Lvl}
    {d : CVal}
    {k : Nat}
    {bt : CVal}
    {u₂ : Lvl}
    (h1 : W.node e = some (expr_ast.Node.Pi dom body))
    (h5 : CEnv.Below k σ)
    (h6 : CVal.Below k d)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer g σ dom dt) →
          CleanOutputs W₀ S_new F_ok (Form.infer g σ dom dt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g σ dom dt)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u₁)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u₁)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf dt (CVal.sort u₁))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ dom d) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ dom d) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ dom d)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer g (σ.push (CVal.rigidVar k d)) body bt) →
          CleanOutputs W₀ S_new F_ok (Form.infer g (σ.push (CVal.rigidVar k d)) body bt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g (σ.push (CVal.rigidVar k d)) body bt)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf bt (CVal.sort u₂)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf bt (CVal.sort u₂)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf bt (CVal.sort u₂))))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer g σ e (CVal.sort (u₁.imax u₂)))) :
    CleanOutputs W₀ S_new F_ok (Form.infer g σ e (CVal.sort (u₁.imax u₂))) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g σ e (CVal.sort (u₁.imax u₂)))) := by
  have h1' := hn.symm ▸ h1
  have hdom : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.piDom h1' hc), fun i hi => hin.2.2.1 i (.piDom h1' hi),
      fun hs => hin.2.2.2 (.piDom h1' hs)⟩
  have hbody : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.piBody h1' hc), fun i hi => hin.2.2.1 i (.piBody h1' hi),
      fun hs => hin.2.2.2 (.piBody h1' hs)⟩
  obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_piDom h1' hin.1, hdom⟩
  obtain ⟨_, d2⟩ := ih2 hLoc cdt
  obtain ⟨cd, d3⟩ := ih3 hLoc ⟨cleanEnvFor_piDom h1' hin.1, hdom⟩
  obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push (cleanEnvFor_piBody h1' hin.1) ⟨cd, trivial⟩, hbody⟩
  obtain ⟨_, d5⟩ := ih5 hLoc cbt
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩] at d4
  exact ⟨trivial, .inferPi h1' d1 d2 d3 (mask_below.2.2 h5) (mask_below.1 h6) d4 d5⟩

private theorem strengthen_letIO
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {t : U32}
    {v : U32}
    {b : U32}
    {x : CVal}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.Let t v b))
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ v x) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ v x) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ v x)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.io (σ.push x) b τ) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.io (σ.push x) b τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io (σ.push x) b τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.io σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.io σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.io σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have hv : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letVal h1' hc), fun i hi => hin.2.2.1 i (.letVal h1' hi),
      fun hs => hin.2.2.2 (.letVal h1' hs)⟩
  have hb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letBody h1' hc), fun i hi => hin.2.2.1 i (.letBody h1' hi),
      fun hs => hin.2.2.2 (.letBody h1' hs)⟩
  obtain ⟨cx, d1⟩ := ih1 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
  obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨cleanEnvFor_push (cleanEnvFor_letBody h1' hin.1) cx, hb⟩
  rw [maskForm, maskEnv_push_clean cx] at d2
  exact ⟨cτ, .letIO h1' d1 d2⟩

private theorem strengthen_letFull
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {e : U32}
    {t : U32}
    {v : U32}
    {b : U32}
    {tt : CVal}
    {u : Lvl}
    {vt : CVal}
    {tv : CVal}
    {dir : Bool}
    {x : CVal}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.Let t v b))
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ t tt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ t tt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ t tt)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf tt (CVal.sort u)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf tt (CVal.sort u)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf tt (CVal.sort u))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ v vt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ v vt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ v vt)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ t tv) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ t tv) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ t tv)))
    (ih5 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv tv vt) →
            CleanOutputs W₀ S_new F_ok (Form.conv tv vt) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv tv vt)))
    (ih6 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv vt tv) →
            CleanOutputs W₀ S_new F_ok (Form.conv vt tv) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv vt tv)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ v x) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ v x) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ v x)))
    (ih8 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full (σ.push x) b τ) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full (σ.push x) b τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full (σ.push x) b τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have ht : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letTy h1' hc), fun i hi => hin.2.2.1 i (.letTy h1' hi),
      fun hs => hin.2.2.2 (.letTy h1' hs)⟩
  have hv : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letVal h1' hc), fun i hi => hin.2.2.1 i (.letVal h1' hi),
      fun hs => hin.2.2.2 (.letVal h1' hs)⟩
  have hb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.letBody h1' hc), fun i hi => hin.2.2.1 i (.letBody h1' hi),
      fun hs => hin.2.2.2 (.letBody h1' hs)⟩
  obtain ⟨ctt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_letTy h1' hin.1, ht⟩
  obtain ⟨_, d2⟩ := ih2 hLoc ctt
  obtain ⟨cvt, d3⟩ := ih3 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
  obtain ⟨ctv, d4⟩ := ih4 hLoc ⟨cleanEnvFor_letTy h1' hin.1, ht⟩
  obtain ⟨cx, d7⟩ := ih7 hLoc ⟨cleanEnvFor_letVal h1' hin.1, hv⟩
  obtain ⟨cτ, d8⟩ := ih8 hLoc ⟨cleanEnvFor_push (cleanEnvFor_letBody h1' hin.1) cx, hb⟩
  rw [maskForm, maskEnv_push_clean cx] at d8
  exact ⟨cτ, .letFull h1' d1 d2 d3 d4
    (fun hd => (ih5 hd hLoc ⟨ctv, cvt⟩).2) (fun hd => (ih6 hd hLoc ⟨cvt, ctv⟩).2) d7 d8⟩

private theorem strengthen_inferProj
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {g : Grade}
    {σ : CEnv}
    {e : U32}
    {n : U32}
    {ix5 : U32}
    {s : U32}
    {st : CVal}
    {sv : CVal}
    {τ : CVal}
    (h1 : W.node e = some (expr_ast.Node.Proj n ix5 s))
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer g σ s st) →
          CleanOutputs W₀ S_new F_ok (Form.infer g σ s st) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g σ s st)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ s sv) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ s sv) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ s sv)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.projType g sv st n (UScalar.val ix5) τ) →
          CleanOutputs W₀ S_new F_ok (Form.projType g sv st n (UScalar.val ix5) τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.projType g sv st n (UScalar.val ix5) τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.infer g σ e τ)) :
    CleanOutputs W₀ S_new F_ok (Form.infer g σ e τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer g σ e τ)) := by
  have h1' := hn.symm ▸ h1
  have hfn := hin.2.1 _ (.projOwner h1')
  have hs : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.1 c (.projRecv h1' hc), fun i hi => hin.2.2.1 i (.projRecv h1' hi),
      fun hst => hin.2.2.2 (.projRecv h1' hst)⟩
  obtain ⟨cst, d1⟩ := ih1 hLoc ⟨cleanEnvFor_projRecv h1' hin.1, hs⟩
  obtain ⟨csv, d2⟩ := ih2 hLoc ⟨cleanEnvFor_projRecv h1' hin.1, hs⟩
  obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨csv, cst, hfn⟩
  exact ⟨cτ, .inferProj h1' d1 d2 d3⟩

private theorem strengthen_vPiFull
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {d : U32}
    {σ : CEnv}
    {b : U32}
    {dt : CVal}
    {u₁ : Lvl}
    {D : CVal}
    {k : Nat}
    {bt : CVal}
    {u₂ : Lvl}
    (h4 : CEnv.Below k σ)
    (h5 : CVal.Below k D)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σ d dt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σ d dt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σ d dt)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u₁)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf dt (CVal.sort u₁)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf dt (CVal.sort u₁))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom (CVal.pi d σ b) D) →
          CleanOutputs W₀ S_new F_ok (Form.dom (CVal.pi d σ b) D) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom (CVal.pi d σ b) D)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k D)) b bt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k D)) b bt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full (σ.push (CVal.rigidVar k D)) b bt)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf bt (CVal.sort u₂)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf bt (CVal.sort u₂)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf bt (CVal.sort u₂))))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.vtype Grade.full (CVal.pi d σ b) (CVal.sort (u₁.imax u₂)))) :
    CleanOutputs W₀ S_new F_ok (Form.vtype Grade.full (CVal.pi d σ b) (CVal.sort (u₁.imax u₂))) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.full (CVal.pi d σ b) (CVal.sort (u₁.imax u₂)))) := by
  obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨hin.2.2.1, hin.1⟩
  obtain ⟨_, d2⟩ := ih2 hLoc cdt
  obtain ⟨cD, d3⟩ := ih3 hLoc hin
  obtain ⟨cbt, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push hin.2.2.2 ⟨cD, trivial⟩, hin.2.1⟩
  obtain ⟨_, d5⟩ := ih5 hLoc cbt
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cD, trivial⟩] at d4
  exact ⟨trivial, .vPiFull d1 d2 d3 (mask_below.2.2 h4) (mask_below.1 h5) d4 d5⟩

private theorem strengthen_spineAppFull
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {c : CVal}
    {T : CVal}
    {P : CVal}
    {D : CVal}
    {a : CVal}
    {ta : CVal}
    {dir : Bool}
    {T' : CVal}
    {args : List CVal}
    {τ : CVal}
    (h2 : IsPi P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T P)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom P D) →
          CleanOutputs W₀ S_new F_ok (Form.dom P D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P D)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.vtype Grade.full a ta) →
          CleanOutputs W₀ S_new F_ok (Form.vtype Grade.full a ta) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.vtype Grade.full a ta)))
    (ih4 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv D ta) →
            CleanOutputs W₀ S_new F_ok (Form.conv D ta) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv D ta)))
    (ih5 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.conv ta D) →
            CleanOutputs W₀ S_new F_ok (Form.conv ta D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv ta D)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst P a T') →
          CleanOutputs W₀ S_new F_ok (Form.inst P a T') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst P a T')))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.spine Grade.full (c.snocApp a) T' args τ) →
          CleanOutputs W₀ S_new F_ok (Form.spine Grade.full (c.snocApp a) T' args τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.spine Grade.full (c.snocApp a) T' args τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.spine Grade.full c T (a :: args) τ)) :
    CleanOutputs W₀ S_new F_ok (Form.spine Grade.full c T (a :: args) τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.spine Grade.full c T (a :: args) τ)) := by
  obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.1
  obtain ⟨cD, d2⟩ := ih2 hLoc cP
  obtain ⟨cta, d3⟩ := ih3 hLoc hin.2.2.1
  obtain ⟨cT', d6⟩ := ih6 hLoc ⟨cP, hin.2.2.1⟩
  obtain ⟨cτ, d7⟩ := ih7 hLoc ⟨cleanVal_snocApp hin.1 hin.2.2.1, cT', hin.2.2.2⟩
  rw [maskForm, maskVal_snocApp] at d7
  exact ⟨cτ, .spineAppFull d1 (mask_isPi h2) d2 d3
    (fun hd => (ih4 hd hLoc ⟨cD, cta⟩).2) (fun hd => (ih5 hd hLoc ⟨cta, cD⟩).2) d6 d7⟩

private theorem strengthen_projType
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    {Δ : Ctx}
    {g : Grade}
    {s : CVal}
    {st : CVal}
    {n : U32}
    {i : Nat}
    {τ : CVal}
    {ls : List Lvl}
    {cs : nbe.Class}
    {sargs : List CVal}
    {d : DeclInfo}
    {params : Usize}
    {indices : Usize}
    {ctors : alloc.vec.Vec U32}
    {rec : Bool}
    {refl : Bool}
    {nst : Usize}
    {all : alloc.vec.Vec U32}
    {res : U32}
    {idx : U32}
    {ctor : U32}
    {prop : Bool}
    {T0 : CVal}
    {T1 : CVal}
    {T2 : CVal}
    {P : CVal}
    (h2 : W.decl n = some d)
    (hs : g = Grade.full → Δ.unsafe_ = false → d.Safe)
    (h3 : d.kind = env.Kind.Inductive params indices ctors rec refl nst all res idx)
    (h4 : ctors.val = [ctor])
    (h5 : indices = (OfNat.ofNat 0)#usize ∧ sargs.length = UScalar.val params)
    (h11 : IsPi P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf st (CVal.neutral (CHead.const n ls cs) sargs)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf st (CVal.neutral (CHead.const n ls cs) sargs)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf st (CVal.neutral (CHead.const n ls cs) sargs))))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.projProp g (CVal.neutral (CHead.const n ls cs) sargs) prop) →
          CleanOutputs W₀ S_new F_ok (Form.projProp g (CVal.neutral (CHead.const n ls cs) sargs) prop) ∧
            Derives W₀ Δ₀
              (maskForm W₀ S_new F_ok (Form.projProp g (CVal.neutral (CHead.const n ls cs) sargs) prop)))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.constType ctor ls T0) →
          CleanOutputs W₀ S_new F_ok (Form.constType ctor ls T0) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.constType ctor ls T0)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.instMany T0 (List.take (UScalar.val params) sargs) T1) →
          CleanOutputs W₀ S_new F_ok (Form.instMany T0 (List.take (UScalar.val params) sargs) T1) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.instMany T0 (List.take (UScalar.val params) sargs) T1)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.projFields s n prop (OfNat.ofNat 0) i T1 T2) →
          CleanOutputs W₀ S_new F_ok (Form.projFields s n prop (OfNat.ofNat 0) i T1 T2) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.projFields s n prop (OfNat.ofNat 0) i T1 T2)))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T2 P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T2 P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T2 P)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.dom P τ) →
          CleanOutputs W₀ S_new F_ok (Form.dom P τ) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P τ)))
    (ih8 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.propGuard prop τ) →
          CleanOutputs W₀ S_new F_ok (Form.propGuard prop τ) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.propGuard prop τ)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.projType g s st n i τ)) :
    CleanOutputs W₀ S_new F_ok (Form.projType g s st n i τ) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.projType g s st n i τ)) := by
  have hfn : S_new _ = false := hin.2.2
  have hd0 := (hSub.decl_clean _ hfn).trans h2
  have hfc := hSub.row_closed _ _ _ hd0 (.indCtor hd0 h3 (by rw [h4]; exact List.mem_cons_self ..))
  obtain ⟨cI, d1⟩ := ih1 hLoc hin.2.1
  obtain ⟨_, d2⟩ := ih2 hLoc cI
  obtain ⟨cT0, d3⟩ := ih3 hLoc hfc
  obtain ⟨cT1, d4⟩ := ih4 hLoc ⟨cT0, cleanSpine_take cI.2 _⟩
  obtain ⟨cT2, d5⟩ := ih5 hLoc ⟨hin.1, hfn, cT1⟩
  obtain ⟨cP, d6⟩ := ih6 hLoc cT2
  obtain ⟨cτ, d7⟩ := ih7 hLoc cP
  obtain ⟨_, d8⟩ := ih8 hLoc cτ
  rw [maskForm, maskSpine_take] at d4
  exact ⟨cτ, .projType d1 hd0 (fun hg hu => hs hg (hLoc.unsafe_eq ▸ hu)) h3 h4 (by rw [maskSpine_length]; exact h5) d2 d3 d4 d5 d6 (mask_isPi h11) d7 d8⟩

private theorem strengthen_projFieldsUses
    {W₀ : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    {Δ : Ctx}
    {s : CVal}
    {n : U32}
    {prop : Bool}
    {f : Nat}
    {i : Nat}
    {T : CVal}
    {P : CVal}
    {D : CVal}
    {fv : CVal}
    {T' : CVal}
    {R : CVal}
    (h1 : f < i)
    (h3 : IsPi P)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.whnf T P) →
          CleanOutputs W₀ S_new F_ok (Form.whnf T P) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf T P)))
    (ih2 : prop = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.dom P D) →
            CleanOutputs W₀ S_new F_ok (Form.dom P D) ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.dom P D)))
    (ih3 : prop = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
          CleanInputs W₀ S_new F_ok (Form.propGuard prop D) →
            CleanOutputs W₀ S_new F_ok (Form.propGuard prop D) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.propGuard prop D)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.project s n f fv) →
          CleanOutputs W₀ S_new F_ok (Form.project s n f fv) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.project s n f fv)))
    (ih5 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.inst P fv T') →
          CleanOutputs W₀ S_new F_ok (Form.inst P fv T') ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.inst P fv T')))
    (ih6 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.projFields s n prop (f + OfNat.ofNat 1) i T' R) →
          CleanOutputs W₀ S_new F_ok (Form.projFields s n prop (f + OfNat.ofNat 1) i T' R) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.projFields s n prop (f + OfNat.ofNat 1) i T' R)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.projFields s n prop f i T R)) :
    CleanOutputs W₀ S_new F_ok (Form.projFields s n prop f i T R) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.projFields s n prop f i T R)) := by
  obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
  obtain ⟨cfv, d4⟩ := ih4 hLoc ⟨hin.1, hin.2.1⟩
  obtain ⟨cT', d5⟩ := ih5 hLoc ⟨cP, cfv⟩
  obtain ⟨cR, d6⟩ := ih6 hLoc ⟨hin.1, hin.2.1, cT'⟩
  exact ⟨cR, .projFieldsUses h1 d1 (mask_isPi h3)
    (fun hp => (ih2 hp hLoc cP).2)
    (fun hp => (ih3 hp hLoc (ih2 hp hLoc cP).1).2)
    d4 d5 d6⟩

private theorem strengthen_checkValueLamSame
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δ : Ctx}
    {σ : CEnv}
    {v : U32}
    {t : U32}
    {ax4 : U32}
    {body : U32}
    {tb : U32}
    {dv : CVal}
    {k : Nat}
    (h1 : W.node v = some (expr_ast.Node.Lam ax4 body))
    (h2 : W.node t = some (expr_ast.Node.Pi ax4 tb))
    (h4 : CEnv.Below k σ)
    (h5 : CVal.Below k dv)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.eval σ ax4 dv) →
          CleanOutputs W₀ S_new F_ok (Form.eval σ ax4 dv) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σ ax4 dv)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δ →
        CleanInputs W₀ S_new F_ok (Form.checkValue true (σ.push (CVal.rigidVar k dv)) body tb) →
          CleanOutputs W₀ S_new F_ok (Form.checkValue true (σ.push (CVal.rigidVar k dv)) body tb) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.checkValue true (σ.push (CVal.rigidVar k dv)) body tb)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok (Form.checkValue true σ v t)) :
    CleanOutputs W₀ S_new F_ok (Form.checkValue true σ v t) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.checkValue true σ v t)) := by
  have h1' := hn.symm ▸ h1
  have h2' := hn.symm ▸ h2
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.1.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamDom h1' hi),
      fun hs => hin.2.2.1.2.2 (.lamDom h1' hs)⟩
  have hbody : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.1.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamBody h1' hi),
      fun hs => hin.2.2.1.2.2 (.lamBody h1' hs)⟩
  have htb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.2.1 c (.piBody h2' hc), fun i hi => hin.2.2.2.2.1 i (.piBody h2' hi),
      fun hs => hin.2.2.2.2.2 (.piBody h2' hs)⟩
  obtain ⟨cdv, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, ha⟩
  have d2 := (ih2 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h1' hin.1) ⟨cdv, trivial⟩,
    cleanEnvFor_push (cleanEnvFor_piBody h2' hin.2.1) ⟨cdv, trivial⟩, hbody, htb⟩).2
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdv, trivial⟩] at d2
  exact ⟨trivial, .checkValueLamSame h1' h2' d1 (mask_below.2.2 h4) (mask_below.1 h5) d2⟩

private theorem strengthen_checkValueLamDiff
    {W₀ : World}
    {W : World}
    {S_new : U32 → Bool}
    {F_ok : Nat → Prop}
    (hn : W₀.node = W.node)
    {Δx0 : Ctx}
    {allSame : Bool}
    {σx2 : CEnv}
    {v : U32}
    {t : U32}
    {ax5 : U32}
    {body : U32}
    {bx7 : U32}
    {tb : U32}
    {dt : CVal}
    {ux10 : Lvl}
    {dv : CVal}
    {bv : CVal}
    {dir : Bool}
    {kx14 : Nat}
    (h1 : W.node v = some (expr_ast.Node.Lam ax5 body))
    (h2 : W.node t = some (expr_ast.Node.Pi bx7 tb))
    (h3 : allSame = false ∨ ax5 ≠ bx7)
    (h10 : CEnv.Below kx14 σx2)
    (h11 : CVal.Below kx14 dv)
    (ih1 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
        CleanInputs W₀ S_new F_ok (Form.infer Grade.full σx2 ax5 dt) →
          CleanOutputs W₀ S_new F_ok (Form.infer Grade.full σx2 ax5 dt) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.infer Grade.full σx2 ax5 dt)))
    (ih2 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
        CleanInputs W₀ S_new F_ok (Form.whnf dt (CVal.sort ux10)) →
          CleanOutputs W₀ S_new F_ok (Form.whnf dt (CVal.sort ux10)) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.whnf dt (CVal.sort ux10))))
    (ih3 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
        CleanInputs W₀ S_new F_ok (Form.eval σx2 ax5 dv) →
          CleanOutputs W₀ S_new F_ok (Form.eval σx2 ax5 dv) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σx2 ax5 dv)))
    (ih4 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
        CleanInputs W₀ S_new F_ok (Form.eval σx2 bx7 bv) →
          CleanOutputs W₀ S_new F_ok (Form.eval σx2 bx7 bv) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.eval σx2 bx7 bv)))
    (ih5 : dir = true →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
          CleanInputs W₀ S_new F_ok (Form.conv dv bv) →
            CleanOutputs W₀ S_new F_ok (Form.conv dv bv) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv dv bv)))
    (ih6 : dir = false →
      ∀ {Δ₀ : Ctx},
        LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
          CleanInputs W₀ S_new F_ok (Form.conv bv dv) →
            CleanOutputs W₀ S_new F_ok (Form.conv bv dv) ∧
              Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.conv bv dv)))
    (ih7 : ∀ {Δ₀ : Ctx},
      LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0 →
        CleanInputs W₀ S_new F_ok (Form.checkValue false (σx2.push (CVal.rigidVar kx14 dv)) body tb) →
          CleanOutputs W₀ S_new F_ok (Form.checkValue false (σx2.push (CVal.rigidVar kx14 dv)) body tb) ∧
            Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.checkValue false (σx2.push (CVal.rigidVar kx14 dv)) body tb)))
    {Δ₀ : Ctx}
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δx0)
    (hin : CleanInputs W₀ S_new F_ok (Form.checkValue allSame σx2 v t)) :
    CleanOutputs W₀ S_new F_ok (Form.checkValue allSame σx2 v t) ∧
      Derives W₀ Δ₀ (maskForm W₀ S_new F_ok (Form.checkValue allSame σx2 v t)) := by
  have h1' := hn.symm ▸ h1
  have h2' := hn.symm ▸ h2
  have ha : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.1.1 c (.lamDom h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamDom h1' hi),
      fun hs => hin.2.2.1.2.2 (.lamDom h1' hs)⟩
  have hbody : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.1.1 c (.lamBody h1' hc), fun i hi => hin.2.2.1.2.1 i (.lamBody h1' hi),
      fun hs => hin.2.2.1.2.2 (.lamBody h1' hs)⟩
  have hb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.2.1 c (.piDom h2' hc), fun i hi => hin.2.2.2.2.1 i (.piDom h2' hi),
      fun hs => hin.2.2.2.2.2 (.piDom h2' hs)⟩
  have htb : CleanTerm W₀ S_new F_ok _ :=
    ⟨fun c hc => hin.2.2.2.1 c (.piBody h2' hc), fun i hi => hin.2.2.2.2.1 i (.piBody h2' hi),
      fun hs => hin.2.2.2.2.2 (.piBody h2' hs)⟩
  obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, ha⟩
  obtain ⟨_, d2⟩ := ih2 hLoc cdt
  obtain ⟨cdv, d3⟩ := ih3 hLoc ⟨cleanEnvFor_lamDom h1' hin.1, ha⟩
  obtain ⟨cbv, d4⟩ := ih4 hLoc ⟨cleanEnvFor_piDom h2' hin.2.1, hb⟩
  have d7 := (ih7 hLoc ⟨cleanEnvFor_push (cleanEnvFor_lamBody h1' hin.1) ⟨cdv, trivial⟩,
    cleanEnvFor_push (cleanEnvFor_piBody h2' hin.2.1) ⟨cdv, trivial⟩, hbody, htb⟩).2
  rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cdv, trivial⟩] at d7
  exact ⟨trivial, .checkValueLamDiff h1' h2' h3 d1 d2 d3 d4
    (fun hd => (ih5 hd hLoc ⟨cdv, cbv⟩).2) (fun hd => (ih6 hd hLoc ⟨cbv, cdv⟩).2)
    (mask_below.2.2 h10) (mask_below.1 h11) d7⟩

/-- **Main B3-Opt1 Strengthening Theorem (avoided-aware `CleanEnvFor` + `maskForm`):**
any Stage-1 `Derives W Δ f` on clean inputs (allowing arbitrary dirty cells in `σ` at indices
avoided by the term) produces clean outputs and replays as `Derives W₀ Δ₀ (maskForm W₀ S_new F_ok f)`
in the predecessor world `W₀` and ordinary-only local frame `Δ₀` (simultaneously dropping `S_new`,
earlier recursive-field locals, and avoided dirty `σ` cells). -/
theorem derives_strengthen_stage1 {W₀ W : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    (hSub : WorldSubClosed W₀ W S_new)
    (hKnown : KnownClean W₀ S_new)
    {Δ Δ₀ : Ctx} {f : Form} (h : Derives W Δ f)
    (hLoc : LocalsSubClosed W₀ S_new F_ok Δ₀ Δ)
    (hin : CleanInputs W₀ S_new F_ok f) :
    CleanOutputs W₀ S_new F_ok f ∧ Derives W₀ Δ₀ (maskForm W₀ S_new F_ok f) := by
  have hn := hSub.node_eq
  have hl := hSub.level_eq
  have hk := hSub.known_eq
  induction h generalizing Δ₀ with
  | bound h1 h2 =>
    have cv := cleanEnvFor_bound (hn.symm ▸ h1) h2 hin.1
    exact ⟨cv, .bound (hn.symm ▸ h1) (maskEnv_cell_some h2 cv)⟩
  | free h1 h2 h3 =>
    have hfok : F_ok _ := hin.2.2.1 _ (.free (hn.symm ▸ h1))
    have hloc0 := hLoc.index_closed _ _ h2 (h3 ▸ hfok)
    exact ⟨⟨⟨h3 ▸ hfok, hLoc.clean_ty _ _ h2 (h3 ▸ hfok), fun e he => hLoc.clean_val _ _ e h2 (h3 ▸ hfok) he⟩, trivial⟩,
      .free (hn.symm ▸ h1) hloc0 h3⟩
  | sort h1 h2 h3 =>
    subst h3
    exact ⟨trivial, .sort (hn.symm ▸ h1) (hl.symm ▸ h2)
      (congrArg CVal.sort (maskEnv_under W₀ S_new F_ok _ _).symm)⟩
  | const h1 h2 h3 h4 =>
    subst h4
    have hfn := hin.2.1 _ (.const (hn.symm ▸ h1))
    exact ⟨⟨hfn, trivial⟩, .const (hn.symm ▸ h1) (hSub.args_eq.trans h2)
      (hSub.classFits_of_clean hfn h3)
      (by simp only [maskVal, maskHead, maskSpine, CVal.neutral.injEq, CHead.const.injEq, and_true, true_and]; congr 1; funext u; exact (maskEnv_under W₀ S_new F_ok _ u).symm)⟩
  | nat h1 => exact ⟨trivial, .nat (hn.symm ▸ h1)⟩
  | str h1 =>
    exact ⟨hin.2.2.2 (.str (hn.symm ▸ h1)), .str (hn.symm ▸ h1)⟩
  | lam h1 h2 h3 =>
    exact strengthen_lam hn h1 h2 h3 hin
  | pi h1 h2 h3 =>
    exact strengthen_pi hn h1 h2 h3 hin
  | app h1 _ _ _ ih1 ih2 ih3 =>
    exact strengthen_app hn h1 ih1 ih2 ih3 hLoc hin
  | letE h1 _ _ ih1 ih2 =>
    exact strengthen_letE hn h1 ih1 ih2 hLoc hin
  | proj h1 _ _ ih1 ih2 =>
    exact strengthen_proj hn h1 ih1 ih2 hLoc hin
  | beta _ ih =>
    obtain ⟨cr, dr⟩ := ih hLoc ⟨cleanEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    rw [maskForm, maskEnv_push_clean hin.2] at dr
    exact ⟨cr, .beta dr⟩
  | succLit h1 => exact ⟨trivial, .succLit (hk.symm ▸ h1)⟩
  | @neutralApp _ h_ args a h1 =>
    exact strengthen_neutralApp hSub h1 hin
  | applySpineNil => exact ⟨hin.1, .applySpineNil⟩
  | applySpineCons _ _ ih1 ih2 =>
    obtain ⟨cf', df'⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨cf', hin.2.2⟩
    exact ⟨cr, .applySpineCons df' dr⟩
  | @ctorProjNever _ c us args n i d p f r h1 h2 h3 h4 h5 =>
    exact strengthen_ctorProjNever hSub hl h1 h2 h3 h4 h5 hin
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    have hfc : S_new _ = false := hin.1.1
    have hd0 : W₀.decl _ = some _ := (hSub.decl_clean _ hfc).trans h1
    obtain ⟨cA, dA⟩ := ih1 (hLoc.rescope _ _ _ _) hin.1
    obtain ⟨_, dT⟩ := ih2 (hLoc.rescope _ _ _ _) ⟨hin.1, cA, hin.2⟩
    exact ⟨cleanSpine_getElem? hin.1.2 h4, .ctorProjChecked hd0 h2 (by rw [maskSpine_length]; exact h3) (maskSpine_getElem? W₀ S_new F_ok h4) dA dT⟩
  | @neutralProj _ s n i h1 =>
    exact strengthen_neutralProj hSub h1 hin
  | strProj _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cc, dc⟩ := ih1 hLoc hin.1
    obtain ⟨cc', dc'⟩ := ih2 hLoc cc
    obtain ⟨cr, dr⟩ := ih3 hLoc ⟨cc', hin.2⟩
    exact ⟨cr, .strProj dc dc' dr⟩
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    exact strengthen_strNil hSub hk h1 h2 h3 h4 h5 h6 h7 ih1 ih2 hLoc hin
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact strengthen_strCons hSub hk h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih4 ih5 ih6 hLoc hin
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    exact strengthen_strCtor hSub hn hk h1 h3 h4 ih1 ih2 hLoc hin
  | stringIO h1 h2 h3 =>
    have hfStr := hin.1 _ (hk ▸ h1.1)
    obtain ⟨h2', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfStr h2
    exact ⟨cτ, .stringIO (hSub.known_of_clean hfStr ⟨hk.symm ▸ h1.1, h1.2⟩) h2'
      (hSub.stringTypeSchema_of hKnown hin h3)⟩
  | stringFullSchema h1 h2 h3 =>
    have hfStr := hin.1 _ (hk ▸ h1.1)
    obtain ⟨h2', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfStr h2
    exact ⟨cτ, .stringFullSchema (hSub.known_of_clean hfStr ⟨hk.symm ▸ h1.1, h1.2⟩) h2'
      (hSub.stringTypeSchema_of hKnown hin h3)⟩
  | asNatLit _ ih => exact ⟨trivial, .asNatLit (ih hLoc hin).2⟩
  | asNatZero _ h2 ih =>
    obtain ⟨_, d1⟩ := ih hLoc hin
    have hfz := hKnown.2.1 _ (hk ▸ h2.1)
    exact ⟨trivial, .asNatZero d1 (hSub.reservedSafe_of_clean hfz ⟨hk.symm ▸ h2.1, h2.2⟩)⟩
  | asNatSucc _ h2 _ ih1 ih2 =>
    obtain ⟨cw, d1⟩ := ih1 hLoc hin
    have hfs := hKnown.2.2.1 _ (hk ▸ h2.1)
    exact ⟨trivial, .asNatSucc d1 (hSub.reservedSafe_of_clean hfs ⟨hk.symm ▸ h2.1, h2.2⟩)
      (ih2 hLoc cw.2.1).2⟩
  | whnfRefl => exact ⟨hin, .whnfRefl⟩
  | whnfStep _ _ ih1 ih2 =>
    obtain ⟨cv', d1⟩ := ih1 hLoc hin
    obtain ⟨cr, d2⟩ := ih2 hLoc cv'
    exact ⟨cr, .whnfStep d1 d2⟩
  | stepLocal _ _ h3 ih1 ih2 =>
    have hloc0 := hLoc.index_closed _ _ h3 hin.1.1
    have hct := hin.1.2.2 _ rfl
    obtain ⟨ch, dh⟩ := ih1 hLoc ⟨cleanEnvFor_empty _ _ _ _, hct⟩
    obtain ⟨cr, dr⟩ := ih2 hLoc ⟨ch, hin.2⟩
    exact ⟨cr, .stepLocal dh dr hloc0⟩
  | stepProj _ _ _ ih1 ih2 ih3 =>
    obtain ⟨crv', d1⟩ := ih1 hLoc hin.1.2
    obtain ⟨cg, d2⟩ := ih2 hLoc ⟨crv', hin.1.1⟩
    obtain ⟨cr, d3⟩ := ih3 hLoc ⟨cg, hin.2⟩
    exact ⟨cr, .stepProj d1 d2 d3⟩
  | @stepNative _ n us a b op x y r h1 h2 h3 _ _ h6 ih1 ih2 =>
    exact strengthen_stepNative hSub hKnown hk h1 h2 h3 h6 ih1 ih2 hLoc hin
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    exact strengthen_stepDelta hSub h1 h2 h3 h4 h5 ih1 ih2 hLoc hin
  | stepIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rename_i m3 _ _ _ _ _ _ _ _ _ _ _
    have hfn : S_new _ = false := hin.1
    have hd0 := (hSub.decl_clean _ hfn).trans h1
    have hfi := hSub.row_closed _ _ _ hd0 (.recInduct hd0 h2)
    have cm0 := cleanSpine_getElem? hin.2 h4
    obtain ⟨cm1, d1⟩ := ih1 hLoc ⟨hfi, cm0⟩
    obtain ⟨cm2, d2⟩ := ih2 hLoc ⟨hfi, cm1⟩
    obtain ⟨cm3, d3⟩ := ih3 hLoc cm2
    obtain ⟨cc, d4⟩ := ih4 hLoc cm3
    have hfc : S_new _ = false := cc.1
    have hcd0 := (hSub.decl_clean _ hfc).trans h10
    have hruleMem : _ ∈ _ := List.mem_of_find?_eq_some h9
    have hrhs : CleanTerm W₀ S_new F_ok _ :=
      (hSub.decl_rec_clean _ _ _ _ _ _ _ _ _ _ hd0 h2 hruleMem).mono_free (fun _ h => False.elim h)
    obtain ⟨_, d5⟩ := ih5 hLoc ⟨hfn, cleanSpine_take hin.2 _, cc⟩
    obtain ⟨crhs, d6⟩ := ih6 hLoc ⟨cleanEnvFor_of_isRoot h15, hrhs⟩
    obtain ⟨cr, d7⟩ := ih7 hLoc ⟨crhs, cleanSpine_append (cleanSpine_append (cleanSpine_take hin.2 _) (cleanSpine_drop cc.2 _))
      (cleanSpine_drop hin.2 _)⟩
    rw [maskForm, maskSpine_take] at d5
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine_take, maskSpine_drop, maskSpine_drop] at d7
    exact ⟨cr, .stepIota hd0 h2 h3 (maskSpine_getElem? W₀ S_new F_ok h4) d1 d2 d3 d4 h9 hcd0 h11
      h12 (by rw [maskSpine_length]; exact h13) (by cases m3 <;> exact d5) (maskEnv_isRoot h15) d6
      (by rw [maskSpine_length]; exact d7)⟩
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    exact strengthen_stepQuot hSub h1 h2 h3 h6 h9 ih1 ih2 ih3 ih4 hLoc hin
  | iotaPlain => exact ⟨hin.2, .iotaPlain⟩
  | iotaKLike _ ih =>
    obtain ⟨cc, dc⟩ := ih hLoc hin
    exact ⟨cc, .iotaKLike dc⟩
  | etaSame => exact ⟨hin.2, .etaSame⟩
  | etaExpand h1 _ ih =>
    obtain ⟨cr, dr⟩ := ih hLoc hin
    exact ⟨cr, .etaExpand (mask_not_isCtorV h1) dr⟩
  | litSame => exact ⟨hin, .litSame⟩
  | @litNat _ k c h1 =>
    exact strengthen_litNat hSub hKnown hk h1
  | litStr _ _ ih1 ih2 =>
    obtain ⟨cc, dc⟩ := ih1 hLoc hin
    obtain ⟨cc', dc'⟩ := ih2 hLoc cc
    exact ⟨cc', .litStr dc dc'⟩
  | checkK => exact ⟨trivial, .checkK⟩
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_checkPositive hSub h4 h5 h6 h7 h9 ih1 ih2 ih3 ih4 ih5 hLoc hin
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cS, d2⟩ := ih2 hLoc cE
    obtain ⟨_, d3⟩ := ih3 hLoc cS
    obtain ⟨cA, d4⟩ := ih4 (hLoc.rescope _ _ _ _) hin.2.2
    obtain ⟨_, d5⟩ := ih5 hLoc ⟨cA, cE⟩
    exact ⟨trivial, .checkFamily d1 d2 d3 d4 d5⟩
  | quotPositive h1 h2 h3 _ ih =>
    exact strengthen_quotPositive h1 h2 h3 ih hLoc hin
  | quotFamily _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cE, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨cA, d2⟩ := ih2 (hLoc.rescope _ _ _ _) hin.2.2
    obtain ⟨_, d3⟩ := ih3 hLoc ⟨cA, cE⟩
    exact ⟨trivial, .quotFamily d1 d2 d3⟩
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact strengthen_kCtor hSub h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 hLoc hin
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_structEta hSub hl h1 h2 h6 h7 h8 h9 h10 h11 h12 h13 ih1 ih2 ih3 ih4 ih5 hLoc
      hin
  | etaNotProp _ ih => exact ⟨trivial, .etaNotProp (ih hLoc hin.1).2⟩
  | etaProofOnly _ _ ih1 ih2 =>
    exact ⟨trivial, .etaProofOnly (ih1 hLoc hin.1).2 (ih2 hLoc ⟨hin.2.1, hin.2.2⟩).2⟩
  | etaFieldsDone => exact ⟨hin.2.2, .etaFieldsDone⟩
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cp, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    obtain ⟨ca', d2⟩ := ih2 hLoc ⟨hin.2.2, cp⟩
    obtain ⟨cr, d3⟩ := ih3 hLoc ⟨hin.1, hin.2.1, ca'⟩
    exact ⟨cr, .etaFieldsNext h1 d1 d2 d3⟩
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    exact strengthen_proofOnly hSub h1 h2 h3 h4 ih1 ih2 ih3 hLoc hin
  | fieldsEnd _ h2 ih =>
    exact ⟨trivial, .fieldsEnd (ih hLoc hin).2 h2⟩
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨_, d3⟩ := ih3 hLoc cD
    obtain ⟨cB, d4⟩ := ih4 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    obtain ⟨_, d5⟩ := ih5 hLoc cB
    exact ⟨trivial, .fieldsStep d1 (mask_isPi h2) d2 d3 (mask_below.1 h5) (mask_below.1 h6) d4 d5⟩
  | instManyNil => exact ⟨hin.1, .instManyNil⟩
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, hin.2.1⟩
    obtain ⟨cR, d3⟩ := ih3 hLoc ⟨cT', hin.2.2⟩
    exact ⟨cR, .instManyCons d1 (mask_isPi h2) d2 d3⟩
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cT0, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cT, d2⟩ := ih2 hLoc ⟨cT0, hin.2⟩
    obtain ⟨cP, d3⟩ := ih3 hLoc cT
    obtain ⟨cD, d4⟩ := ih4 hLoc cP
    exact ⟨cD, .majorPremise d1 d2 d3 (mask_isPi h4) d4⟩
  | sameFamily _ _ h3 _ ih1 ih2 ih3 =>
    obtain ⟨c1, d1⟩ := ih1 hLoc hin.1
    obtain ⟨c2, d2⟩ := ih2 hLoc hin.2
    obtain ⟨_, d3⟩ := ih3 hLoc ⟨c1.2, c2.2⟩
    exact ⟨trivial, .sameFamily d1 d2 (by rw [maskSpine_length, maskSpine_length]; exact h3) d3⟩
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
    exact strengthen_convLam h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 hLoc hin
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_convLamNested h5 h6 h7 h8 h11 h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨hd1, hb1, hσ1, hd2, hb2, hσ2, hdx⟩ := hin
    obtain ⟨ct1, d1⟩ := ih1 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hσ1 ⟨hdx, trivial⟩, hb1⟩
    obtain ⟨ct2, d2⟩ := ih2 (hLoc.rescope _ _ _ _) ⟨cleanEnvFor_push hσ2 ⟨hdx, trivial⟩, hb2⟩
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨hdx, trivial⟩] at d1 d2
    exact ⟨trivial, .bodiesTyped d1 d2
      (fun hd => (ih3 hd hLoc ⟨ct1, ct2⟩).2) (fun hd => (ih4 hd hLoc ⟨ct2, ct1⟩).2)⟩
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_convPi h1 h2 h7 h8 h9 h10 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_convPiUnused hn h1 h2 h3 h4 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | convNeutral h1 _ ih =>
    exact ⟨trivial, .convNeutral (sameHead_mask_of_clean hSub hin.1.1 h1) (ih hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convProj _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .convProj
      (fun hd => (ih1 hd hLoc ⟨hin.1.1.2, hin.2.1.2⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1.2, hin.1.1.2⟩).2)
      (ih3 hLoc ⟨hin.1.1, hin.1.2, hin.2.2⟩).2⟩
  | convStrEq h1 h2 => exact ⟨trivial, .convStrEq (hn.symm ▸ h1) (hn.symm ▸ h2)⟩
  | convNatZero h1 h2 =>
    exact strengthen_convNatZero hk h1 h2
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    exact strengthen_convNatPred hk h1 h2 ih1 ih2 hLoc hin
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨ctx, d1⟩ := ih1 hLoc hin.1
    obtain ⟨_, d2⟩ := ih2 hLoc ctx
    obtain ⟨cty, d3⟩ := ih3 hLoc hin.2
    exact ⟨trivial, .convProof (mask_not_isTypeOrLit h1) (mask_not_isTypeOrLit h2)
      d1 d2 d3 (fun hd => (ih4 hd hLoc ⟨ctx, cty⟩).2) (fun hd => (ih5 hd hLoc ⟨cty, ctx⟩).2)⟩
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact strengthen_convEta h3 h8 h9 h10 h11 h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12
      ih13 ih14 hLoc hin
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact strengthen_convEtaR h3 h8 h9 h10 h11 h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11
      ih12 ih13 ih14 hLoc hin
  | convNatL h1 _ ih =>
    have hc := natCtor_of_clean (F_ok := F_ok) hSub hKnown h1
    exact ⟨trivial, .convNatL hc.1 (ih hLoc ⟨hc.2, hin.2⟩).2⟩
  | convNatR h1 _ ih =>
    have hc := natCtor_of_clean (F_ok := F_ok) hSub hKnown h1
    exact ⟨trivial, .convNatR hc.1 (ih hLoc ⟨hin.1, hc.2⟩).2⟩
  | convStrL _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cc, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cc', d2⟩ := ih2 hLoc cc
    exact ⟨trivial, .convStrL d1 d2 (ih3 hLoc ⟨cc', hin.2⟩).2⟩
  | convStrR _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cc, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cc', d2⟩ := ih2 hLoc cc
    exact ⟨trivial, .convStrR d1 d2 (ih3 hLoc ⟨hin.1, cc'⟩).2⟩
  | convStructEta _ ih => exact ⟨trivial, .convStructEta (ih hLoc hin).2⟩
  | convStructEtaR _ ih => exact ⟨trivial, .convStructEtaR (ih hLoc ⟨hin.2, hin.1⟩).2⟩
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_convUnit hSub h1 h2 h5 h6 h7 h8 h9 h10 h11 ih1 ih2 ih3 ih4 ih5 hLoc hin
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_etaConv hSub h1 h2 h3 h4 h5 ih1 ih2 ih3 ih4 ih5 hLoc hin
  | etaConvFieldsNil => exact ⟨trivial, .etaConvFieldsNil⟩
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cp, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.1⟩
    exact ⟨trivial, .etaConvFieldsCons d1
      (fun hd => (ih2 hd hLoc ⟨cp, hin.2.2.1⟩).2)
      (fun hd => (ih3 hd hLoc ⟨hin.2.2.1, cp⟩).2)
      (ih4 hLoc ⟨hin.1, hin.2.1, hin.2.2.2⟩).2⟩
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_etaConvPartial hSub h1 h2 h3 h4 h5 ih1 ih2 ih3 ih4 ih5 hLoc hin
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cx, d3⟩ := ih3 hLoc ⟨hin.1, ⟨cD, trivial⟩⟩
    obtain ⟨cy, d4⟩ := ih4 hLoc ⟨hin.2.1, ⟨cD, trivial⟩⟩
    obtain ⟨ct, d5⟩ := ih5 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .etaConvUnderStep d1 (mask_isPi h2) d2 (mask_below.1 h4) (mask_below.1 h5)
      (mask_below.1 h6) (mask_below.1 h7) (mask_below.1 h8) d3 d4 d5 (ih6 hLoc ⟨cx, cy, ct⟩).2⟩
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    have hfc : S_new _ = false := hin.2.1.1
    have hcd0 := (hSub.decl_clean _ hfc).trans h1
    have hfi := hSub.row_closed _ _ _ hcd0 (.ctorInduct hcd0 h2)
    have d1 := (ih1 hLoc ⟨hin.1, hfi, cleanSpine_drop hin.2.1.2 _⟩).2
    rw [maskForm, maskSpine_drop] at d1
    exact ⟨trivial, .etaConvUnderDone hcd0 h2
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk_, hlen⟩ := h3
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, (hSub.decl_clean _ hfi).trans hd, hk_, hlen⟩)
      (by rw [maskSpine_length]; exact h4) d1⟩
  | spinesNil => exact ⟨trivial, .spinesNil⟩
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    refine ⟨trivial, ?_⟩
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine, maskSpine, maskSpine, maskSpine]
    exact .spinesApp (ih1 hLoc ⟨hin.1, cleanSpine_append_left hin.2.1, cleanSpine_append_left hin.2.2⟩).2
      (fun hd => (ih2 hd hLoc ⟨cleanSpine_append_single hin.2.1, cleanSpine_append_single hin.2.2⟩).2)
      (fun hd => (ih3 hd hLoc ⟨cleanSpine_append_single hin.2.2, cleanSpine_append_single hin.2.1⟩).2)
  | spinesProof _ h2 _ ih1 ih2 =>
    refine ⟨trivial, ?_⟩
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine, maskSpine, maskSpine, maskSpine]
    exact .spinesProof (ih1 hLoc ⟨hin.1, cleanSpine_append_left hin.2.1, cleanSpine_append_left hin.2.2⟩).2
      (by rw [maskSpine_length]; exact h2) (by rw [maskSpine_length]; exact (ih2 hLoc hin.1).2)
  | spinesAbsent _ h2 h3 ih =>
    refine ⟨trivial, ?_⟩
    rw [maskForm, maskSpine_append, maskSpine_append, maskSpine, maskSpine, maskSpine, maskSpine]
    exact .spinesAbsent (ih hLoc ⟨hin.1, cleanSpine_append_left hin.2.1, cleanSpine_append_left hin.2.2⟩).2
      (by rw [maskSpine_length]; exact h2) (by rw [maskSpine_length]; exact absentArg_of_clean hSub hin.1 h3)
  | sigArg h1 _ _ ih1 ih2 =>
    have hd0 := (hSub.decl_clean _ hin).trans h1
    obtain ⟨cT, d1⟩ := ih1 hLoc hin
    exact ⟨trivial, .sigArg hd0 d1 (ih2 hLoc cT).2⟩
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    exact ⟨trivial, .teleHere d1 (mask_isPi h2) d2 (ih3 hLoc cD).2 h5⟩
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .teleNext h1 d1 (mask_isPi h3) d2 (mask_below.1 h5) (mask_below.1 h6) d3 (ih4 hLoc cB).2⟩
  | congRefl => exact ⟨trivial, .congRefl⟩
  | congClosure h1 =>
    exact ⟨trivial, .congClosure (sameClosure_mask_world_eq hn h1)⟩
  | congConv _ _ ih1 ih2 =>
    exact ⟨trivial, .congConv (fun hd => (ih1 hd hLoc hin).2) (fun hd => (ih2 hd hLoc ⟨hin.2, hin.1⟩).2)⟩
  | congOfBody _ ih => exact ⟨trivial, .congOfBody (ih hLoc hin).2⟩
  | congNeutral h1 _ ih =>
    exact ⟨trivial, .congNeutral (sameHead_mask_of_clean hSub hin.1.1 h1) (ih hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_congPi h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | congArgsNil => exact ⟨trivial, .congArgsNil⟩
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .congArgsCons (fun hd => (ih1 hd hLoc ⟨hin.1.1, hin.2.1⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1, hin.1.1⟩).2) (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyRefl => exact ⟨trivial, .congBodyRefl⟩
  | congBodyClosure h1 =>
    exact ⟨trivial, .congBodyClosure (sameClosure_mask_world_eq hn h1)⟩
  | congBodyNeutral h1 _ ih =>
    exact ⟨trivial, .congBodyNeutral (sameHead_mask_of_clean hSub hin.1.1 h1) (ih hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    exact ⟨trivial, .congBodyProj
      (fun hd => (ih1 hd hLoc ⟨hin.1.1.2, hin.2.1.2⟩).2)
      (fun hd => (ih2 hd hLoc ⟨hin.2.1.2, hin.1.1.2⟩).2)
      (ih3 hLoc ⟨hin.1.2, hin.2.2⟩).2⟩
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_congBodyLam h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | congBodyPi _ ih => exact ⟨trivial, .congBodyPi (ih hLoc hin).2⟩
  | domLam _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc ⟨hin.2.2.1, hin.1⟩
    exact ⟨cD, .domLam d1⟩
  | domPi _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc ⟨hin.2.2.1, hin.1⟩
    exact ⟨cD, .domPi d1⟩
  | domLamType => exact ⟨hin.1, .domLamType⟩
  | constType h1 h2 h3 _ ih =>
    have hd0 := (hSub.decl_clean _ hin).trans h1
    have hty : CleanTerm W₀ S_new F_ok _ :=
      (hSub.decl_ty_clean _ _ hd0).mono_free (fun _ h => False.elim h)
    obtain ⟨cT, d1⟩ := ih hLoc ⟨cleanEnvFor_of_isRoot h3, hty⟩
    exact ⟨cT, .constType hd0 h2 (maskEnv_isRoot h3) d1⟩
  | headRigid => exact ⟨hin, .headRigid⟩
  | headLoc => exact ⟨hin.2.1, .headLoc⟩
  | headConst h1 h2 h3 _ ih =>
    have hd0 := (hSub.decl_clean _ hin).trans h1
    obtain ⟨cT, d1⟩ := ih hLoc hin
    exact ⟨cT, .headConst hd0 h2
      (fun hg => ⟨fun hu => (h3 hg).1 (hLoc.unsafe_eq ▸ hu),
        fun u hu => by rw [Ctx.Allows, hLoc.params_eq]; exact (h3 hg).2 u hu⟩) d1⟩
  | headProj _ _ ih1 ih2 =>
    obtain ⟨cst, d1⟩ := ih1 hLoc hin.2
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨hin.2, cst, hin.1⟩
    exact ⟨cτ, .headProj d1 d2⟩
  | inferBound h1 h2 _ ih =>
    have cv := cleanEnvFor_bound (hn.symm ▸ h1) h2 hin.1
    obtain ⟨cτ, d1⟩ := ih hLoc cv
    exact ⟨cτ, .inferBound (hn.symm ▸ h1) (maskEnv_cell_some h2 cv) d1⟩
  | inferFree h1 h2 h3 =>
    have hfok : F_ok _ := hin.2.2.1 _ (.free (hn.symm ▸ h1))
    have hloc0 := hLoc.index_closed _ _ h2 (h3 ▸ hfok)
    exact ⟨hLoc.clean_ty _ _ h2 (h3 ▸ hfok), .inferFree (hn.symm ▸ h1) hloc0 h3⟩
  | inferSort h1 h2 h3 =>
    exact strengthen_inferSort hSub hn hl h1 h2 h3 hLoc
  | inferConst h1 h2 h3 h4 h5 _ ih =>
    exact strengthen_inferConst hSub hn h1 h2 h3 h4 h5 ih hLoc hin
  | inferNat h1 h2 h3 =>
    have hfn := hKnown.1 _ (hk ▸ h2.1)
    obtain ⟨h3', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfn h3
    exact ⟨cτ, .inferNat (hn.symm ▸ h1) (hSub.reservedSafe_of_clean hfn ⟨hk.symm ▸ h2.1, h2.2⟩) h3'⟩
  | inferStr h1 _ ih =>
    have hSK := hin.2.2.2 (.str (hn.symm ▸ h1))
    obtain ⟨cτ, d1⟩ := ih hLoc hSK
    exact ⟨cτ, .inferStr (hn.symm ▸ h1) d1⟩
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    exact strengthen_appIOUses hn h1 h4 ih1 ih2 ih3 ih4 hLoc hin
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    exact strengthen_appIOAvoids hn h1 h4 h5 ih1 ih2 ih3 hLoc hin
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_appFullUses hn h1 h4 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact strengthen_appFullAvoids hn h1 h4 h9 ih1 ih2 ih3 ih4 ih5 ih6 ih7 hLoc hin
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact strengthen_appFullLamClosed hn h1 h2 h6 h7 h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 hLoc hin
  | inferAgree h1 h2 _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨cleanEnvFor_agree hn h1 hin.1, hin.2⟩
    exact ⟨cτ, .inferAgree (maskEnv_agree hn h1) (maskEnv_restricts h2) d1⟩
  | lamIO h1 _ h3 h4 ih =>
    exact strengthen_lamIO hn h1 h3 h4 ih hLoc hin
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    exact strengthen_lamFull hn h1 h5 h6 h8 h9 ih1 ih2 ih3 ih4 hLoc hin
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_inferPi hn h1 h5 h6 ih1 ih2 ih3 ih4 ih5 hLoc hin
  | letIO h1 _ _ ih1 ih2 =>
    exact strengthen_letIO hn h1 ih1 ih2 hLoc hin
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_letFull hn h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | inferProj h1 _ _ _ ih1 ih2 ih3 =>
    exact strengthen_inferProj hn h1 ih1 ih2 ih3 hLoc hin
  | ioOfFull _ ih =>
    obtain ⟨cτ, d1⟩ := ih (hLoc.rescope _ _ _ _) hin
    exact ⟨cτ, .ioOfFull d1⟩
  | vSortIO => exact ⟨trivial, .vSortIO⟩
  | vSortFull h1 => exact ⟨trivial, .vSortFull (by rw [Ctx.Allows, hLoc.params_eq]; exact h1)⟩
  | vNat h1 h2 =>
    have hfn := hKnown.1 _ (hk ▸ h1.1)
    obtain ⟨h2', cτ⟩ := hSub.named_of_clean (F_ok := F_ok) hfn h2
    exact ⟨cτ, .vNat (hSub.reservedSafe_of_clean hfn ⟨hk.symm ▸ h1.1, h1.2⟩) h2'⟩
  | vStr _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc hin
    exact ⟨cτ, .vStr d1⟩
  | vLamIO _ ih =>
    obtain ⟨cD, d1⟩ := ih hLoc hin
    exact ⟨⟨cD, hin.2.1, hin.2.2.2⟩, .vLamIO d1⟩
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc ⟨hin.2.2.1, hin.1⟩
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cD, d3⟩ := ih3 hLoc hin
    obtain ⟨_, d4⟩ := ih4 hLoc ⟨cleanEnvFor_push hin.2.2.2 ⟨cD, trivial⟩, hin.2.1⟩
    rw [maskForm, maskEnv_push_clean (a := .rigidVar _ _) ⟨cD, trivial⟩] at d4
    exact ⟨⟨cD, hin.2.1, hin.2.2.2⟩, .vLamFull d1 d2 d3 (mask_below.2.2 h4) (mask_below.1 h5) d4⟩
  | vPiIO h1 _ ih => exact ⟨trivial, .vPiIO (mask_isPi h1) (ih hLoc hin).2⟩
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact strengthen_vPiFull h4 h5 ih1 ih2 ih3 ih4 ih5 hLoc hin
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cdt, d1⟩ := ih1 hLoc hin.1
    obtain ⟨_, d2⟩ := ih2 hLoc cdt
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨hin, ⟨hin.1, trivial⟩⟩
    obtain ⟨cbt, d4⟩ := ih4 hLoc cB
    obtain ⟨_, d5⟩ := ih5 hLoc cbt
    exact ⟨trivial, .vLamTypeFull d1 d2 (mask_below.1 h3) (mask_below.2.2 h4) d3 d4 d5⟩
  | vNeutral _ _ ih1 ih2 =>
    obtain ⟨cT, d1⟩ := ih1 hLoc hin.1
    obtain ⟨cτ, d2⟩ := ih2 hLoc ⟨⟨hin.1, trivial⟩, cT, hin.2⟩
    exact ⟨cτ, .vNeutral d1 d2⟩
  | vtypeVariant h1 _ ih =>
    obtain ⟨cc', h1'⟩ := hSub.tagRel_of_clean (F_ok := F_ok) h1 hin
    obtain ⟨cτ, d1⟩ := ih hLoc cc'
    exact ⟨cτ, .vtypeVariant h1' d1⟩
  | vtypeIOOfFull _ ih =>
    obtain ⟨cτ, d1⟩ := ih (hLoc.rescope _ _ _ _) hin
    exact ⟨cτ, .vtypeIOOfFull d1⟩
  | spineNil => exact ⟨hin.2.1, .spineNil⟩
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.1
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, hin.2.2.1⟩
    obtain ⟨cτ, d3⟩ := ih3 hLoc ⟨cleanVal_snocApp hin.1 hin.2.2.1, cT', hin.2.2.2⟩
    rw [maskForm, maskVal_snocApp] at d3
    exact ⟨cτ, .spineAppIO d1 (mask_isPi h2) d2 d3⟩
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact strengthen_spineAppFull h2 ih1 ih2 ih3 ih4 ih5 ih6 ih7 hLoc hin
  | instPi _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨cleanEnvFor_push hin.1.2.2.2 hin.2, hin.1.2.1⟩
    rw [maskForm, maskEnv_push_clean hin.2] at d1
    exact ⟨cτ, .instPi d1⟩
  | instLamType _ ih =>
    obtain ⟨cτ, d1⟩ := ih hLoc ⟨cleanEnvFor_push hin.1.2.2 hin.2, hin.1.2.1⟩
    rw [maskForm, maskEnv_push_clean hin.2] at d1
    exact ⟨cτ, .instLamType d1⟩
  | levelSort _ ih => exact ⟨trivial, .levelSort (ih hLoc hin).2⟩
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨_, d3⟩ := ih3 hLoc cD
    obtain ⟨cB, d4⟩ := ih4 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .levelPi d1 (mask_isPi h2) d2 d3 (mask_below.1 h5) (mask_below.1 h6) d4 (ih5 hLoc cB).2⟩
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    obtain ⟨cn, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cn
    exact ⟨trivial, .levelNeutral d1 d2 (ih3 hLoc cS).2⟩
  | propSort _ ih => exact ⟨trivial, .propSort (ih hLoc hin).2⟩
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin
    obtain ⟨cD, d2⟩ := ih2 hLoc cP
    obtain ⟨cB, d3⟩ := ih3 hLoc ⟨cP, ⟨cD, trivial⟩⟩
    exact ⟨trivial, .propPi d1 (mask_isPi h2) d2 (mask_below.1 h4) (mask_below.1 h5) d3 (ih4 hLoc cB).2⟩
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    obtain ⟨cn, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cn
    exact ⟨trivial, .propYes d1 d2 (ih3 hLoc cS).2 h4⟩
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    obtain ⟨cn, d1⟩ := ih1 hLoc hin
    obtain ⟨cS, d2⟩ := ih2 hLoc cn
    exact ⟨trivial, .propNo d1 d2 (ih3 hLoc cS).2 h4⟩
  | propGuardSkip => exact ⟨trivial, .propGuardSkip⟩
  | propGuardCheck _ ih => exact ⟨trivial, .propGuardCheck (ih hLoc hin).2⟩
  | projPropIO => exact ⟨trivial, .projPropIO⟩
  | projPropDeclared h1 =>
    have hfn : S_new _ = false := hin.1
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk_, hlv, hiff⟩ := h1
    exact ⟨trivial, .projPropDeclared ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      (hSub.decl_clean _ hfn).trans hd, hk_, hl.symm ▸ hlv, hiff⟩⟩
  | projPropCheck h1 _ ih =>
    have hfn : S_new _ = false := hin.1
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk_, hlv, hiff⟩ := h1
    exact ⟨trivial, .projPropCheck ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      (hSub.decl_clean _ hfn).trans hd, hk_, hl.symm ▸ hlv, hiff⟩ (ih hLoc hin).2⟩
  | projType _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact strengthen_projType hSub h2 hs h3 h4 h5 h11 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 hLoc hin
  | projFieldsDone => exact ⟨hin.2.2, .projFieldsDone⟩
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact strengthen_projFieldsUses h1 h3 ih1 ih2 ih3 ih4 ih5 ih6 hLoc hin
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    obtain ⟨cP, d1⟩ := ih1 hLoc hin.2.2
    obtain ⟨cT', d2⟩ := ih2 hLoc ⟨cP, trivial⟩
    obtain ⟨cR, d3⟩ := ih3 hLoc ⟨hin.1, hin.2.1, cT'⟩
    exact ⟨cR, .projFieldsAvoids h1 d1 (mask_isPi h3) (piAvoids_mask_world_eq hn h4) d2 d3⟩
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    obtain ⟨cvt, d1⟩ := ih1 hLoc ⟨hin.1, hin.2.2.1⟩
    obtain ⟨ctv, d2⟩ := ih2 hLoc ⟨hin.2.1, hin.2.2.2⟩
    exact ⟨trivial, .checkValueBase d1 d2
      (fun hd => (ih3 hd hLoc ⟨cvt, ctv⟩).2) (fun hd => (ih4 hd hLoc ⟨ctv, cvt⟩).2)⟩
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    exact strengthen_checkValueLamSame hn h1 h2 h4 h5 ih1 ih2 hLoc hin
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact strengthen_checkValueLamDiff hn h1 h2 h3 h10 h11 ih1 ih2 ih3 ih4 ih5 ih6 ih7 hLoc hin
end Layered.Check
