/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.NoRec
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope
import Metalean.Syntax.Eq

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Pure declaration syntax (`KDecl`), definition height, and `KEq` -/

/-- Pure declaration submitted to the value-based Lean kernel. -/
inductive KDecl where
  | axiom (nlevels : Nat) (ty : KExpr)
  | def (nlevels : Nat) (ty val : KExpr) (hintHeight? : Option Nat := none)
  | theorem (nlevels : Nat) (ty val : KExpr)
  | opaque (nlevels : Nat) (ty val : KExpr)
  | quot (eqPos : Nat)
  | inductive (I : KInductive)
  deriving Inhabited

mutual
/-- Compute maximum height of definitions referenced by `e`, used for δ-unfolding priority. -/
def kExprMaxHeight (kE : KEnv) : KExpr → Nat
  | .bvar _ | .sort _ | .head _ => 0
  | .const pos _ =>
    match kE[pos]? with
    | some (.def _ _ _ h) => h
    | _ => 0
  | .ind _ _ _ ps is => max (kExprArrMaxHeight kE ps) (kExprArrMaxHeight kE is)
  | .ctor _ _ _ _ ps fds recFds =>
    max (kExprArrMaxHeight kE ps) (max (kExprArrMaxHeight kE fds) (kExprArrMaxHeight kE recFds))
  | .recr _ _ _ _ ps ms mins is maj =>
    max (kExprArrMaxHeight kE ps)
      (max (kExprArrMaxHeight kE ms)
        (max (kExprArrMaxHeight kE mins) (max (kExprArrMaxHeight kE is) (kExprMaxHeight kE maj))))
  | .quot _ _ α r => max (kExprMaxHeight kE α) (kExprMaxHeight kE r)
  | .quotMk _ _ α r a => max (kExprMaxHeight kE α) (max (kExprMaxHeight kE r) (kExprMaxHeight kE a))
  | .quotLift _ _ _ α r β f h a =>
    max (kExprMaxHeight kE α) (max (kExprMaxHeight kE r) (max (kExprMaxHeight kE β)
      (max (kExprMaxHeight kE f) (max (kExprMaxHeight kE h) (kExprMaxHeight kE a)))))
  | .quotInd _ _ α r β f a =>
    max (kExprMaxHeight kE α) (max (kExprMaxHeight kE r) (max (kExprMaxHeight kE β)
      (max (kExprMaxHeight kE f) (kExprMaxHeight kE a))))
  | .natLit _ _ | .strLit _ _ => 0
  | .proj _ _ _ _ e => kExprMaxHeight kE e
  | .app f a => max (kExprMaxHeight kE f) (kExprMaxHeight kE a)
  | .lam t b | .forallE t b => max (kExprMaxHeight kE t) (kExprMaxHeight kE b)
  | .letE t v b => max (kExprMaxHeight kE t) (max (kExprMaxHeight kE v) (kExprMaxHeight kE b))

def kExprListMaxHeight (kE : KEnv) : List KExpr → Nat
  | [] => 0
  | x :: xs => max (kExprMaxHeight kE x) (kExprListMaxHeight kE xs)

def kExprArrMaxHeight (kE : KEnv) (xs : Array KExpr) : Nat :=
  kExprListMaxHeight kE xs.toList
end

/-- Structural check that a `KInductive` is literally `Eq.block`. -/
def KEq.isEq (kI : KInductive) : Bool :=
  kI.nlevels == 1 &&
  KExpr.beqArr kI.params #[.sort (.param 0), .bvar 0] &&
  kI.indices.size == 1 &&
  KExpr.beqArr (kI.indices[0]?.getD #[]) #[.bvar 1] &&
  kI.level == .zero &&
  kI.ctors.size == 1 &&
  (kI.ctors[0]?.getD #[]).size == 1 &&
  (let kc := (kI.ctors[0]?.getD #[])[0]?.getD default
   kc.ordinary.isEmpty && kc.recursive.isEmpty &&
   KExpr.beqArr kc.targetIndices #[.bvar 0]) &&
  kI.auxSorts.isEmpty

/-- Canonical `KInductive` representing `Eq.block`. -/
def KEq.raw : KInductive where
  nlevels := 1
  params := #[.sort (.param 0), .bvar 0]
  indices := #[#[.bvar 1]]
  level := .zero
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]]
  auxSorts := #[]

theorem KEq.isEq_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : KEq.isEq kI = true) :
    ∃ hι : ι = Eq.sig, hι ▸ I = Eq.block := by
  unfold KEq.isEq at his
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at his
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnlev, hparams⟩, hindSz⟩, hind0⟩, hlev⟩, hctorsSz⟩, hctors0Sz⟩, ⟨⟨hord0, hrec0⟩, htgt0⟩⟩, haux0⟩ := his
  have hparamsEq := KExpr.eq_of_beqArr hparams
  have h0i : 0 < kI.indices.size := by omega
  have h0c : 0 < kI.ctors.size := by omega
  have h0c0 : 0 < kI.ctors[0].size := by
    simpa [Array.getElem?_eq_getElem h0c] using (show 0 < (kI.ctors[0]?.getD #[]).size by omega)
  simp only [Array.getElem?_eq_getElem h0i, Option.getD_some] at hind0
  simp only [Array.getElem?_eq_getElem h0c, Option.getD_some,
    Array.getElem?_eq_getElem h0c0, Option.getD_some] at hctors0Sz hord0 hrec0 htgt0
  have hind0Eq := KExpr.eq_of_beqArr hind0
  have htgt0Eq := KExpr.eq_of_beqArr htgt0
  -- Establish `ι = Eq.sig`
  have hι_nlev : ι.nlevels = 1 := by rw [← hden.nlevelsEq, hnlev]
  have hι_npar : ι.nparams = 2 := by
    have := hden.params.size; rw [hparamsEq] at this; simpa using this.symm
  have hι_nsor : ι.nsorts = 1 := by rw [← hden.indicesSize, hindSz]
  have hι_nnest : ι.nnested = 0 := by rw [← hden.auxSize, haux0]
  have hι_nind : ∀ s : Fin ι.nsorts, ι.nindices s = 1 := fun s => by
    have hs0 : s.val = 0 := by omega
    have h1 := (hden.indices s).size
    have hget : kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt) = #[.bvar 1] := by
      simpa [hs0] using hind0Eq
    rw [hget] at h1
    change 1 = ι.nparams + ι.nindices s - ι.nparams at h1
    omega
  have hι_nct : ∀ s : Fin ι.nsorts, ι.nctors s = 1 := fun s => by
    have hs0 : s.val = 0 := by omega
    have h1 := hden.ctorsRow s
    have hget : (kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt)).size = 1 := by
      simpa [hs0] using hctors0Sz
    omega
  have hι_ct : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      ι.ctors s c = ⟨0, 0, ![], ![]⟩ := fun s c => by
    have hs0 : s.val = 0 := by omega
    have hc0 : c.val = 0 := by have := hι_nct s; omega
    have hcd := hden.ctors s c
    have hnf : (ι.ctors s c).nfields = 0 := by
      have h1 := hcd.ordinarySize; simpa [hs0, hc0, hord0] using h1.symm
    have hnr : (ι.ctors s c).nrecFields = 0 := by
      have h1 := hcd.recursiveSize; simpa [hs0, hc0, hrec0] using h1.symm
    cases hcs : ι.ctors s c with
    | mk nf nr ar tgt =>
      simp only [hcs] at hnf hnr
      subst hnf; subst hnr
      congr 1 <;> funext i <;> exact i.elim0
  have hι : ι = Eq.sig := by
    cases ι with
    | mk nl np ns nn ni nc cts ani anc acts =>
      dsimp only at hι_nlev hι_npar hι_nsor hι_nnest hι_nind hι_nct hι_ct
      subst hι_nlev; subst hι_npar; subst hι_nsor; subst hι_nnest
      have hni : ni = Eq.sig.nindices := funext hι_nind
      have hnc : nc = Eq.sig.nctors := funext hι_nct
      have hani : ani = Eq.sig.auxNindices := funext fun a => a.elim0
      have hanc : anc = Eq.sig.auxNctors := funext fun a => a.elim0
      subst hni; subst hnc; subst hani; subst hanc
      unfold Eq.sig
      congr 1
      · funext s c; exact hι_ct s c
      · funext a; exact a.elim0
  subst hι
  refine ⟨rfl, ?_⟩
  cases I with
  | mk params indices level ctors auxSorts =>
    have hpEq : params = Eq.block.params := by
      cases params with
      | snoc p1 t1 =>
        cases p1 with
        | snoc p0 t0 =>
          cases p0 with
          | nil =>
            have hp0 := hden.params.entries 0 (by simp)
            have hp1 := hden.params.entries 1 (by simp)
            simp only [hparamsEq, Ctx.entry_snoc_self,
              Ctx.entry_snoc_of_lt _ _ _ _ (by omega : 0 < 1)] at hp0 hp1
            cases hp0 with | sort hrl =>
            cases hrl with | param =>
            cases hp1 with | bvar =>
            rfl
    have hiEq : indices = Eq.block.indices := by
      funext s
      have hs0 : s = 0 := Fin.ext (by simp at s; omega)
      subst hs0
      have hi0 := (hden.indices 0).entries 0 (by simp)
      cases hidx0 : indices 0 with
      | snoc i0 t2 =>
        cases i0 with
        | nil =>
          dsimp only at hi0
          rw [hidx0] at hi0
          simp only [Fin.val_zero, hind0Eq, Ctx.entry_snoc_self] at hi0
          cases hi0 with | bvar =>
          rfl
        | snoc i1 _ =>
          have := i1.le; omega
    have hlEq : level = (Eq.block (ζ := ζ)).level := by
      obtain ⟨rl, hrl, heq⟩ := hden.level
      rw [hlev] at hrl
      cases hrl
      exact heq.symm
    have hcEq : ctors = Eq.block.ctors := by
      funext s c
      have hs0 : s = 0 := Fin.ext (by have := s.isLt; simp at this; omega)
      subst hs0
      have hc0 : c = 0 := Fin.ext (by have := c.isLt; have := hι_nct 0; simp)
      subst hc0
      cases hcs : ctors 0 0 with
      | mk ord rec tgt =>
        have hcd := hden.ctors 0 0
        dsimp only at hcd
        rw [hcs] at hcd
        congr 1
        · funext f; exact f.elim0
        · funext f; exact f.elim0
        · funext i
          have hi0 : i = 0 := Fin.ext (by have := i.isLt; have := hι_nind 0; simp)
          subst hi0
          have ht0 := hcd.targetIndices 0
          simp only [Fin.val_zero, htgt0Eq] at ht0
          generalize ht : tgt 0 = t at ht0 ⊢
          cases ht0; rfl
    have haEq : auxSorts = Eq.block.auxSorts := by
      funext a; exact a.elim0
    simp [Eq.block, hpEq, hiEq, hlEq, hcEq, haEq]

/-! ### Stage 2: Checking telescopes, constructors, and inductive blocks -/

/-- Check a telescope `tele` of types in `kE` over an already-checked context `vctx`
with fresh variable values `vs` (snoc-list, newest first), threading a memoisation `Store`.
If `levelBound? = some lv`, also enforces `imax u lv ≤ lv` (`Inductive.LevelOK`).
Returns the extended snoc-list of fresh variable values and extended `VCtx`. -/
def checkKTeleTypesM (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (levelBound? : Option FLevel)
    (vs : List Val) (vctx : VCtx) (tele : Array KExpr) : StoreM (List Val × VCtx) :=
  let rec go (i : Nat) (curVs : List Val) (curCtx : VCtx) (st : Store) :
      Except Bool ((List Val × VCtx) × Store) :=
    if h : i < tele.size then
      let ρ := VEnv.mk (FLevel.params ℓ) curVs
      match inferM kE ka ℓ fuel curCtx tele[i] ρ st with
      | .error hf => .error hf
      | .ok (ty, st1) =>
        match whnfM kE ka ℓ fuel true curCtx ty st1 with
        | .error hf => .error hf
        | .ok (wty, st2) =>
          match wty with
          | .sort u =>
            let lvOk := match levelBound? with
              | some lv => kLevelLe ℓ (.imax u lv) lv
              | none => true
            if lvOk then
              match evalM kE ka ℓ fuel tele[i] ρ st2 with
              | .error hf => .error hf
              | .ok (vty, st3) =>
                go (i + 1) (Val.neutral (.var curCtx.size) List.nil :: curVs) (curCtx.push vty) st3
            else .error false
          | _ => .error false
    else .ok ((curVs, curCtx), st)
  termination_by tele.size - i
  go 0 vs vctx

/-- Check ordinary fields `ords` of a primary constructor, threading a memoisation `Store`
and returning the extended snoc-list of fresh variable values (`ps ++ ords`) and `VCtx`. -/
def checkKOrdFieldsM (kE : KEnv) (ka : KAccel) (kI : KInductive) (fuel : Nat) (requireSmall : Bool)
    (psVs : List Val) (psCtx : VCtx) (ords : Array KField) : StoreM (List Val × VCtx) :=
  let rec go (f : Nat) (curVs : List Val) (curCtx : VCtx) (st : Store) :
      Except Bool ((List Val × VCtx) × Store) :=
    if h : f < ords.size then
      let kf := ords[f]
      let ρ := VEnv.mk (FLevel.params kI.nlevels) curVs
      if checkLevelValid kI.nlevels kf.level then
        match inferM kE ka kI.nlevels fuel curCtx kf.type ρ st with
        | .error hf => .error hf
        | .ok (t, st1) =>
          let (eqOk, st2) := convM kE ka kI.nlevels fuel curCtx t (.sort kf.level) st1
          if eqOk then
            if !requireSmall || kLevelLe kI.nlevels (.imax kf.level kI.level) kI.level then
              match evalM kE ka kI.nlevels fuel kf.type ρ st2 with
              | .error hf => .error hf
              | .ok (vty, st3) =>
                go (f + 1) (Val.neutral (.var curCtx.size) List.nil :: curVs) (curCtx.push vty) st3
            else .error false
          else .error st2.hitFuel
      else .error false
    else .ok ((curVs, curCtx), st)
  termination_by ords.size - f
  go 0 psVs psCtx

/-- Simple `StoreM` loop over `0 .. n-1`, threading the memoisation `Store`. -/
def allMStore (n : Nat) (f : Nat → StoreM Unit) : StoreM Unit :=
  let rec go (i : Nat) (st : Store) : Except Bool (Unit × Store) :=
    if i < n then
      match f i st with
      | .ok ((), st') => go (i + 1) st'
      | .error hf => .error hf
    else .ok ((), st)
  termination_by n - i
  go 0

theorem allMStore_inv {Inv : Store → Prop} {n : Nat} {f : Nat → StoreM Unit} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ i s₁ s₂, i < n → Inv s₁ → f i s₁ = .ok ((), s₂) → Inv s₂)
    (h : allMStore n f st = .ok ((), st')) :
    Inv st' := by
  have hgo : ∀ i st₁, Inv st₁ → allMStore.go n f i st₁ = .ok ((), st') → Inv st' := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hge : ¬(i < n) := by omega
      simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      exact hcall.2 ▸ hi
    | succ d ih =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hilt : i < n := by omega
      simp only [hilt, ↓reduceIte] at hcall
      cases hfi : f i st₁ with
      | error _ => rw [hfi] at hcall; cases hcall
      | «ok» p =>
        obtain ⟨⟨⟩, st₂⟩ := p
        rw [hfi] at hcall
        exact ih (i + 1) (by omega) st₂ (hf i st₁ st₂ hilt hi hfi) hcall
  exact hgo 0 st hInv h

theorem allMStore_eq_some {Inv : Store → Prop} {n : Nat} {f : Nat → StoreM Unit} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ i s₁ s₂, i < n → Inv s₁ → f i s₁ = .ok ((), s₂) → Inv s₂)
    (h : allMStore n f st = .ok ((), st')) :
    Inv st' ∧ ∀ i < n, ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f i s₁ = .ok ((), s₂) := by
  have hgo : ∀ i st₁, Inv st₁ → allMStore.go n f i st₁ = .ok ((), st') →
      Inv st' ∧ ∀ j, i ≤ j → j < n → ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f j s₁ = .ok ((), s₂) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hge : ¬(i < n) := by omega
      simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      exact ⟨hcall.2 ▸ hi, fun j hij hj => by omega⟩
    | succ d ih =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hilt : i < n := by omega
      simp only [hilt, ↓reduceIte] at hcall
      cases hfi : f i st₁ with
      | error _ => rw [hfi] at hcall; cases hcall
      | «ok» p =>
        obtain ⟨⟨⟩, st₂⟩ := p
        rw [hfi] at hcall
        have hi₂ := hf i st₁ st₂ hilt hi hfi
        obtain ⟨hi', hrest⟩ := ih (i + 1) (by omega) st₂ hi₂ hcall
        refine ⟨hi', fun j hij hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact ⟨st₁, st₂, hi, hi₂, hfi⟩
        · exact hrest j (by omega) hj
  obtain ⟨hi', hall⟩ := hgo 0 st hInv h
  exact ⟨hi', fun i hi => hall i (Nat.zero_le i) hi⟩

/-- Simple monadic loop over `0 .. n-1`, avoiding `ForIn`/`Std.Range` proof overhead. -/
def allM (n : Nat) (f : Nat → Option Unit) : Option Unit :=
  let rec go (i : Nat) : Option Unit :=
    if i < n then do
      f i
      go (i + 1)
    else some ()
  termination_by n - i
  go 0

theorem allM_eq_some {n : Nat} {f : Nat → Option Unit} (h : allM n f = some ()) :
    ∀ i < n, f i = some () := by
  have hgo : ∀ i, allM.go n f i = some () → ∀ j, i ≤ j → j < n → f j = some () := by
    intro i
    induction hrem : n - i generalizing i with
    | zero => intro _ j hij hj; omega
    | succ d ih =>
      intro hcall j hij hj
      unfold allM.go at hcall
      have hi : i < n := by omega
      simp only [hi, ↓reduceIte, Bind.bind] at hcall
      cases hfi : f i with
      | none => rw [hfi] at hcall; cases hcall
      | some u =>
        cases u
        rw [hfi, Option.bind_some] at hcall
        by_cases hji : j = i
        · subst hji; exact hfi
        · exact ih (i + 1) (by omega) hcall j (by omega) hj
  intro i hi
  exact hgo 0 h i (Nat.zero_le i) hi

/-- Build the `KExpr` telescope of an auxiliary constructor's public fields
(`ordinary ++ recursive`) instantiated at `auxLevels`, `auxParams` in context `I.params`. -/
def buildAuxFieldTele (kE : KEnv) (kaux : KAuxSort) (c : Nat) : Option (Array KExpr) := do
  let some (.inductive kIa) := kE[kaux.containerPos]? | none
  let cs ← kIa.ctors[kaux.sort]?
  let kc ← cs[c]?
  let ordTele := Array.ofFn fun f : Fin kc.ordinary.size =>
    let kf := kc.ordinary[f]
    let args := kaux.params.map (·.lift 0 f.val) ++
      Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))
    kf.type.instSubst kaux.levels args 0
  let recTele := Array.ofFn fun r : Fin kc.recursive.size =>
    let krf := kc.recursive[r]
    let rfExpr := kRecFieldTypeExpr kaux.containerPos kIa kc.ordinary.size krf
    let shift := kc.ordinary.size + r.val
    let args := kaux.params.map (·.lift 0 shift) ++
      Array.ofFn (fun q : Fin kc.ordinary.size => KExpr.bvar (shift - 1 - q.val))
    rfExpr.instSubst kaux.levels args 0
  pure (ordTele ++ recTele)

/-- Wrap a codomain `body` in Π-binders from a telescope `tele`. -/
def mkPiFromTele (tele : Array KExpr) (body : KExpr) : KExpr :=
  tele.foldr KExpr.forallE body

/-- Build the `KExpr` for `sortType` of `kI` at `selfPos := kE.size` for target sort `target`
in a context extending `I.params` by `extraVars` variables, with index expressions `idxExprs`. -/
def buildSortTypeExpr (kE : KEnv) (kI : KInductive) (target : Sum Nat Nat)
    (extraVars : Nat) (idxExprs : Array KExpr) : Option KExpr :=
  let selfPos := kE.size
  let nparams := kI.params.size
  let paramVars := Array.ofFn fun p : Fin nparams => KExpr.bvar (nparams + extraVars - 1 - p.val)
  match target with
  | .inl s₀ =>
    some (.ind selfPos s₀ (FLevel.params kI.nlevels) paramVars idxExprs)
  | .inr a => do
    let kaux ← kI.auxSorts[a]?
    let auxPs := kaux.params.map (·.lift 0 extraVars)
    some (.ind kaux.containerPos kaux.sort kaux.levels auxPs idxExprs)

/-- Build the `KExpr` index telescope for target sort `target` (`inl s₀` or `inr a`)
with its level args and prefix param args at depth `nparams + extraVars`. -/
def getTargetIndexSpec (kE : KEnv) (kI : KInductive) (target : Sum Nat Nat) (extraVars : Nat) :
    Option (Array FLevel × Array KExpr × Array KExpr) :=
  let nparams := kI.params.size
  let paramVars := Array.ofFn fun p : Fin nparams => KExpr.bvar (nparams + extraVars - 1 - p.val)
  match target with
  | .inl s₀ => do
    let idxTele ← kI.indices[s₀]?
    pure (FLevel.params kI.nlevels, paramVars, idxTele)
  | .inr a => do
    let kaux ← kI.auxSorts[a]?
    let some (.inductive kIa) := kE[kaux.containerPos]? | none
    let idxTele ← kIa.indices[kaux.sort]?
    let auxPs := kaux.params.map (·.lift 0 extraVars)
    pure (kaux.levels, auxPs, idxTele)

/-- Exhaustion-aware ordinary inductive checker returning `.error true` on fuel exhaustion
and `.error false` on definite rejection. -/
def checkOrdinaryInductiveRes (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) :
    Except Bool Unit :=
  ((do
    StoreM.guard (kI.auxSorts.isEmpty)
    StoreM.guard (checkLevelValid kI.nlevels kI.level)
    StoreM.guard (kI.indices.size == kI.ctors.size)
    let fls := FLevel.params kI.nlevels
    -- (M1) params
    let (psVs, psCtx) ← checkKTeleTypesM kE ka kI.nlevels fuel none List.nil VCtx.empty kI.params
    -- (M2) indices
    allMStore kI.indices.size fun s => do
      let idxTele ← StoreM.ofOption kI.indices[s]?
      let _ ← checkKTeleTypesM kE ka kI.nlevels fuel none psVs psCtx idxTele
      pure ()
    -- (M3), (M4a), (M4b), (M5) ctors
    allMStore kI.ctors.size fun s => do
      let cs ← StoreM.ofOption kI.ctors[s]?
      let idxTeleS ← StoreM.ofOption kI.indices[s]?
      allMStore cs.size fun c => do
        let kc ← StoreM.ofOption cs[c]?
        -- (M3) ordinary fields with `LevelOK`
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE ka kI fuel true psVs psCtx kc.ordinary
        -- (M5) target indices in `kE`
        let _ ← checkTeleStore
          (inferM kE ka kI.nlevels fuel ordCtx · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel)
          (convM kE ka kI.nlevels fuel ordCtx)
          fls psVs idxTeleS kc.targetIndices
        -- (M4) recursive fields (ordinary: target = .inl s₁, tele with `LevelOK`, indices in `kE`)
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          match krf.target with
          | Sum.inl s₁ => do
            let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
            let (rfVs, rfCtx) ← checkKTeleTypesM kE ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
            let _ ← checkTeleStore
              (inferM kE ka kI.nlevels fuel rfCtx · (VEnv.mk fls rfVs))
              (evalM kE ka kI.nlevels fuel · (VEnv.mk fls rfVs))
              (evalM kE ka kI.nlevels fuel)
              (convM kE ka kI.nlevels fuel rfCtx)
              fls psVs idxTele1 krf.indices
            pure ()
          | Sum.inr _ => StoreM.fail) Store.empty).map (fun _ => ())

/-- Check an ordinary (non-nested, small, predecessor-scoped) inductive block in `kE`,
threading a single memoisation `Store` across the entire block.
Guarantees BOTH `InductiveBlockWF E I` AND `I.SetSmall E` (`Entry.SetSupported`). -/
def checkOrdinaryInductive (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Bool :=
  (checkOrdinaryInductiveRes fuel kE kI ka).isOk

/-- Exhaustion-aware general inductive checker returning `.error true` on fuel exhaustion
and `.error false` on definite rejection. -/
def checkGeneralInductiveRes (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) :
    Except Bool Unit :=
  ((do
    StoreM.guard (checkLevelValid kI.nlevels kI.level)
    StoreM.guard (kI.indices.size == kI.ctors.size)
    let fls := FLevel.params kI.nlevels
    let selfPos := kE.size
    -- (M1) params
    let (psVs, psCtx) ← checkKTeleTypesM kE ka kI.nlevels fuel none List.nil VCtx.empty kI.params
    -- (M2) indices
    allMStore kI.indices.size fun s => do
      let idxTele ← StoreM.ofOption kI.indices[s]?
      let _ ← checkKTeleTypesM kE ka kI.nlevels fuel none psVs psCtx idxTele
      pure ()
    -- (M6)–(M8) auxiliary sorts (pure `NoRec` checks)
    StoreM.ofOption (allM kI.auxSorts.size fun a => do
      let kaux ← kI.auxSorts[a]?
      let some (.«inductive» kIa) := kE[kaux.containerPos]? | none
      let idxTeleA ← kIa.indices[kaux.sort]?
      let csA ← kIa.ctors[kaux.sort]?
      guard (kaux.nindices == idxTeleA.size)
      guard (kaux.ctors.size == csA.size)
      guard (kaux.levels.size == kIa.nlevels && checkLevelsValid kI.nlevels kaux.levels)
      guard (kaux.params.size == kIa.params.size)
      -- (M6) relevance domination
      if kaux.ctors.size > 0 then
        guard (kLevelLe kI.nlevels kI.level (.imax kI.level (kIa.level.inst kaux.levels)))
      -- (M7) aux params in `DefeqNoRec` + `NoSelfCtorRecr`
      guard (kaux.params.all (·.noSelfCtorRecr selfPos))
      guard (noRecCheckTeleArgs kE kI kI.nlevels fuel kI.params kaux.levels #[] kIa.params kaux.params)
      -- (M8) aux ctors
      allM kaux.ctors.size fun c => do
        let kac ← kaux.ctors[c]?
        let kcA ← csA[c]?
        guard (kac.ctorNfields == kcA.ordinary.size)
        guard (kac.ctorNrecFields == kcA.recursive.size)
        let nIhs := kac.ihFieldPos.size
        guard (kac.ihTarget.size == nIhs && kac.ihTele.size == nIhs && kac.ihIndices.size == nIhs)
        let auxFieldTele ← buildAuxFieldTele kE kaux c
        let ctxF := kI.params ++ auxFieldTele
        let nTotalFields := kac.ctorNfields + kac.ctorNrecFields
        allM nIhs fun f => do
          let j ← kac.ihFieldPos[f]?
          guard (j < nTotalFields)
          let tgt ← kac.ihTarget[f]?
          let ihTele ← kac.ihTele[f]?
          let ihIdx ← kac.ihIndices[f]?
          -- (M8a) ihTele in `DefeqNoRec` + `NoSelfCtorRecr`
          guard (ihTele.all (·.noSelfCtorRecr selfPos))
          guard (noRecCheckTele kE kI kI.nlevels fuel ctxF ihTele)
          -- (M8b) ihIndices in `DefeqNoRec` + `NoSelfCtorRecr`
          guard (ihIdx.all (·.noSelfCtorRecr selfPos))
          let (tLs, tPs, tIdxTele) ← getTargetIndexSpec kE kI tgt (nTotalFields + ihTele.size)
          guard (noRecCheckTeleArgs kE kI kI.nlevels fuel (ctxF ++ ihTele) tLs tPs tIdxTele ihIdx)
          -- (M8c) ihConv in `TypeEqNoRec`
          let fieldTy ← ctxLookupType ctxF (nTotalFields - 1 - j)
          let sortExpr ← buildSortTypeExpr kE kI tgt (nTotalFields + ihTele.size) ihIdx
          let rhsTy := mkPiFromTele ihTele sortExpr
          guard (noRecConvType kE kI kI.nlevels fuel ctxF fieldTy rhsTy)
          pure ())
    -- (M3), (M4a), (M4b), (M5) primary ctors
    allMStore kI.ctors.size fun s => do
      let cs ← StoreM.ofOption kI.ctors[s]?
      let idxTeleS ← StoreM.ofOption kI.indices[s]?
      allMStore cs.size fun c => do
        let kc ← StoreM.ofOption cs[c]?
        -- (M3) ordinary fields with `LevelOK`
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE ka kI fuel true psVs psCtx kc.ordinary
        let nfields := kc.ordinary.size
        let ordTele := kc.ordinary.map KField.type
        -- (M5) target indices in `kE`
        let _ ← checkTeleStore
          (inferM kE ka kI.nlevels fuel ordCtx · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel)
          (convM kE ka kI.nlevels fuel ordCtx)
          fls psVs idxTeleS kc.targetIndices
        -- (M4a) rf.tele in `kE` with `LevelOK` + (M4b) rf.indices in `DefeqNoRec`
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          let _ ← checkKTeleTypesM kE ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
          StoreM.guard (krf.indices.all (·.noSelfCtorRecr selfPos))
          let (tLs, tPs, tIdxTele) ← StoreM.ofOption (getTargetIndexSpec kE kI krf.target (nfields + krf.tele.size))
          StoreM.guard (noRecCheckTeleArgs kE kI kI.nlevels fuel (kI.params ++ ordTele ++ krf.tele) tLs tPs tIdxTele krf.indices)
          pure ()) Store.empty).map (fun _ => ())

/-- Check a general (possibly nested or self-indexed) inductive block in `kE` against `(M1)`–`(M8)`.
Uses the memoised value checker (sharing one `Store` across the block) for predecessor-scoped parts
`(M1)`–`(M3)`, `(M4a)`, `(M5)` and the `NoRec` family-only checker for `(M4b)`, `(M7)`, `(M8)`. -/
def checkGeneralInductive (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Bool :=
  (checkGeneralInductiveRes fuel kE kI ka).isOk

/-! ### Nested inductive consistency admission (`lab/ideas/kernel-soundness/nested-inductive-consistency.md`) -/

mutual
/-- Check that `pAtom` holds on every node of an expression, tracking binder depth. -/
def kExprAll (pAtom : Nat → KExpr → Bool) (depth : Nat) : KExpr → Bool
  | e@(.bvar _) | e@(.sort _) | e@(.const _ _) | e@(.head _) => pAtom depth e
  | e@(.ind _ _ _ ps is) => pAtom depth e && kExprArrAll pAtom depth ps && kExprArrAll pAtom depth is
  | e@(.ctor _ _ _ _ ps fds recFds) =>
    pAtom depth e && kExprArrAll pAtom depth ps && kExprArrAll pAtom depth fds &&
      kExprArrAll pAtom depth recFds
  | e@(.recr _ _ _ _ ps ms mins is maj) =>
    pAtom depth e && kExprArrAll pAtom depth ps && kExprArrAll pAtom depth ms &&
      kExprArrAll pAtom depth mins && kExprArrAll pAtom depth is && kExprAll pAtom depth maj
  | e@(.quot _ _ α r) => pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r
  | e@(.quotMk _ _ α r a) =>
    pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r && kExprAll pAtom depth a
  | e@(.quotLift _ _ _ α r β f h a) =>
    pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r &&
      kExprAll pAtom depth β && kExprAll pAtom depth f && kExprAll pAtom depth h &&
      kExprAll pAtom depth a
  | e@(.quotInd _ _ α r β f a) =>
    pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r &&
      kExprAll pAtom depth β && kExprAll pAtom depth f && kExprAll pAtom depth a
  | e@(.natLit _ _) | e@(.strLit _ _) => pAtom depth e
  | e@(.proj _ _ _ _ x) => pAtom depth e && kExprAll pAtom depth x
  | e@(.app f a) => pAtom depth e && kExprAll pAtom depth f && kExprAll pAtom depth a
  | e@(.lam t b) | e@(.forallE t b) =>
    pAtom depth e && kExprAll pAtom depth t && kExprAll pAtom (depth + 1) b
  | e@(.letE t v b) =>
    pAtom depth e && kExprAll pAtom depth t && kExprAll pAtom depth v &&
      kExprAll pAtom (depth + 1) b

def kExprListAll (pAtom : Nat → KExpr → Bool) (depth : Nat) : List KExpr → Bool
  | List.nil => true
  | x :: xs => kExprAll pAtom depth x && kExprListAll pAtom depth xs

def kExprArrAll (pAtom : Nat → KExpr → Bool) (depth : Nat) (xs : Array KExpr) : Bool :=
  kExprListAll pAtom depth xs.toList
end

def kExprNoOccAtom (pos : Nat) (_ : Nat) : KExpr → Bool
  | .head kh => kh.pos != pos
  | .ind p _ _ _ _ | .ctor p _ _ _ _ _ _ | .recr p _ _ _ _ _ _ _ _ => p != pos
  | .natLit np _ => np != pos
  | .strLit sp _ =>
    sp.natPos != pos && sp.listPos != pos && sp.charPos != pos &&
      sp.charOfNatPos != pos && sp.stringOfListPos != pos
  | .proj .. => false
  | _ => true

/-- Check that `pos` does not occur anywhere inside an expression. -/
def kExprNoOcc (pos : Nat) (e : KExpr) : Bool :=
  kExprAll (kExprNoOccAtom pos) 0 e

def kExprArrNoOcc (pos : Nat) (xs : Array KExpr) : Bool :=
  kExprArrAll (kExprNoOccAtom pos) 0 xs

/-- Check that no free de Bruijn variable at cutoff `depth` satisfies `forbidden (idx - depth)`. -/
def kExprAvoidsBVars (forbidden : Nat → Bool) (depth : Nat) (e : KExpr) : Bool :=
  kExprAll (fun d => fun
    | .bvar idx => if idx < d then true else !forbidden (idx - d)
    | _ => true) depth e

/-- Check that `e` at depth `nparams + nfields + dDepth` does not reference any earlier
ordinary field position `q ∈ childFields` (which sits at `bvar (dDepth + (nfields - 1 - q))`). -/
def kExprAvoidsFields (childFields : List Nat) (nfields dDepth : Nat) (e : KExpr) : Bool :=
  kExprAvoidsBVars (fun idx => childFields.any fun q => idx == nfields - 1 - q) dDepth e

mutual
/-- Lower all free `bvar`s above `depth` by `shift`, failing if any `bvar` falls in `[depth, depth + shift)`. -/
def kExprLower (shift : Nat) (depth : Nat) : KExpr → Option KExpr
  | .bvar idx =>
    if idx < depth then some (.bvar idx)
    else if idx < depth + shift then none
    else some (.bvar (idx - shift))
  | .sort fl => some (.sort fl)
  | .const p ls => some (.const p ls)
  | .head kh => some (.head kh)
  | .ind p s ls ps is => do
    let ps' ← kExprArrLower shift depth ps
    let is' ← kExprArrLower shift depth is
    some (.ind p s ls ps' is')
  | .ctor p s c ls ps fds recFds => do
    let ps' ← kExprArrLower shift depth ps
    let fds' ← kExprArrLower shift depth fds
    let recFds' ← kExprArrLower shift depth recFds
    some (.ctor p s c ls ps' fds' recFds')
  | .recr p s ls l ps ms mins is maj => do
    let ps' ← kExprArrLower shift depth ps
    let ms' ← kExprArrLower shift depth ms
    let mins' ← kExprArrLower shift depth mins
    let is' ← kExprArrLower shift depth is
    let maj' ← kExprLower shift depth maj
    some (.recr p s ls l ps' ms' mins' is' maj')
  | .quot p l α r => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    some (.quot p l α' r')
  | .quotMk p l α r a => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    let a' ← kExprLower shift depth a
    some (.quotMk p l α' r' a')
  | .quotLift p l1 l2 α r β f h a => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    let β' ← kExprLower shift depth β
    let f' ← kExprLower shift depth f
    let h' ← kExprLower shift depth h
    let a' ← kExprLower shift depth a
    some (.quotLift p l1 l2 α' r' β' f' h' a')
  | .quotInd p l α r β f a => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    let β' ← kExprLower shift depth β
    let f' ← kExprLower shift depth f
    let a' ← kExprLower shift depth a
    some (.quotInd p l α' r' β' f' a')
  | .natLit np n => some (.natLit np n)
  | .strLit sp s => some (.strLit sp s)
  | .proj .. => none
  | .app f a => do
    let f' ← kExprLower shift depth f
    let a' ← kExprLower shift depth a
    some (.app f' a')
  | .lam t b => do
    let t' ← kExprLower shift depth t
    let b' ← kExprLower shift (depth + 1) b
    some (.lam t' b')
  | .forallE t b => do
    let t' ← kExprLower shift depth t
    let b' ← kExprLower shift (depth + 1) b
    some (.forallE t' b')
  | .letE t v b => do
    let t' ← kExprLower shift depth t
    let v' ← kExprLower shift depth v
    let b' ← kExprLower shift (depth + 1) b
    some (.letE t' v' b')

def kExprListLower (shift : Nat) (depth : Nat) : List KExpr → Option (List KExpr)
  | List.nil => some List.nil
  | x :: xs => do
    let x' ← kExprLower shift depth x
    let xs' ← kExprListLower shift depth xs
    some (x' :: xs')

def kExprArrLower (shift : Nat) (depth : Nat) (xs : Array KExpr) : Option (Array KExpr) :=
  (kExprListLower shift depth xs.toList).map List.toArray
end

theorem array_sizeOf_toList_lt {α : Type} [SizeOf α] (a : Array α) :
    sizeOf a.toList < sizeOf a := by
  cases a; simp

/-- Check that every level parameter index in `fl` is `< ℓ`. -/
def kLevelWf (ℓ : Nat) : FLevel → Bool
  | .zero => true
  | .succ l => kLevelWf ℓ l
  | .max l₁ l₂ | .imax l₁ l₂ => kLevelWf ℓ l₁ && kLevelWf ℓ l₂
  | .param i => i < ℓ

mutual
/-- Pure check that every occurrence of `selfPos` in `e` at scope depth `depth` (with `nparams ≤ depth`)
is `.ind selfPos _ (FLevel.params nlevels) (outer param bvars) is` with uniformly self-uniform `is`,
and no `.ctor selfPos`, `.recr selfPos`, `.head` at `selfPos`, or `.proj`. -/
def kExprSelfUniform (selfPos nlevels nparams depth : Nat) : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .head kh => kh.pos != selfPos
  | .ind p _ ls ps is =>
    if p == selfPos then
      ls == FLevel.params nlevels &&
      ps == Array.ofFn (fun q : Fin nparams => KExpr.bvar (depth - 1 - q.val)) &&
      kExprArrSelfUniform selfPos nlevels nparams depth is
    else
      kExprArrSelfUniform selfPos nlevels nparams depth ps &&
      kExprArrSelfUniform selfPos nlevels nparams depth is
  | .ctor p _ _ _ ps fds recFds =>
    p != selfPos &&
    kExprArrSelfUniform selfPos nlevels nparams depth ps &&
    kExprArrSelfUniform selfPos nlevels nparams depth fds &&
    kExprArrSelfUniform selfPos nlevels nparams depth recFds
  | .recr p _ _ _ ps ms mins is maj =>
    p != selfPos &&
    kExprArrSelfUniform selfPos nlevels nparams depth ps &&
    kExprArrSelfUniform selfPos nlevels nparams depth ms &&
    kExprArrSelfUniform selfPos nlevels nparams depth mins &&
    kExprArrSelfUniform selfPos nlevels nparams depth is &&
    kExprSelfUniform selfPos nlevels nparams depth maj
  | .quot _ _ α r =>
    kExprSelfUniform selfPos nlevels nparams depth α &&
    kExprSelfUniform selfPos nlevels nparams depth r
  | .quotMk _ _ α r a =>
    kExprSelfUniform selfPos nlevels nparams depth α &&
    kExprSelfUniform selfPos nlevels nparams depth r &&
    kExprSelfUniform selfPos nlevels nparams depth a
  | .quotLift _ _ _ α r β f h a =>
    kExprSelfUniform selfPos nlevels nparams depth α &&
    kExprSelfUniform selfPos nlevels nparams depth r &&
    kExprSelfUniform selfPos nlevels nparams depth β &&
    kExprSelfUniform selfPos nlevels nparams depth f &&
    kExprSelfUniform selfPos nlevels nparams depth h &&
    kExprSelfUniform selfPos nlevels nparams depth a
  | .quotInd _ _ α r β f a =>
    kExprSelfUniform selfPos nlevels nparams depth α &&
    kExprSelfUniform selfPos nlevels nparams depth r &&
    kExprSelfUniform selfPos nlevels nparams depth β &&
    kExprSelfUniform selfPos nlevels nparams depth f &&
    kExprSelfUniform selfPos nlevels nparams depth a
  | .natLit np _ => np != selfPos
  | .strLit sp _ =>
    sp.natPos != selfPos && sp.listPos != selfPos && sp.charPos != selfPos &&
    sp.charOfNatPos != selfPos && sp.stringOfListPos != selfPos
  | .proj .. => false
  | .app f a =>
    kExprSelfUniform selfPos nlevels nparams depth f &&
    kExprSelfUniform selfPos nlevels nparams depth a
  | .lam t b | .forallE t b =>
    kExprSelfUniform selfPos nlevels nparams depth t &&
    kExprSelfUniform selfPos nlevels nparams (depth + 1) b
  | .letE t v b =>
    kExprSelfUniform selfPos nlevels nparams depth t &&
    kExprSelfUniform selfPos nlevels nparams depth v &&
    kExprSelfUniform selfPos nlevels nparams (depth + 1) b

def kExprListSelfUniform (selfPos nlevels nparams depth : Nat) : List KExpr → Bool
  | List.nil => true
  | x :: xs =>
    kExprSelfUniform selfPos nlevels nparams depth x &&
    kExprListSelfUniform selfPos nlevels nparams depth xs

def kExprArrSelfUniform (selfPos nlevels nparams depth : Nat) (xs : Array KExpr) : Bool :=
  kExprListSelfUniform selfPos nlevels nparams depth xs.toList
end

/-- A specialized earlier container sort in a finite positive public presentation of `kI`
(where `levels` live in `kI.nlevels` and `params` live in `kI.params`). -/
structure PosState where
  cPos : Nat
  sort : Nat
  levels : Array FLevel
  params : Array KExpr

instance : BEq PosState where
  beq s₁ s₂ := s₁.cPos == s₂.cPos && s₁.sort == s₂.sort &&
    s₁.levels == s₂.levels && s₁.params == s₂.params

instance : LawfulBEq PosState where
  eq_of_beq {a b} h := by
    change (a.cPos == b.cPos && a.sort == b.sort && a.levels == b.levels && a.params == b.params) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases a; cases b; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
  rfl {a} := by
    change (a.cPos == a.cPos && a.sort == a.sort && a.levels == a.levels && a.params == a.params) = true
    simp

mutual
/-- Pure check that `e` contains no `.head`, `.natLit`, `.strLit`, or `.proj` nodes,
so `KExpr.Denotes` is injective up to `kLevelEq` on `e`. -/
def kExprNoLitProjHead : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .head _ | .natLit _ _ | .strLit _ _ | .proj .. => false
  | .ind _ _ _ ps is => kExprArrNoLitProjHead ps && kExprArrNoLitProjHead is
  | .ctor _ _ _ _ ps fds recFds =>
    kExprArrNoLitProjHead ps && kExprArrNoLitProjHead fds && kExprArrNoLitProjHead recFds
  | .recr _ _ _ _ ps ms mins is maj =>
    kExprArrNoLitProjHead ps && kExprArrNoLitProjHead ms &&
    kExprArrNoLitProjHead mins && kExprArrNoLitProjHead is && kExprNoLitProjHead maj
  | .quot _ _ α r => kExprNoLitProjHead α && kExprNoLitProjHead r
  | .quotMk _ _ α r a => kExprNoLitProjHead α && kExprNoLitProjHead r && kExprNoLitProjHead a
  | .quotLift _ _ _ α r β f h a =>
    kExprNoLitProjHead α && kExprNoLitProjHead r && kExprNoLitProjHead β &&
    kExprNoLitProjHead f && kExprNoLitProjHead h && kExprNoLitProjHead a
  | .quotInd _ _ α r β f a =>
    kExprNoLitProjHead α && kExprNoLitProjHead r && kExprNoLitProjHead β &&
    kExprNoLitProjHead f && kExprNoLitProjHead a
  | .app f a => kExprNoLitProjHead f && kExprNoLitProjHead a
  | .lam t b | .forallE t b => kExprNoLitProjHead t && kExprNoLitProjHead b
  | .letE t v b => kExprNoLitProjHead t && kExprNoLitProjHead v && kExprNoLitProjHead b

def kExprListNoLitProjHead : List KExpr → Bool
  | List.nil => true
  | x :: xs => kExprNoLitProjHead x && kExprListNoLitProjHead xs

def kExprArrNoLitProjHead (xs : Array KExpr) : Bool :=
  kExprListNoLitProjHead xs.toList
end

mutual
/-- Structural equality on `KExpr` modulo `kLevelEq ℓ`, rejecting `.head`, `.natLit`, `.strLit`,
and `.proj` (so `kExprSemEq ℓ e₁ e₂ = true` is both sound and complete for denotational equality
on `kExprNoLitProjHead` terms). -/
def kExprSemEq (ℓ : Nat) : KExpr → KExpr → Bool
  | .bvar i₁, .bvar i₂ => i₁ == i₂
  | .sort l₁, .sort l₂ => kLevelEq ℓ l₁ l₂
  | .const p₁ ls₁, .const p₂ ls₂ => p₁ == p₂ && kLevelsEq ℓ ls₁ ls₂
  | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ =>
    p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ &&
    kExprArrSemEq ℓ ps₁ ps₂ && kExprArrSemEq ℓ is₁ is₂
  | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rs₁, .ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rs₂ =>
    p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && kLevelsEq ℓ ls₁ ls₂ &&
    kExprArrSemEq ℓ ps₁ ps₂ && kExprArrSemEq ℓ fds₁ fds₂ && kExprArrSemEq ℓ rs₁ rs₂
  | .recr p₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁, .recr p₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ =>
    p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ && kLevelEq ℓ l₁ l₂ &&
    kExprArrSemEq ℓ ps₁ ps₂ && kExprArrSemEq ℓ ms₁ ms₂ &&
    kExprArrSemEq ℓ mins₁ mins₂ && kExprArrSemEq ℓ is₁ is₂ && kExprSemEq ℓ maj₁ maj₂
  | .quot p₁ l₁ α₁ r₁, .quot p₂ l₂ α₂ r₂ =>
    p₁ == p₂ && kLevelEq ℓ l₁ l₂ && kExprSemEq ℓ α₁ α₂ && kExprSemEq ℓ r₁ r₂
  | .quotMk p₁ l₁ α₁ r₁ a₁, .quotMk p₂ l₂ α₂ r₂ a₂ =>
    p₁ == p₂ && kLevelEq ℓ l₁ l₂ && kExprSemEq ℓ α₁ α₂ && kExprSemEq ℓ r₁ r₂ && kExprSemEq ℓ a₁ a₂
  | .quotLift p₁ l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁, .quotLift p₂ l₁' l₂' α₂ r₂ β₂ f₂ h₂ a₂ =>
    p₁ == p₂ && kLevelEq ℓ l₁ l₁' && kLevelEq ℓ l₂ l₂' &&
    kExprSemEq ℓ α₁ α₂ && kExprSemEq ℓ r₁ r₂ && kExprSemEq ℓ β₁ β₂ &&
    kExprSemEq ℓ f₁ f₂ && kExprSemEq ℓ h₁ h₂ && kExprSemEq ℓ a₁ a₂
  | .quotInd p₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd p₂ l₂ α₂ r₂ β₂ f₂ a₂ =>
    p₁ == p₂ && kLevelEq ℓ l₁ l₂ &&
    kExprSemEq ℓ α₁ α₂ && kExprSemEq ℓ r₁ r₂ && kExprSemEq ℓ β₁ β₂ &&
    kExprSemEq ℓ f₁ f₂ && kExprSemEq ℓ a₁ a₂
  | .app f₁ a₁, .app f₂ a₂ => kExprSemEq ℓ f₁ f₂ && kExprSemEq ℓ a₁ a₂
  | .lam t₁ b₁, .lam t₂ b₂ => kExprSemEq ℓ t₁ t₂ && kExprSemEq ℓ b₁ b₂
  | .forallE t₁ b₁, .forallE t₂ b₂ => kExprSemEq ℓ t₁ t₂ && kExprSemEq ℓ b₁ b₂
  | .letE t₁ v₁ b₁, .letE t₂ v₂ b₂ =>
    kExprSemEq ℓ t₁ t₂ && kExprSemEq ℓ v₁ v₂ && kExprSemEq ℓ b₁ b₂
  | _, _ => false

def kExprListSemEq (ℓ : Nat) : List KExpr → List KExpr → Bool
  | List.nil, List.nil => true
  | x :: xs, y :: ys => kExprSemEq ℓ x y && kExprListSemEq ℓ xs ys
  | _, _ => false

def kExprArrSemEq (ℓ : Nat) (xs ys : Array KExpr) : Bool :=
  kExprListSemEq ℓ xs.toList ys.toList
end

/-- Semantic equality on `PosState` modulo `kLevelEq ℓ` and `kExprSemEq ℓ`. -/
def kPosStateSemEq (ℓ : Nat) (st₁ st₂ : PosState) : Bool :=
  st₁.cPos == st₂.cPos && st₁.sort == st₂.sort &&
  kLevelsEq ℓ st₁.levels st₂.levels &&
  kExprArrSemEq ℓ st₁.params st₂.params

/-- State comparison parameterized by `useSemEq` (`false` = fast syntactic `BEq` on the positive
path; `true` = `kPosStateSemEq` on the zero-capable path). -/
def posStateEq (ℓ : Nat) (useSemEq : Bool) (st₁ st₂ : PosState) : Bool :=
  if useSemEq then kPosStateSemEq ℓ st₁ st₂ else st₁ == st₂

/-- Index of the first state in `S` matching `st` under `posStateEq`. -/
def findPosStateIdx (ℓ : Nat) (useSemEq : Bool) (S : List PosState) (st : PosState) : Option Nat :=
  S.findIdx? (posStateEq ℓ useSemEq · st)

/-- Witness data returned by `checkPosFieldType` for a positive child ordinary field. -/
structure PosFieldInfo where
  target : Sum Nat Nat
  tele : List KExpr
  indices : Array KExpr

/-- Executable `NoRec` check of a positive child ordinary field `ty` under the real dependent
local context `curCtx` (initially `st.ctorOrdCtx c f`), peeling Π-binders and checking
universe bounds (`I.LevelOK`) for live targets, and (when `useSemEq = true`, i.e., zero-capable
blocks) index typing (`noRecCheckTeleArgs`) for container targets.
Returns `.error true` on fuel exhaustion or a `NoRec` decline, and `.error false` on definite
rejection. Soundness (`checkPosFieldType_sound`) additionally requires `EnvWF E₀`,
`KEnv.Denotes kE E₀`, and denotations of `kI`, `S`, `st`, `curCtx`, and `ty`. -/
def checkPosFieldType (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (useSemEq : Bool) (f : Nat) (childFields : List Nat) (dDepth : Nat)
    (curCtx : Array KExpr) (binderLevels : List FLevel) (ty : KExpr) : Except Bool PosFieldInfo :=
  match fuel with
  | 0 => .error true
  | fuel' + 1 =>
    let depth := kI.params.size + f + dDepth
    match noRecWhnfType kE kI kI.nlevels fuel curCtx ty with
    | none => .error true
    | some (w, _) =>
      match w with
      | .forallE dom body =>
        match noRecWhnfType kE kI kI.nlevels fuel curCtx dom with
        | none => .error true
        | some (dom', uDom) =>
          let domRep? :=
            if kExprNoOcc kE.size dom && kExprAvoidsFields childFields f dDepth dom then
              some dom
            else if kExprNoOcc kE.size dom' && kExprAvoidsFields childFields f dDepth dom' then
              some dom'
            else none
          match domRep? with
          | none => .error false
          | some domRep =>
            match checkPosFieldType fuel' kE kI S useSemEq f childFields (dDepth + 1)
              (curCtx.push domRep) (uDom :: binderLevels) body with
            | .error hf => .error hf
            | .ok info => .ok { info with tele := domRep :: info.tele }
      | .ind p s' ls' ps' is' =>
        if p == kE.size then
          if s' < kI.indices.size &&
             ls' == FLevel.params kI.nlevels &&
             ps' == Array.ofFn (fun q : Fin kI.params.size => KExpr.bvar (depth - 1 - q.val)) &&
             kExprArrNoOcc kE.size is' &&
             binderLevels.all (fun u => kLevelLe kI.nlevels (.imax u kI.level) kI.level) then
            .ok ⟨.inl s', List.nil, is'⟩
          else .error false
        else if hp : p < kE.size then
          if kExprArrNoOcc kE.size is' then
            match kExprArrLower (f + dDepth) 0 ps' with
            | none => .error false
            | some psBase =>
              match findPosStateIdx kI.nlevels useSemEq S ⟨p, s', ls', psBase⟩ with
              | none => .error false
              | some k' =>
                let isLive := match kE[p] with
                  | .«inductive» kIa' => (kIa'.ctors[s']?.map (fun cs => !cs.isEmpty)).getD true
                  | _ => true
                if !isLive || binderLevels.all (fun u => kLevelLe kI.nlevels (.imax u kI.level) kI.level) then
                  if !useSemEq then
                    .ok ⟨.inr k', List.nil, is'⟩
                  else
                    match kE[p] with
                    | .«inductive» kIa' =>
                      if hs' : s' < kIa'.indices.size then
                        let psLifted := psBase.map (·.lift 0 (f + dDepth))
                        if noRecCheckTeleArgs kE kI kI.nlevels fuel curCtx ls' psLifted kIa'.indices[s'] is' then
                          .ok ⟨.inr k', List.nil, is'⟩
                        else .error true
                      else .error false
                    | _ => .error false
                else .error false
          else .error false
        else .error false
      | _ => .error false

/-- Check ordinary fields of `kcA` against `S` under their real dependent local contexts `ordCtx`,
returning `.ok (childFields, childInfos)`, `.error true` on fuel exhaustion or `NoRec` decline,
or `.error false` on definite rejection.
Soundness (`checkPosOrdFields_sound`) requires `EnvWF E₀`, `KEnv.Denotes kE E₀`, and denotations
of `kI`, `S`, `st` (with typed parameters), and `ords`. -/
def checkPosOrdFields (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (useSemEq : Bool) (st : PosState) (ords : Array KField) :
    Except Bool (List Nat × List (Nat × PosFieldInfo)) :=
  let rec go (f : Nat) (ordCtx : Array KExpr) (childFields : List Nat)
      (childInfos : List (Nat × PosFieldInfo)) : Except Bool (List Nat × List (Nat × PosFieldInfo)) :=
    if h : f < ords.size then
      let args := st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
      let ty := ords[f].type.instSubst st.levels args 0
      if kExprNoOcc kE.size ty && kExprAvoidsFields childFields f 0 ty then
        go (f + 1) (ordCtx.push ty) childFields childInfos
      else
        match noRecWhnfType kE kI kI.nlevels fuel ordCtx ty with
        | none => .error true
        | some (ty', _) =>
          if kExprNoOcc kE.size ty' && kExprAvoidsFields childFields f 0 ty' then
            go (f + 1) (ordCtx.push ty) childFields childInfos
          else
            match checkPosFieldType fuel kE kI S useSemEq f childFields 0 ordCtx List.nil ty with
            | .ok info => go (f + 1) (ordCtx.push ty) (f :: childFields) ((f, info) :: childInfos)
            | .error hf => .error hf
    else .ok (childFields, childInfos)
  termination_by ords.size - f
  go 0 kI.params List.nil List.nil

/-- Executable `NoRec` 1-pass verification of `NestedStateValid₀ S st`.
Returns `.ok ctorInfos` (per-constructor child-field infos), `.error true` on fuel exhaustion or
`NoRec` decline, and `.error false` on definite rejection. -/
def checkPosStateIn (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (useSemEq : Bool) (st : PosState) : Except Bool (Array (List (Nat × PosFieldInfo))) :=
  if hlt : st.cPos < kE.size then
    match kE[st.cPos] with
    | .«inductive» kIa =>
      if st.levels.size == kIa.nlevels && st.levels.all (kLevelWf kI.nlevels) &&
          st.params.size == kIa.params.size then
        if hs : st.sort < kIa.indices.size then
          if hc : st.sort < kIa.ctors.size then
            let csA := kIa.ctors[st.sort]
            let lSt := kIa.level.inst st.levels
            let levelOk :=
              if csA.size > 0 then
                kLevelLe kI.nlevels kI.level (.imax kI.level lSt) &&
                kLevelLe kI.nlevels (.imax lSt kI.level) kI.level
              else true
            if !levelOk then .error false
            else if !noRecCheckTeleArgs kE kI kI.nlevels fuel kI.params st.levels #[] kIa.params st.params then
              .error true
            else
              let rec goCtors (c : Nat) (acc : Array (List (Nat × PosFieldInfo))) :
                  Except Bool (Array (List (Nat × PosFieldInfo))) :=
                if hcLt : c < csA.size then
                  let kcA := csA[c]
                  match checkPosOrdFields fuel kE kI S useSemEq st kcA.ordinary with
                  | .error hf => .error hf
                  | .ok (childFields, childInfos) =>
                    let nOrd := kcA.ordinary.size
                    let tgtOk := (List.range kcA.targetIndices.size).all fun i =>
                      if hi : i < kcA.targetIndices.size then
                        let args := st.params.map (·.lift 0 nOrd) ++
                          Array.ofFn (fun q : Fin nOrd => KExpr.bvar (nOrd - 1 - q.val))
                        let ti := kcA.targetIndices[i].instSubst st.levels args 0
                        kExprNoOcc kE.size ti
                      else false
                    let recOk := (List.range kcA.recursive.size).all fun r =>
                      if hr : r < kcA.recursive.size then
                        let krf := kcA.recursive[r]
                        let teleOk := (List.range krf.tele.size).all fun j =>
                          if hj : j < krf.tele.size then
                            let shift := nOrd + j
                            let args := st.params.map (·.lift 0 shift) ++
                              Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                            let bTy := krf.tele[j].instSubst st.levels args 0
                            kExprNoOcc kE.size bTy && kExprAvoidsFields childFields nOrd j bTy
                          else false
                        let idxROk := (List.range krf.indices.size).all fun i =>
                          if hi : i < krf.indices.size then
                            let shift := nOrd + krf.tele.size
                            let args := st.params.map (·.lift 0 shift) ++
                              Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                            let rIdx := krf.indices[i].instSubst st.levels args 0
                            kExprNoOcc kE.size rIdx
                          else false
                        let tgtStateOk :=
                          match krf.target with
                          | .inl s₁ =>
                            (findPosStateIdx kI.nlevels useSemEq S ⟨st.cPos, s₁, st.levels, st.params⟩).isSome
                          | .inr a₁ =>
                            if ha₁ : a₁ < kIa.auxSorts.size then
                              let kaux₁ := kIa.auxSorts[a₁]
                              (findPosStateIdx kI.nlevels useSemEq S ⟨kaux₁.containerPos, kaux₁.sort,
                                kaux₁.levels.map (·.inst st.levels),
                                kaux₁.params.map (·.instSubst st.levels st.params 0)⟩).isSome
                            else false
                        teleOk && idxROk && tgtStateOk
                      else false
                    if tgtOk && recOk then goCtors (c + 1) (acc.push childInfos) else .error false
                else .ok acc
              termination_by csA.size - c
              goCtors 0 #[]
          else .error false
        else .error false
      else .error false
    | _ => .error false
  else .error false

/-- Executable verifier for a closed positive presentation graph `S`, threading exhaustion/decline
(`.error true`) vs definite rejection (`.error false`). -/
def checkPosGraph (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (useSemEq : Bool) : Except Bool (Array (Array (List (Nat × PosFieldInfo)))) :=
  let auxOk := (List.range kI.auxSorts.size).all fun a =>
    if ha : a < kI.auxSorts.size then
      let kaux := kI.auxSorts[a]
      (findPosStateIdx kI.nlevels useSemEq S ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩).isSome
    else false
  if !auxOk then .error false
  else
    let rec go : List PosState → Array (Array (List (Nat × PosFieldInfo))) →
        Except Bool (Array (Array (List (Nat × PosFieldInfo))))
      | List.nil, acc => .ok acc
      | st :: rest, acc =>
        match checkPosStateIn fuel kE kI S useSemEq st with
        | .ok ctorInfos => go rest (acc.push ctorInfos)
        | .error hf => .error hf
    go S #[]

/-- Collect successor `PosState`s referenced by a positive ordinary field type `ty` using
`noRecWhnfType`, returning `.error true` on fuel exhaustion or `NoRec` decline and `.error false`
on definite failure. -/
def collectPosFieldStates (fuel : Nat) (kE : KEnv) (kI : KInductive)
    (f : Nat) (dDepth : Nat) (curCtx : Array KExpr) (ty : KExpr) : Except Bool (List PosState) :=
  match fuel with
  | 0 => .error true
  | fuel' + 1 =>
    match noRecWhnfType kE kI kI.nlevels fuel curCtx ty with
    | none => .error true
    | some (.forallE dom body, _) =>
      collectPosFieldStates fuel' kE kI f (dDepth + 1) (curCtx.push dom) body
    | some (.ind p s' ls' ps' _, _) =>
      if p == kE.size then .ok List.nil
      else if p < kE.size then
        match kExprArrLower (f + dDepth) 0 ps' with
        | some psBase => .ok [⟨p, s', ls', psBase⟩]
        | none => .error false
      else .error false
    | some (_, _) => .error false

/-- Collect all successor `PosState`s reachable in one step from `st` across all constructors of
`st`, threading `.error true` (exhaustion/decline) vs `.error false` (definite failure). -/
def stepPosState (fuel : Nat) (kE : KEnv) (kI : KInductive) (st : PosState) : Except Bool (List PosState) :=
  if hlt : st.cPos < kE.size then
    match kE[st.cPos] with
    | .«inductive» kIa =>
      if hc : st.sort < kIa.ctors.size then
        let csA := kIa.ctors[st.sort]
        let rec goCtors (c : Nat) (acc : List PosState) : Except Bool (List PosState) :=
          if hcl : c < csA.size then
            let kcA := csA[c]
            let rec goOrds (f : Nat) (ordCtx : Array KExpr) (accO : List PosState) : Except Bool (List PosState) :=
              if hf : f < kcA.ordinary.size then
                let args := st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
                let ty := kcA.ordinary[f].type.instSubst st.levels args 0
                if kExprNoOcc kE.size ty then
                  goOrds (f + 1) (ordCtx.push ty) accO
                else
                  match noRecWhnfType kE kI kI.nlevels fuel ordCtx ty with
                  | none => .error true
                  | some (ty', _) =>
                    if kExprNoOcc kE.size ty' then
                      goOrds (f + 1) (ordCtx.push ty) accO
                    else
                      match collectPosFieldStates fuel kE kI f 0 ordCtx ty with
                      | .ok nexts => goOrds (f + 1) (ordCtx.push ty) (nexts ++ accO)
                      | .error hf => .error hf
              else .ok accO
            termination_by kcA.ordinary.size - f
            let rec goRecs (r : Nat) (accR : List PosState) : Except Bool (List PosState) :=
              if hr : r < kcA.recursive.size then
                match kcA.recursive[r].target with
                | .inl s₁ =>
                  goRecs (r + 1) (⟨st.cPos, s₁, st.levels, st.params⟩ :: accR)
                | .inr a₁ =>
                  if ha₁ : a₁ < kIa.auxSorts.size then
                    let kaux₁ := kIa.auxSorts[a₁]
                    let st₁ : PosState := ⟨kaux₁.containerPos, kaux₁.sort,
                      kaux₁.levels.map (·.inst st.levels),
                      kaux₁.params.map (·.instSubst st.levels st.params 0)⟩
                    goRecs (r + 1) (st₁ :: accR)
                  else .error false
              else .ok accR
            termination_by kcA.recursive.size - r
            match goOrds 0 kI.params acc with
            | .error hf => .error hf
            | .ok acc1 =>
              match goRecs 0 acc1 with
              | .error hf => .error hf
              | .ok acc2 => goCtors (c + 1) acc2
          else .ok acc
        termination_by csA.size - c
        goCtors 0 List.nil
      else .error false
    | _ => .error false
  else .error false

/-- Discover the finite closed positive presentation graph reachable from `kI.auxSorts`, returning
`.error true` on fuel exhaustion or `NoRec` decline and `.error false` on definite failure. -/
def discoverPosStates (fuel : Nat) (kE : KEnv) (kI : KInductive) (useSemEq : Bool := false) :
    Except Bool (List PosState) :=
  let init : List PosState := kI.auxSorts.toList.map fun kaux =>
    ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩
  let rec loop : Nat → List PosState → List PosState → Except Bool (List PosState)
    | _, List.nil, visited => .ok visited
    | 0, _ :: _, _ => .error true
    | budget + 1, st :: rest, visited =>
      if visited.any (posStateEq kI.nlevels useSemEq · st) then
        loop budget rest visited
      else
        match stepPosState fuel kE kI st with
        | .error hf => .error hf
        | .ok nexts => loop budget (nexts ++ rest) (st :: visited)
  loop fuel init List.nil

/-- Family member of container state `st₀` at sort index `t` (`.inl s₁` primary or `.inr a₁` aux). -/
def posStateFam (kE : KEnv) (st₀ : PosState) (t : Sum Nat Nat) : Option PosState :=
  match t with
  | .inl s₁ => some ⟨st₀.cPos, s₁, st₀.levels, st₀.params⟩
  | .inr a₁ =>
    match kE[st₀.cPos]? with
    | some (.«inductive» kIa₀) =>
      match kIa₀.auxSorts[a₁]? with
      | some kaux₁ =>
        some ⟨kaux₁.containerPos, kaux₁.sort,
          kaux₁.levels.map (·.inst st₀.levels),
          kaux₁.params.map (·.instSubst st₀.levels st₀.params 0)⟩
      | none => none
    | _ => none

/-- Check binder-by-binder `TypeEqNoRec` between two telescopes `tele₁`, `tele₂` over `ctx`. -/
def noRecConvTele (kE : KEnv) (kI : KInductive) (ℓ fuel : Nat)
    (ctx tele₁ tele₂ : Array KExpr) : Bool :=
  tele₁.size == tele₂.size &&
    (List.range tele₁.size).all fun j =>
      noRecConvType kE kI ℓ fuel (ctx ++ tele₁.extract 0 j)
        (tele₁[j]?.getD default) (tele₂[j]?.getD default)

/-- Check `NestedTarget.IdxEqNoRec` between `is₁` and `is₂` for target `tgt` (`.inl s'` primary
sort of `kI`, or `.inr k'` state `S[k']`) under context `ctx` extending `kI.params`. -/
def noRecConvTargetIndices (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (ctx : Array KExpr) (tgt : Sum Nat Nat) (is₁ is₂ : Array KExpr) : Bool :=
  if !(kI.params.size ≤ ctx.size) || !is₁.all KExpr.noProj || !is₂.all KExpr.noProj then
    false
  else
    match tgt with
    | .inl s' =>
      if hs' : s' < kI.indices.size then
        let psVars := Array.ofFn (fun p : Fin kI.params.size => KExpr.bvar (ctx.size - 1 - p.val))
        noRecConvTeleArgs kE kI kI.nlevels fuel ctx (FLevel.params kI.nlevels) psVars kI.indices[s'] is₁ is₂
      else false
    | .inr k' =>
      match S[k']? with
      | none => false
      | some st' =>
        if hlt : st'.cPos < kE.size then
          match kE[st'.cPos] with
          | .«inductive» kIa' =>
            if hs' : st'.sort < kIa'.indices.size then
              let psLifted := st'.params.map (·.lift 0 (ctx.size - kI.params.size))
              noRecConvTeleArgs kE kI kI.nlevels fuel ctx st'.levels psLifted kIa'.indices[st'.sort] is₁ is₂
            else false
          | _ => false
        else false

/-- Instantiate a container recursive-field telescope `krf.tele` at `st` and lift from
`nparams + nOrd` to `nparams + nOrd + shift` (i.e. `Ctx.renameN (Fin.castLE _) (st.substTele₂ _)`). -/
def liftSubstRecTele (st : PosState) (nOrd shift : Nat) (tele : Array KExpr) : Array KExpr :=
  Array.ofFn fun j : Fin tele.size =>
    let sc := nOrd + j.val
    let args := st.params.map (·.lift 0 sc) ++ Array.ofFn (fun q : Fin sc => KExpr.bvar (sc - 1 - q.val))
    (tele[j].instSubst st.levels args 0).lift j.val shift

/-- Instantiate container recursive-field indices `krf.indices` at `st` and lift from
`nparams + nOrd + arity` to `nparams + nOrd + shift + arity`. -/
def liftSubstRecIndices (st : PosState) (nOrd arity shift : Nat) (idxs : Array KExpr) : Array KExpr :=
  let sc := nOrd + arity
  let args := st.params.map (·.lift 0 sc) ++ Array.ofFn (fun q : Fin sc => KExpr.bvar (sc - 1 - q.val))
  idxs.map fun e => (e.instSubst st.levels args 0).lift arity shift

/-- Instantiate an earlier block's auxiliary IH telescope `ihTele` at `st₀` (`st₀.substTele₃`). -/
def substAuxIhTele (st₀ : PosState) (nFields nRecFields : Nat) (ihTele : Array KExpr) : Array KExpr :=
  Array.ofFn fun j : Fin ihTele.size =>
    let sc := nFields + nRecFields + j.val
    let args := st₀.params.map (·.lift 0 sc) ++ Array.ofFn (fun q : Fin sc => KExpr.bvar (sc - 1 - q.val))
    ihTele[j].instSubst st₀.levels args 0

/-- Instantiate an earlier block's auxiliary IH indices `ihIndices` at `st₀` (`st₀.substParams₃`). -/
def substAuxIhIndices (st₀ : PosState) (nFields nRecFields arity : Nat) (ihIdx : Array KExpr) : Array KExpr :=
  let sc := nFields + nRecFields + arity
  let args := st₀.params.map (·.lift 0 sc) ++ Array.ofFn (fun q : Fin sc => KExpr.bvar (sc - 1 - q.val))
  ihIdx.map fun e => e.instSubst st₀.levels args 0

/-- Executable verifier for `NestedZeroGraph.ihChild`: every `(M8)` IH slot of `kI` matches either
an ordinary child field (`NestedPosField`) or a native recursive field of its auxiliary container
state, with `TeleEqNoRec` and `NestedTarget.IdxEqNoRec` agreement. -/
def checkZeroIhChildren (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (graphInfos : Array (Array (List (Nat × PosFieldInfo)))) : Bool :=
  (List.range kI.auxSorts.size).all fun a =>
    match kI.auxSorts[a]? with
    | none => false
    | some kaux =>
      let stA : PosState := ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩
      match findPosStateIdx kI.nlevels true S stA with
      | none => false
      | some kA =>
        match graphInfos[kA]?, kE[kaux.containerPos]? with
        | some ctorInfos, some (.«inductive» kIa) =>
          match kIa.ctors[kaux.sort]? with
          | none => false
          | some csA =>
            (List.range kaux.ctors.size).all fun c =>
              match kaux.ctors[c]?, csA[c]?, ctorInfos[c]?, buildAuxFieldTele kE kaux c with
              | some kac, some kcA, some ordInfos, some auxFieldTele =>
                let ctxF := kI.params ++ auxFieldTele
                let nF := kI.params.size + kac.ctorNfields + kac.ctorNrecFields
                kac.ctorNfields == kcA.ordinary.size &&
                kac.ctorNrecFields == kcA.recursive.size &&
                ctxF.size == nF &&
                (List.range kac.ihFieldPos.size).all fun f =>
                  match kac.ihFieldPos[f]?, kac.ihTarget[f]?, kac.ihTele[f]?, kac.ihIndices[f]? with
                  | some pos, some ihTgtRaw, some ihTele, some ihIdx =>
                    let tgt? : Option (Sum Nat Nat) :=
                      match ihTgtRaw with
                      | .inl s' => some (.inl s')
                      | .inr a' =>
                        match kI.auxSorts[a']? with
                        | none => none
                        | some kaux' =>
                          (findPosStateIdx kI.nlevels true S
                            ⟨kaux'.containerPos, kaux'.sort, kaux'.levels, kaux'.params⟩).map .inr
                    match tgt? with
                    | none => false
                    | some tgt =>
                      if pos < kac.ctorNfields then
                        match ordInfos.find? (fun p => p.1 == pos) with
                        | none => false
                        | some (_, pfInfo) =>
                          let teleArr := pfInfo.tele.toArray
                          let shift := nF - (kI.params.size + pos)
                          let telePf := Array.ofFn (fun j : Fin teleArr.size => teleArr[j].lift j.val shift)
                          let idxPf := pfInfo.indices.map (·.lift teleArr.size shift)
                          pfInfo.target == tgt &&
                          teleArr.size == ihTele.size &&
                          noRecConvTele kE kI kI.nlevels fuel ctxF telePf ihTele &&
                          noRecConvTargetIndices fuel kE kI S (ctxF ++ telePf) tgt idxPf ihIdx
                      else
                        let r := pos - kac.ctorNfields
                        match kcA.recursive[r]?, tgt with
                        | some krf, .inr kA' =>
                          match posStateFam kE stA krf.target, S[kA']? with
                          | some stTgt, some stK' =>
                            let shift := kac.ctorNrecFields
                            let teleR := liftSubstRecTele stA kcA.ordinary.size shift krf.tele
                            let idxR := liftSubstRecIndices stA kcA.ordinary.size krf.tele.size shift krf.indices
                            kPosStateSemEq kI.nlevels stK' stTgt &&
                            krf.tele.size == ihTele.size &&
                            noRecConvTele kE kI kI.nlevels fuel ctxF teleR ihTele &&
                            noRecConvTargetIndices fuel kE kI S (ctxF ++ teleR) (.inr kA') idxR ihIdx
                          | _, _ => false
                        | _, _ => false
                  | _, _, _, _ => false
              | _, _, _, _ => false
        | _, _ => false

/-- Check whether ordinary-child edge `(st₀.fam (.inr a₁), c₁, fd, pfInfo)` targeting `.inr k'` is
backed by some `(M8)` IH slot `f` of `kIa₀` at `(a₁, c₁)` (`NestedOrdEdgeBacked`). -/
def isOrdEdgeBacked (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (st₀ : PosState) (kac₁ : KAuxCtor) (ctxF : Array KExpr) (nF fd : Nat)
    (pfInfo : PosFieldInfo) (k' : Nat) : Bool :=
  match S[k']? with
  | none => false
  | some stK' =>
    let teleArr := pfInfo.tele.toArray
    let shift := nF - (kI.params.size + fd)
    let telePf := Array.ofFn (fun j : Fin teleArr.size => teleArr[j].lift j.val shift)
    let idxPf := pfInfo.indices.map (·.lift teleArr.size shift)
    (List.range kac₁.ihFieldPos.size).any fun f =>
      match kac₁.ihFieldPos[f]?, kac₁.ihTarget[f]?, kac₁.ihTele[f]?, kac₁.ihIndices[f]? with
      | some pos, some ihTgt, some ihTele, some ihIdx =>
        match posStateFam kE st₀ ihTgt with
        | none => false
        | some stIh =>
          let teleIh := substAuxIhTele st₀ kac₁.ctorNfields kac₁.ctorNrecFields ihTele
          let idxIh := substAuxIhIndices st₀ kac₁.ctorNfields kac₁.ctorNrecFields ihTele.size ihIdx
          pos == fd &&
          kPosStateSemEq kI.nlevels stK' stIh &&
          teleArr.size == ihTele.size &&
          noRecConvTele kE kI kI.nlevels fuel ctxF telePf teleIh &&
          noRecConvTargetIndices fuel kE kI S (ctxF ++ telePf) (.inr k') idxPf idxIh
      | _, _, _, _ => false

/-- Check whether native recursive edge `(st₀.fam (.inr a₁), c₁, r, krf)` targeting `k'` is
backed by some `(M8)` IH slot `f` of `kIa₀` at `(a₁, c₁)` (`NestedRecEdgeBacked`). -/
def isRecEdgeBacked (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (st₀ stFam : PosState) (kac₁ : KAuxCtor) (ctxF : Array KExpr)
    (nOrd r : Nat) (krf : KRecField) (k' : Nat) : Bool :=
  match S[k']? with
  | none => false
  | some stK' =>
    let shift := kac₁.ctorNrecFields
    let teleR := liftSubstRecTele stFam nOrd shift krf.tele
    let idxR := liftSubstRecIndices stFam nOrd krf.tele.size shift krf.indices
    (List.range kac₁.ihFieldPos.size).any fun f =>
      match kac₁.ihFieldPos[f]?, kac₁.ihTarget[f]?, kac₁.ihTele[f]?, kac₁.ihIndices[f]? with
      | some pos, some ihTgt, some ihTele, some ihIdx =>
        match posStateFam kE st₀ ihTgt with
        | none => false
        | some stIh =>
          let teleIh := substAuxIhTele st₀ kac₁.ctorNfields kac₁.ctorNrecFields ihTele
          let idxIh := substAuxIhIndices st₀ kac₁.ctorNfields kac₁.ctorNrecFields ihTele.size ihIdx
          pos == kac₁.ctorNfields + r &&
          kPosStateSemEq kI.nlevels stK' stIh &&
          krf.tele.size == ihTele.size &&
          noRecConvTele kE kI kI.nlevels fuel ctxF teleR teleIh &&
          noRecConvTargetIndices fuel kE kI S (ctxF ++ teleR) (.inr k') idxR idxIh
      | _, _, _, _ => false

/-- Check whether every unbacked outgoing edge from every family member `(S k₀).fam t` present in
`S` lands in a state `k'` satisfying `isLower k'`. Shared by both `computeZeroRanks` (peeling) and
`verifyZeroRanks` (rank verification). -/
def statePeelableAt (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (graphInfos : Array (Array (List (Nat × PosFieldInfo))))
    (isLower : Nat → Bool) (k₀ : Nat) : Bool :=
  match S[k₀]? with
  | none => false
  | some st₀ =>
    match kE[st₀.cPos]? with
    | some (.«inductive» kIa₀) =>
      -- Primary family members `(S k₀).fam (.inl s₁)`
      let primFamOk := (List.range kIa₀.ctors.size).all fun s₁ =>
        let stFam : PosState := ⟨st₀.cPos, s₁, st₀.levels, st₀.params⟩
        match findPosStateIdx kI.nlevels true S stFam with
        | none => true
        | some k =>
          match graphInfos[k]?, kIa₀.ctors[s₁]? with
          | some ctorInfos, some cs =>
            ctorInfos.size == cs.size &&
            (List.range cs.size).all fun c =>
              match ctorInfos[c]? with
              | none => false
              | some ordInfos =>
                ordInfos.all fun (_, pfInfo) =>
                  match pfInfo.target with
                  | .inl _ => true
                  | .inr k' => isLower k'
          | _, _ => false
      -- Auxiliary family members `(S k₀).fam (.inr a₁)`
      let auxFamOk := (List.range kIa₀.auxSorts.size).all fun a₁ =>
        match kIa₀.auxSorts[a₁]?, posStateFam kE st₀ (.inr a₁) with
        | some kaux₁, some stFam =>
          kExprArrNoLitProjHead stFam.params &&
          match findPosStateIdx kI.nlevels true S stFam with
          | none => true
          | some k =>
            match graphInfos[k]?, kE[stFam.cPos]? with
            | some ctorInfos, some (.«inductive» kIa₁) =>
              match kIa₁.ctors[stFam.sort]? with
              | none => false
              | some cs₁ =>
                kaux₁.ctors.size == cs₁.size &&
                ctorInfos.size == cs₁.size &&
                (List.range kaux₁.ctors.size).all fun c₁ =>
                  let kauxFam : KAuxSort := ⟨stFam.cPos, stFam.sort, 0, stFam.levels, stFam.params, #[]⟩
                  match kaux₁.ctors[c₁]?, cs₁[c₁]?, ctorInfos[c₁]?, buildAuxFieldTele kE kauxFam c₁ with
                  | some kac₁, some kcA₁, some ordInfos, some auxFieldTele =>
                    let ctxF := kI.params ++ auxFieldTele
                    let nF := kI.params.size + kac₁.ctorNfields + kac₁.ctorNrecFields
                    let ordOk := ordInfos.all fun (fd, pfInfo) =>
                      match pfInfo.target with
                      | .inl _ => true
                      | .inr k' =>
                        isLower k' ||
                        isOrdEdgeBacked fuel kE kI S st₀ kac₁ ctxF nF fd pfInfo k'
                    let recOk := (List.range kcA₁.recursive.size).all fun r =>
                      match kcA₁.recursive[r]? with
                      | none => false
                      | some krf =>
                        match posStateFam kE stFam krf.target with
                        | none => false
                        | some stTgt =>
                          kExprArrNoLitProjHead stTgt.params &&
                          match findPosStateIdx kI.nlevels true S stTgt with
                          | none => false
                          | some k' =>
                            isLower k' ||
                            isRecEdgeBacked fuel kE kI S st₀ stFam kac₁ ctxF kcA₁.ordinary.size r krf k'
                    kac₁.ctorNfields == kcA₁.ordinary.size &&
                    kac₁.ctorNrecFields == kcA₁.recursive.size &&
                    ctxF.size == nF &&
                    ordOk && recOk
                  | _, _, _, _ => false
            | _, _ => false
        | _, _ => false
      primFamOk && auxFamOk
    | _ => false

/-- Untrusted iterative peeling search for a valid `rank : Array Nat` over `S`. -/
def computeZeroRanks (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (graphInfos : Array (Array (List (Nat × PosFieldInfo)))) : Option (Array Nat) :=
  let n := S.length
  let rec loop (round : Nat) (ranks : Array (Option Nat)) : Option (Array Nat) :=
    if ranks.all Option.isSome then
      some (ranks.map (·.getD 0))
    else if round ≥ n then
      none
    else
      let isLower (k' : Nat) : Bool := (ranks[k']?.join).isSome
      let nextRanks := Array.ofFn fun k₀ : Fin n =>
        match ranks[k₀.val]?.join with
        | some r => some r
        | none =>
          if statePeelableAt fuel kE kI S graphInfos isLower k₀.val then some round else none
      if nextRanks == ranks then none
      else loop (round + 1) nextRanks
  termination_by n - round
  loop 0 (Array.replicate n none)

/-- Verified check of `NestedZeroGraph.injective` and `NestedZeroGraph.rank` for a candidate
`ranks : Array Nat`. -/
def verifyZeroRanks (fuel : Nat) (kE : KEnv) (kI : KInductive) (S : List PosState)
    (graphInfos : Array (Array (List (Nat × PosFieldInfo)))) (ranks : Array Nat) : Bool :=
  let n := S.length
  ranks.size == n &&
  graphInfos.size == n &&
  S.all (fun st => kExprArrNoLitProjHead st.params) &&
  (List.range n).all (fun i =>
    (List.range n).all fun j =>
      if i == j then true
      else match S[i]?, S[j]? with
        | some sti, some stj => !kPosStateSemEq kI.nlevels sti stj
        | _, _ => false) &&
  (List.range n).all fun k₀ =>
    let r₀ := ranks[k₀]?.getD 0
    statePeelableAt fuel kE kI S graphInfos (fun k' => ranks[k']?.getD 0 < r₀) k₀

/-- Exhaustion- and decline-aware executable `NoRec` consistency admission check for a genuinely
nested inductive block `kI` over `kE`.

Returns:
- `.ok ()` when `kI` is certified to satisfy `Inductive.NestedSupported₀ E₀ I`
  (via `checkNestedConsistency_sound`, which additionally requires `EnvWF E₀`, `KEnv.Denotes kE E₀`,
  parameter-context formation, header and block denotation, and bounded primary recursive telescopes
  supplied by `checkGeneralInductive_sound`).
- `.error true` when witness search exhausts fuel, hits a `NoRec` decline (raw literals or
  primitive projections), or cannot certify the zero-level rank/IH-child conditions.
- `.error false` on definite structural/positivity/universe-level failure of the witness search. -/
def checkNestedConsistencyRes (fuel : Nat) (kE : KEnv) (kI : KInductive) (_ka : KAccel := {}) : Except Bool Unit :=
  let isPos := kLevelLe kI.nlevels (.succ .zero) kI.level
  let useSemEq := !isPos
  let selfPos := kE.size
  let primOk :=
    (List.range kI.ctors.size).all fun s =>
      if hs : s < kI.ctors.size then
        (List.range kI.ctors[s].size).all fun c =>
          if hc : c < kI.ctors[s].size then
            let kc := kI.ctors[s][c]
            (List.range kc.ordinary.size).all (fun f =>
              if hf : f < kc.ordinary.size then
                kLevelLe kI.nlevels (.imax kc.ordinary[f].level kI.level) kI.level
              else false) &&
            (List.range kc.recursive.size).all (fun r =>
              if hr : r < kc.recursive.size then
                kExprArrNoOcc selfPos kc.recursive[r].indices &&
                (match kc.recursive[r].target with
                 | .inl _ => true
                 | .inr a =>
                   if ha : a < kI.auxSorts.size then
                     kI.auxSorts[a].params.all
                       (kExprSelfUniform selfPos kI.nlevels kI.params.size kI.params.size)
                   else false)
              else false)
          else false
      else false
  if !primOk then .error false
  else
    match discoverPosStates fuel kE kI useSemEq with
    | .error hf => .error hf
    | .ok S =>
      match checkPosGraph fuel kE kI S useSemEq with
      | .error hf => .error hf
      | .ok graphInfos =>
        if isPos then .ok ()
        else if !checkZeroIhChildren fuel kE kI S graphInfos then .error true
        else
          match computeZeroRanks fuel kE kI S graphInfos with
          | none => .error true
          | some ranks =>
            if verifyZeroRanks fuel kE kI S graphInfos ranks then .ok ()
            else .error true

/-- Boolean wrapper around `checkNestedConsistencyRes`. Soundness (`checkNestedConsistency_sound`)
requires the general formation premises (`EnvWF E₀`, `KEnv.Denotes kE E₀`, header/block denotation,
parameter-context formation, and bounded primary recursive telescopes). -/
def checkNestedConsistency (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Bool :=
  (checkNestedConsistencyRes fuel kE kI ka).isOk

/-- Exhaustion-aware shared checker for `def`, `theorem` (`requireProp = true`), and `opaque`.
Returns `.error true` on fuel exhaustion and `.error false` on definite rejection. -/
def checkConstDeclRes (fuel : Nat) (kE : KEnv) (nlevels : Nat) (ty val : KExpr)
    (requireProp : Bool) (ka : KAccel := {}) : Except Bool Unit :=
  let ρ := VEnv.mk (FLevel.params nlevels) List.nil
  match inferM kE ka nlevels fuel VCtx.empty ty ρ Store.empty with
  | .error hf => .error hf
  | .ok (tTy, st1) =>
    match whnfM kE ka nlevels fuel true VCtx.empty tTy st1 with
    | .error hf => .error hf
    | .ok (.sort u, st2) =>
      if !requireProp || kLevelEq nlevels u .zero then
        match evalM kE ka nlevels fuel ty ρ st2 with
        | .error hf => .error hf
        | .ok (vTy, st3) =>
          match inferM kE ka nlevels fuel VCtx.empty val ρ st3 with
          | .error hf => .error hf
          | .ok (tVal, st4) =>
            let (eqOk, st5) := convM kE ka nlevels fuel VCtx.empty tVal vTy st4
            if eqOk then .ok () else .error st5.hitFuel
      else .error false
    | .ok (_, _) => .error false

/-- Shared checker for `def`, `theorem` (`requireProp = true`), and `opaque` declarations. -/
def checkConstDecl (fuel : Nat) (kE : KEnv) (nlevels : Nat) (ty val : KExpr)
    (requireProp : Bool) (ka : KAccel := {}) : Bool :=
  (checkConstDeclRes fuel kE nlevels ty val requireProp ka).isOk

/-- Exhaustion- and decline-aware declaration checker returning `.error true` on fuel exhaustion
or a declined unsupported class (such as a zero-capable nested block failing zero-rank discovery,
or a `NoRec` decline), and `.error false` on definite rejection. -/
def checkDeclRes (fuel : Nat) (kE : KEnv) (d : KDecl) (ka : KAccel := {}) : Except Bool KEnv :=
  match d with
  | .«axiom» nlevels ty =>
    let ρ := VEnv.mk (FLevel.params nlevels) List.nil
    match inferM kE ka nlevels fuel VCtx.empty ty ρ Store.empty with
    | .error hf => .error hf
    | .ok (tTy, st1) =>
      match whnfM kE ka nlevels fuel true VCtx.empty tTy st1 with
      | .ok (.sort _, _) => .ok (kE.push (.«axiom» nlevels ty))
      | .ok (_, _) => .error false
      | .error hf => .error hf
  | .«def» nlevels ty val hintHeight? =>
    match checkConstDeclRes fuel kE nlevels ty val false ka with
    | .ok () => .ok (kE.push (.«def» nlevels ty val (hintHeight?.getD (kExprMaxHeight kE val + 1))))
    | .error hf => .error hf
  | .«theorem» nlevels ty val =>
    match checkConstDeclRes fuel kE nlevels ty val true ka with
    | .ok () => .ok (kE.push (.«theorem» nlevels ty))
    | .error hf => .error hf
  | .«opaque» nlevels ty val =>
    match checkConstDeclRes fuel kE nlevels ty val false ka with
    | .ok () => .ok (kE.push (.«opaque» nlevels ty))
    | .error hf => .error hf
  | .quot eqPos =>
    match kE[eqPos]? with
    | some (.«inductive» kEq) =>
      if KEq.isEq kEq then .ok (kE.push (.quot eqPos)) else .error false
    | _ => .error false
  | .«inductive» kI =>
    if kI.auxSorts.isEmpty then
      match checkOrdinaryInductiveRes fuel kE kI ka with
      | .ok () => .ok (kE.push (.«inductive» kI))
      | .error hf => .error hf
    else
      match checkGeneralInductiveRes fuel kE kI ka with
      | .error hf => .error hf
      | .ok () =>
        match checkNestedConsistencyRes fuel kE kI ka with
        | .ok () => .ok (kE.push (.«inductive» kI))
        | .error hf => .error hf

/-- Check and admit a single declaration `d : KDecl` into `kE : KEnv`, threading one
memoisation `Store` across all checks of that declaration. -/
def checkDecl (fuel : Nat) (kE : KEnv) (d : KDecl) (ka : KAccel := {}) : Option KEnv :=
  (checkDeclRes fuel kE d ka).toOption

theorem checkDeclRes_ok_iff {fuel : Nat} {kE kE' : KEnv} {d : KDecl} {ka : KAccel} :
    checkDeclRes fuel kE d ka = .ok kE' ↔ checkDecl fuel kE d ka = some kE' := by
  unfold checkDecl
  cases checkDeclRes fuel kE d ka <;> simp [Except.toOption]

/-- Check a stream of declarations `ds : List KDecl` starting from `kE`. -/
def checkDecls (fuel : Nat) (kE : KEnv) (ds : List KDecl) (ka : KAccel := {}) : Option KEnv :=
  match ds with
  | List.nil => some kE
  | d :: ds => do
    let kE' ← checkDecl fuel kE d ka
    checkDecls fuel kE' ds ka

end Metalean.Checker.Value
