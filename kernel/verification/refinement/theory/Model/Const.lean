module

public import Model.Reserved
public import SessionTheory.Prefixes

/-!
# Constant declarations, flagged declarations, and `extendAxiom`/`extendDef`/`extendOpaque`

`ConstCheckEv`, `RowsOfSafeConst`, `RowsOfSingleFlagged`,
`RowsOfMutualFlagged`, `extendAxiom`, `extendDef`, `extendOpaque`, and flagged-row preservation.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check
open Leap.SessionTheory (PropProjMotiveOKStable envMap_step decor_map_mapHead sigsPrefix_eq block_map)

/-! ### Constant check evidence and row layouts -/

/-- Typed checking evidence for a safe axiom, definition, theorem, or opaque declaration. -/
structure ConstCheckEv (P : Pred) (sig : Signature) (val : Option Term) (isThm : Bool) : Type where
  hnd  : sig.params.Nodup
  A    : Expr P.ζ sig.params.length 0
  u    : Level sig.params.length
  tyOk : TypedReads P.E .all P.ρ sig.params hnd .nil (fun _ => none) sig.type A (.sort u)
  prop : isThm = true → u = .zero
  valOk : ∀ vTree, val = some vTree →
    ∃ v : Expr P.ζ sig.params.length 0,
      TypedReads P.E .all P.ρ sig.params hnd .nil (fun _ => none) vTree v A

/-- Row layout for a single safe constant declaration. -/
def RowsOfSafeConst (before : List Entry) (sig : Signature) (k : Kind) (rs : List Row) : Prop :=
  let r : Row := ⟨sig.name, sig.params, sig.type, k, false, false⟩
  sig.params.Nodup ∧ FreshName before sig.name ∧ ReservedOK (allRows before) r ∧ rs = ([r])

/-- Row layout for a single flagged declaration. -/
def RowsOfSingleFlagged (before : List Entry) (sig : Signature) (k : Kind)
    (u p : Bool) (rs : List Row) : Prop :=
  let r : Row := ⟨sig.name, sig.params, sig.type, k, u, p⟩
  (u = true ∨ p = true) ∧
  sig.params.Nodup ∧ FreshName before sig.name ∧ ReservedOK (allRows before) r ∧ rs = ([r])

/-- Row layout for a flagged mutual definition block. -/
def RowsOfMutualFlagged (before : List Entry) (defs : List MutualDef) (s : Safety)
    (rs : List Row) : Prop :=
  defs ≠ List.nil ∧ (s = .«unsafe» ∨ s = .«partial») ∧
  (defs.map (·.sig.name)).Nodup ∧
  (∀ m ∈ defs,
    let r : Row := ⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
      s == .«unsafe», s == .«partial»⟩
    m.sig.params.Nodup ∧ FreshName before m.sig.name ∧ ReservedOK (allRows before) r) ∧
  rs = defs.map fun m =>
    ⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
      s == .«unsafe», s == .«partial»⟩

/-! ### Extending `Roles` by one new constant entry -/

/-- Extend `ρ` along `Env.Prefix.step .refl` for a new `.const ck nl` entry bound to `name`. -/
def Roles.snocConst {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl)) (name : Name)
    (_hfresh : ρ.coord name = none) :
    Roles (E.snoc entry) pre.step where
  coord n :=
    if n = name then some (.const ck nl .here)
    else (ρ.coord n).map (RoleCoord.map (.step .refl))
  indDecor := fun η =>
    match η with
    | .there η₀ => (ρ.indDecor η₀).map (IndBlockDecor.map (.step .refl))
  coordInj := by
    intro n₁ n₂ rc h₁ h₂
    by_cases hn₁ : n₁ = name <;> by_cases hn₂ : n₂ = name
    · exact hn₁.trans hn₂.symm
    · simp only [hn₁, ↓reduceIte, Option.some.injEq] at h₁
      simp only [hn₂, ↓reduceIte, Option.map_eq_some_iff] at h₂
      obtain ⟨rc₂, _, hrc₂⟩ := h₂
      have hidx := congrArg RoleCoord.entryIndex (h₁.trans hrc₂.symm)
      rw [roleCoord_entryIndex_map] at hidx
      exact absurd hidx (Nat.ne_of_gt (roleCoord_entryIndex_lt rc₂))
    · simp only [hn₁, ↓reduceIte, Option.map_eq_some_iff] at h₁
      simp only [hn₂, ↓reduceIte, Option.some.injEq] at h₂
      obtain ⟨rc₁, _, hrc₁⟩ := h₁
      have hidx := congrArg RoleCoord.entryIndex (h₂.trans hrc₁.symm)
      rw [roleCoord_entryIndex_map] at hidx
      exact absurd hidx (Nat.ne_of_gt (roleCoord_entryIndex_lt rc₁))
    · simp only [hn₁, hn₂, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨rc₁, hrc₁, rfl⟩ := h₁
      obtain ⟨rc₂, hrc₂, heq⟩ := h₂
      exact ρ.coordInj n₁ n₂ rc₁ hrc₁ (roleCoord_map_step_inj heq.symm ▸ hrc₂)
  seedPriv := by
    intro n rc h
    have hseed : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (Env.Prefix.step pre (entry := entry)).sigs).position =
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position := rfl
    rw [hseed]
    by_cases hn : n = name
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [RoleCoord.entryIndex, Head.position]
      exact Nat.ne_of_gt (head_position_lt (Head.here.map pre.sigs))
    · simp only [hn, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨rc₀, hrc₀, rfl⟩ := h
      rw [roleCoord_entryIndex_map]
      exact ρ.seedPriv n rc₀ hrc₀

theorem Roles.snocConst_extends {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl)) (name : Name)
    (hfresh : ρ.coord name = none) :
    Roles.Extends ρ (ρ.snocConst entry name hfresh) (Env.Prefix.step .refl) where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc₀ hrc₀ := by
    have hne : n ≠ name := by
      intro heq; subst heq; rw [hfresh] at hrc₀; cases hrc₀
    simp only [Roles.snocConst, hne, ↓reduceIte, hrc₀, Option.map_some, Option.some.injEq]
    rfl
  indDecor_mono η d hd := by
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (ρ.indDecor η) = _
    simp [hd]

theorem propProj_snocConst {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl)) (name : Name) (hfresh : ρ.coord name = none)
    (h₀ : PropProjMotiveOKStable E pre ρ.indDecor) :
    PropProjMotiveOKStable (E.snoc entry) pre.step
      (ρ.snocConst entry name hfresh).indDecor := by
  intro ι η dec hdec
  cases η with
  | there η₀ =>
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (ρ.indDecor η₀) = some dec at hdec
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hdec
    intro ζ₂ E₂ hE₂ pre₂ r hM hseed
    have hM' : EnvMap E E₂ (r.comp (Sigs.Prefix.step (sig := .const ck nl) .refl).toHeadRen) :=
      hM.comp (envMap_step E entry)
    have hseed' : (r.comp (Sigs.Prefix.step (sig := .const ck nl) .refl).toHeadRen).apply
        (Head.here.map pre.sigs) = Head.here.map pre₂.sigs := by
      refine Eq.trans ?_ hseed
      exact congrArg r.apply ((head_map_trans _ _ _).trans
        (congrArg (fun p => Head.map p Head.here) (sigsPrefix_eq _ _)))
    have h0 := h₀ η₀ d₀ hd₀ hE₂ pre₂ _ hM' hseed'
    have hmap := decor_map_mapHead (E₂ := E₂) (Env.Prefix.step (E₁ := E) (entry := entry) .refl) r d₀
    exact hmap.symm ▸ h0

/-! ### Structural extension definitions for safe constants (`extendAxiom`, `extendDef`, `extendOpaque`) -/

theorem fresh_of_rowsOfSafeConst (P : Pred) {before : List Entry}
    (hP : P.rows = logical before) {sig : Signature} {k : Kind} {rs : List Row}
    (hrows : RowsOfSafeConst before sig k rs) :
    P.ρ.coord sig.name = none := by
  have hnotMem : sig.name ∉ P.rows.map (·.name) := by
    rw [hP]; exact hrows.2.1.not_mem_logical
  cases h : P.ρ.coord sig.name with
  | none => rfl
  | some rc => exact absurd ((P.denotes.dom sig.name).mp ⟨rc, h⟩) hnotMem

/-- Structural `Pred` extension helper for a single safe constant declaration. -/
noncomputable def extendConstAux (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {ck : ConstKind} {k : Kind} {rs : List Row}
    (hrows : RowsOfSafeConst before sig k rs)
    (entry : Metalean.Entry P.ζ (.const ck sig.params.length))
    (hentWF : EntryWF P.E entry)
    (hckAx : ∀ ℓ (η : Head (P.ζ.snoc (.const ck sig.params.length)) (.const .axiom ℓ)),
      (∃ η₀ : Head P.ζ (.const .axiom ℓ), η = .there η₀) ∨
      (k = Kind.axiom ∧ ∃ _hck : ck = .axiom, ∃ _hnl : sig.params.length = ℓ,
        RoleCoord.const .axiom ℓ η = RoleCoord.const ck sig.params.length .here))
    (haxRead : ∀ (hck : ck = .axiom),
      ∃ hnd : sig.params.Nodup,
        Reads P.E .all P.ρ sig.params hnd .nil (fun _ => none) sig.type (hck ▸ entry).constType)
    (hkConst : k = Kind.axiom ∨ (∃ v h, k = .definition v h) ∨ k = Kind.opaque)
    (hnewRow :
      ∀ hfresh : P.ρ.coord sig.name = none,
        RowReadsT (P.E.snoc entry) (P.ρ.snocConst entry sig.name hfresh)
          ⟨sig.name, sig.params, sig.type, k, false, false⟩) :
    Pred where
  ζ := P.ζ.snoc (.const ck sig.params.length)
  E := P.E.snoc entry
  pre := P.pre.step
  wf := EnvWF.snoc P.wf hentWF
  rows := P.rows ++ rs
  ρ := P.ρ.snocConst entry sig.name (fresh_of_rowsOfSafeConst P hP hrows)
  denotes := by
    let r : Row := ⟨sig.name, sig.params, sig.type, k, false, false⟩
    have hfresh : P.ρ.coord sig.name = none := fresh_of_rowsOfSafeConst P hP hrows
    obtain ⟨_, hfreshName, hresOK, hrs⟩ := hrows
    subst hrs
    have hnotMem : sig.name ∉ P.rows.map (·.name) := by
      rw [hP]; exact hfreshName.not_mem_logical
    let ρ' := P.ρ.snocConst entry sig.name hfresh
    have hext : Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) :=
      P.ρ.snocConst_extends entry sig.name hfresh
    have hnotRes := ReservedOK.const_not_reserved_ind_or_quot hresOK hkConst
    change RowsDenote (P.E.snoc entry) ρ' (P.rows ++ ([r]))
    exact {
      nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨P.denotes.nodup, List.nodup_singleton _, fun n hn m hm heq => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
        rw [heq, hm] at hn; exact hnotMem hn
      safe := by
        intro r' hr'
        rcases List.mem_append.mp hr' with h1 | h2
        · exact P.denotes.safe r' h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨rfl, rfl⟩
      dom := by
        intro n
        rw [List.map_append, List.mem_append]
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        by_cases hn : n = sig.name
        · subst hn
          exact ⟨fun _ => .inr rfl, fun _ => ⟨.const ck sig.params.length .here, by simp [ρ', Roles.snocConst]⟩⟩
        · constructor
          · rintro ⟨rc, hrc⟩
            simp only [ρ', Roles.snocConst, hn, ↓reduceIte, Option.map_eq_some_iff] at hrc
            obtain ⟨rc₀, hrc₀, _⟩ := hrc
            exact .inl ((P.denotes.dom n).mp ⟨rc₀, hrc₀⟩)
          · rintro (h1 | h2)
            · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom n).mpr h1
              exact ⟨rc₀.map (.step .refl), hext.coord_mono n rc₀ hrc₀⟩
            · exact absurd h2 hn
      bound := by
        intro sig' η
        cases η with
        | here => exact ⟨sig.name, by simp [ρ', Roles.snocConst]⟩
        | there η₀ =>
          cases sig' with
          | const ck' nl' =>
            obtain ⟨n, hn⟩ := P.denotes.bound (.const ck' nl') η₀
            exact ⟨n, hext.coord_mono n _ hn⟩
          | «inductive» ι =>
            have h0 := P.denotes.bound (.inductive ι) η₀
            simp only [RolesBound] at h0 ⊢
            have hpos : (Head.there η₀ : Head (P.ζ.snoc (.const ck sig.params.length)) (.inductive ι)).position =
                η₀.position := rfl
            have hseedPos : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
                (Env.Prefix.step P.pre (entry := entry)).sigs).position =
                ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position := rfl
            rw [hpos, hseedPos]
            split at h0 <;> rename_i hs
            · simp only [hs, ↓reduceIte, ρ', Roles.snocConst]
              change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (P.ρ.indDecor η₀) = none
              simp [h0]
            · simp only [hs, ↓reduceIte]
              obtain ⟨⟨d, hd⟩, hinds, hctors, hrecrs⟩ := h0
              refine ⟨⟨d.map (.step .refl), hext.indDecor_mono η₀ d hd⟩,
                fun s => let ⟨n, hn⟩ := hinds s; ⟨n, hext.coord_mono n _ hn⟩,
                fun s c => let ⟨n, hn⟩ := hctors s c; ⟨n, hext.coord_mono n _ hn⟩,
                fun s => let ⟨n, hn⟩ := hrecrs s; ⟨n, hext.coord_mono n _ hn⟩⟩
          | quot =>
            obtain ⟨n, hn⟩ := P.denotes.bound .quot η₀
            exact ⟨n, hext.coord_mono n _ hn⟩
      reads := by
        intro r' hr'
        rcases List.mem_append.mp hr' with h1 | h2
        · refine rowReadsT_lift hext ?_ (P.denotes.reads r' h1)
          intro ι η dec₁ hdec₁
          change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (P.ρ.indDecor η) = some dec₁ at hdec₁
          obtain ⟨dec₀, hdec₀, rfl⟩ := Option.map_eq_some_iff.mp hdec₁
          exact ⟨dec₀, hdec₀, rfl⟩
        · simp only [List.mem_singleton] at h2; subst h2; exact hnewRow hfresh
      ctorKind := by
        intro r' hr' ι η s c hco
        rcases List.mem_append.mp hr' with h1 | h2
        · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
          simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
          obtain ⟨rc₀, hrc₀, hmap⟩ := hco
          cases rc₀ <;> simp [RoleCoord.map] at hmap
          rename_i ι₀ η₀ s₀ c₀
          obtain ⟨rfl, hη, hs, hc⟩ := hmap
          cases hη; cases hs; cases hc
          exact P.denotes.ctorKind r' h1 η₀ s₀ c₀ hrc₀
        · simp only [List.mem_singleton] at h2; subst h2
          simp [ρ', Roles.snocConst, r] at hco
      quotName := by
        intro r' hr' η
        rcases List.mem_append.mp hr' with h1 | h2
        · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
          cases η with | there η₀ =>
          have hq := P.denotes.quotName r' h1 η₀
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
            (simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at h;
             obtain ⟨rc₀, hrc₀, hmap⟩ := h;
             cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap;
             subst hmap)
          · exact hq.1 hrc₀
          · obtain ⟨fam, eqName, hk, hfam⟩ := hq.2.1 hrc₀
            exact ⟨fam, eqName, hk, hext.coord_mono fam _ hfam⟩
          · obtain ⟨fam, eqName, hk, hfam⟩ := hq.2.2.1 hrc₀
            exact ⟨fam, eqName, hk, hext.coord_mono fam _ hfam⟩
          · obtain ⟨fam, eqName, hk, hfam⟩ := hq.2.2.2 hrc₀
            exact ⟨fam, eqName, hk, hext.coord_mono fam _ hfam⟩
        · simp only [List.mem_singleton] at h2; subst h2
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
            simp [ρ', Roles.snocConst, r] at h
      quotOne := by
        intro r₁ hr₁ r₂ hr₂ qk fam eq₁ eq₂ hk₁ hk₂
        rcases List.mem_append.mp hr₁ with h1 | h1
        · rcases List.mem_append.mp hr₂ with h2 | h2
          · exact P.denotes.quotOne r₁ h1 r₂ h2 qk fam eq₁ eq₂ hk₁ hk₂
          · simp only [List.mem_singleton] at h2; subst h2
            rcases hkConst with h | ⟨_, _, h⟩ | h <;> simp [r, h] at hk₂
        · simp only [List.mem_singleton] at h1; subst h1
          rcases hkConst with h | ⟨_, _, h⟩ | h <;> simp [r, h] at hk₁
      quotEq := by
        intro r' hr' fam eqName ηQ hk' hcoQ
        rcases List.mem_append.mp hr' with h1 | h1
        · cases ηQ with | there ηQ₀ =>
          have hneQ : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
          simp only [ρ', Roles.snocConst, hneQ, ↓reduceIte, Option.map_eq_some_iff] at hcoQ
          obtain ⟨rcQ₀, hrcQ₀, hmapQ⟩ := hcoQ
          cases rcQ₀ <;> simp [RoleCoord.map, Head.map] at hmapQ
          subst hmapQ
          have hcoEq₀ := P.denotes.quotEq r' h1 fam eqName _ hk' hrcQ₀
          have hcoEq₁ := hext.coord_mono eqName _ hcoEq₀
          simp only [Env.get]
          cases hget : P.E.get _ with
          | quot η' =>
            simp only [hget, Metalean.Entry.eqHead] at hcoEq₁
            simpa [RoleCoord.map, Env.Prefix.sigs, Metalean.Entry.map, Metalean.Entry.eqHead, Head.map] using hcoEq₁
        · simp only [List.mem_singleton] at h1; subst h1
          rcases hkConst with h | ⟨_, _, h⟩ | h <;> simp [r, h] at hk'
      canonicalEq := by
        intro eqName hcan
        obtain ⟨rEq, rRefl, hrEq, hrRefl, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
          hlenRefl, hkRefl, htyEq, htyRefl⟩ := hcan
        have hrEq₀ : rEq ∈ P.rows := by
          rcases List.mem_append.mp hrEq with h | h
          · exact h
          · simp only [List.mem_singleton] at h; subst h
            rcases hkConst with hk | ⟨_, _, hk⟩ | hk <;> simp [r, hk] at hkEq
        have hrRefl₀ : rRefl ∈ P.rows := by
          rcases List.mem_append.mp hrRefl with h | h
          · exact h
          · simp only [List.mem_singleton] at h; subst h
            rcases hkConst with hk | ⟨_, _, hk⟩ | hk <;> simp [r, hk] at hkRefl
        obtain ⟨ηEq, hcoEq, hblk⟩ := P.denotes.canonicalEq eqName
          ⟨rEq, rRefl, hrEq₀, hrRefl₀, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
            hlenRefl, hkRefl, htyEq, htyRefl⟩
        refine ⟨ηEq.map (.step .refl), hext.coord_mono eqName _ hcoEq, ?_⟩
        have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl) ηEq
        simpa [Env.Prefix.sigs, hblk, Eq.block_map] using hbm
      reserved := {
        nat := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨natT, zeroT, succT, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat h1
            exact ⟨natT.map (.step .refl), zeroT.map (.step .refl), succT.map (.step .refl),
              Roles.head_map hext hN, Roles.head_map hext hZ, Roles.head_map hext hS,
              by simpa [Env.Prefix.sigs] using hZt.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl),
              by simpa [Env.Prefix.sigs, Expr.map_wk] using hSt.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl)⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotRes.2.2.2.2.1
        zero := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨t, ht⟩ := P.denotes.reserved.zero h1
            exact ⟨t.map (.step .refl), Roles.head_map hext ht⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotRes.2.2.2.2.2.1
        succ := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨t, ht⟩ := P.denotes.reserved.succ h1
            exact ⟨t.map (.step .refl), Roles.head_map hext ht⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotRes.2.2.2.2.2.2.1
        bool := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨bT, bt, bf, hB, hT, hF, hTt, hFt⟩ := P.denotes.reserved.bool h1
            exact ⟨bT.map (.step .refl), bt.map (.step .refl), bf.map (.step .refl),
              Roles.head_map hext hB, Roles.head_map hext hT, Roles.head_map hext hF,
              by simpa [Env.Prefix.sigs] using hTt.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl),
              by simpa [Env.Prefix.sigs] using hFt.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl)⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotRes.2.2.2.2.2.2.2.1
        eq := fun rc hco => by
          have hne : (`Eq : Name) ≠ sig.name := hnotRes.2.2.2.2.2.2.2.2.2.2.1.symm
          simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
          obtain ⟨rc₀, hrc₀, rfl⟩ := hco
          obtain ⟨ηEq, rfl, hblk⟩ := P.denotes.reserved.eq rc₀ hrc₀
          refine ⟨ηEq.map (.step .refl), rfl, ?_⟩
          have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl) ηEq
          simpa [Env.Prefix.sigs, hblk, Eq.block_map] using hbm
        iff := fun rc hco => by
          have hne : (`Iff : Name) ≠ sig.name := hnotRes.2.2.2.2.2.2.2.2.2.2.2.1.symm
          simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
          obtain ⟨rc₀, hrc₀, rfl⟩ := hco
          obtain ⟨ηIff, rfl, hblk⟩ := P.denotes.reserved.iff rc₀ hrc₀
          refine ⟨ηIff.map (.step .refl), rfl, ?_⟩
          have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl) ηIff
          simpa [Env.Prefix.sigs, hblk, Iff.block_map] using hbm
        nonempty := fun rc hco => by
          have hne : (`Nonempty : Name) ≠ sig.name := hnotRes.2.2.2.2.2.2.2.2.2.2.2.2.symm
          simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
          obtain ⟨rc₀, hrc₀, rfl⟩ := hco
          obtain ⟨ηNe, rfl, hblk⟩ := P.denotes.reserved.nonempty rc₀ hrc₀
          refine ⟨ηNe.map (.step .refl), rfl, ?_⟩
          have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl) ηNe
          simpa [Env.Prefix.sigs, hblk, Nonempty.block_map] using hbm
        quot := fun rc hco => by
          have hne : (`Quot : Name) ≠ sig.name := hnotRes.1.symm
          simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
          obtain ⟨rc₀, hrc₀, rfl⟩ := hco
          obtain ⟨ηQ, rfl⟩ := P.denotes.reserved.quot rc₀ hrc₀
          exact ⟨ηQ.map (.step .refl), rfl⟩
        quotMk := fun rc hco => by
          have hne : (`Quot.mk : Name) ≠ sig.name := hnotRes.2.1.symm
          simp only [ρ', Roles.snocConst, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
          obtain ⟨rc₀, hrc₀, rfl⟩ := hco
          obtain ⟨ηQ, rfl, hq⟩ := P.denotes.reserved.quotMk rc₀ hrc₀
          exact ⟨ηQ.map (.step .refl), rfl, hext.coord_mono `Quot _ hq⟩
      }
      propProj := propProj_snocConst P.ρ entry sig.name hfresh P.denotes.propProj
      axioms := by
        intro ℓ η
        rcases hckAx ℓ η with ⟨η₀, rfl⟩ | ⟨hkax, rfl, rfl, heq⟩
        · obtain ⟨r₀, hr₀, hk₀, hco₀, hnd₀, hlen₀, hread₀⟩ := P.denotes.axioms η₀
          refine ⟨r₀, List.mem_append_left _ hr₀, hk₀, hext.coord_mono r₀.name _ hco₀,
            hnd₀, hlen₀, ?_⟩
          have hcast : ∀ {n : Nat} (hn : n = ℓ) (e : Expr P.ζ ℓ 0),
              (hn.symm ▸ e.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl).sigs : Expr (P.ζ.snoc _) n 0) =
              (hn.symm ▸ e : Expr P.ζ n 0).map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl).sigs := by
            intro n hn e; subst hn; rfl
          have hget : ((P.E.snoc entry).get (.there η₀)).constType =
              (P.E.get η₀).constType.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl).sigs := by
            cases hg : P.E.get η₀ with
            | «axiom» ty => simp [Env.get, hg, Metalean.Entry.map, Metalean.Entry.constType, Env.Prefix.sigs]
          rw [hget, hcast hlen₀]
          exact Reads.map hext hread₀
        · obtain ⟨hndAx, hreadAx⟩ := haxRead rfl
          have hη : η = .here := by cases heq; rfl
          subst hη
          refine ⟨r, List.mem_append_right _ (List.mem_singleton_self _), hkax, ?_, hndAx, rfl, ?_⟩
          · simp only [ρ', Roles.snocConst, r, ↓reduceIte]
          · have hget : ((P.E.snoc entry).get .here).constType =
                entry.constType.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl).sigs := by
              cases entry with
              | «axiom» ty => rfl
            rw [hget]
            exact Reads.map hext hreadAx
    }
  supported := P.supported.step (by cases entry <;> exact True.intro)

/-- Helper: build `RowReadsT` for a newly added `.axiom` row. -/
theorem rowReadsT_new_axiom (P : Pred) {sig : Signature} {hfresh : P.ρ.coord sig.name = none}
    (ev : ConstCheckEv P sig none false) :
    let entry : Metalean.Entry P.ζ (.const .axiom sig.params.length) := .axiom ev.A
    RowReadsT (P.E.snoc entry) (P.ρ.snocConst entry sig.name hfresh)
      ⟨sig.name, sig.params, sig.type, .axiom, false, false⟩ := by
  intro entry
  have hext := P.ρ.snocConst_extends entry sig.name hfresh
  have hty₀ : P.E[.nil] ⊢ ev.A : .sort ev.u := ev.tyOk.typing_nil
  have hty₁ : (P.E.snoc entry)[.nil] ⊢ ev.A.map (.step .refl) : .sort ev.u := by
    have h := hty₀.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl)
    simpa [Env.Prefix.sigs] using h
  refine ⟨.const .axiom sig.params.length .here, ev.hnd, ev.A.map (.step .refl), ev.u,
    by simp [Roles.snocConst],
    Reads.map hext ev.tyOk.1,
    ProjTeleOK.map hext ev.tyOk.1.projTeleOK,
    hty₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param sig.params.length → Level ℓ := fun i => ls[i.val]'(by rw [hlen]; exact i.isLt)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [Roles.denote, listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun hty₁
      simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using
        (Defeq.constDF (E := P.E.snoc entry) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := ev.u{lsFun})
          (by simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using hinst))
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk

/-- Helper: build `RowReadsT` for a newly added `.opaque` (or `.theorem`) row. -/
theorem rowReadsT_new_opaque (P : Pred) {sig : Signature} {vTree : Term} {isThm : Bool}
    {hfresh : P.ρ.coord sig.name = none}
    (ev : ConstCheckEv P sig (some vTree) isThm) :
    let entry : Metalean.Entry P.ζ (.const .opaque sig.params.length) := .opaque ev.A
    RowReadsT (P.E.snoc entry) (P.ρ.snocConst entry sig.name hfresh)
      ⟨sig.name, sig.params, sig.type, .opaque, false, false⟩ := by
  intro entry
  have hext := P.ρ.snocConst_extends entry sig.name hfresh
  have hty₀ : P.E[.nil] ⊢ ev.A : .sort ev.u := ev.tyOk.typing_nil
  have hty₁ : (P.E.snoc entry)[.nil] ⊢ ev.A.map (.step .refl) : .sort ev.u := by
    have h := hty₀.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl)
    simpa [Env.Prefix.sigs] using h
  refine ⟨.const .opaque sig.params.length .here, ev.hnd, ev.A.map (.step .refl), ev.u,
    by simp [Roles.snocConst],
    Reads.map hext ev.tyOk.1,
    ProjTeleOK.map hext ev.tyOk.1.projTeleOK,
    hty₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param sig.params.length → Level ℓ := fun i => ls[i.val]'(by rw [hlen]; exact i.isLt)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [Roles.denote, listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun hty₁
      simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using
        (Defeq.constDF (E := P.E.snoc entry) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := ev.u{lsFun})
          (by simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using hinst))
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk

/-- Helper: build `RowReadsT` for a newly added `.definition` row. -/
theorem rowReadsT_new_def (P : Pred) {sig : Signature} {vTree : Term} {hints : Hints}
    {hfresh : P.ρ.coord sig.name = none}
    (ev : ConstCheckEv P sig (some vTree) false)
    {v : Expr P.ζ sig.params.length 0}
    (hv : TypedReads P.E .all P.ρ sig.params ev.hnd .nil (fun _ => none) vTree v ev.A) :
    let entry : Metalean.Entry P.ζ (.const .def sig.params.length) := .def ev.A v
    RowReadsT (P.E.snoc entry) (P.ρ.snocConst entry sig.name hfresh)
      ⟨sig.name, sig.params, sig.type, .definition vTree hints, false, false⟩ := by
  intro entry
  have hext := P.ρ.snocConst_extends entry sig.name hfresh
  have hty₀ : P.E[.nil] ⊢ ev.A : .sort ev.u := ev.tyOk.typing_nil
  have hty₁ : (P.E.snoc entry)[.nil] ⊢ ev.A.map (.step .refl) : .sort ev.u := by
    have h := hty₀.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl)
    simpa [Env.Prefix.sigs] using h
  have hv₀ : P.E[.nil] ⊢ v : ev.A := hv.typing_nil
  have hv₁ : (P.E.snoc entry)[.nil] ⊢ v.map (.step .refl) : ev.A.map (.step .refl) := by
    have h := hv₀.map (Env.Prefix.step (E₁ := P.E) (entry := entry) .refl)
    simpa [Env.Prefix.sigs] using h
  refine ⟨.const .def sig.params.length .here, ev.hnd, ev.A.map (.step .refl), ev.u,
    by simp [Roles.snocConst],
    Reads.map hext ev.tyOk.1,
    ProjTeleOK.map hext ev.tyOk.1.projTeleOK,
    hty₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param sig.params.length → Level ℓ := fun i => ls[i.val]'(by rw [hlen]; exact i.isLt)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [Roles.denote, listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun hty₁
      simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using
        (Defeq.constDF (E := P.E.snoc entry) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := ev.u{lsFun})
          (by simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using hinst))
  · intro val' hints' hk _ _
    cases hk
    refine ⟨v.map (.step .refl), Reads.map hext hv.1, ProjTeleOK.map hext hv.1.projTeleOK, hv₁, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    let lsFun : Param sig.params.length → Level ℓ := fun i => ls[i.val]'(by rw [hlen]; exact i.isLt)
    intro hdt
    simp only [Roles.denote, listToFinFun, hlen, ↓reduceDIte, Option.map_some,
      Option.some.injEq] at hdt
    subst hdt
    have hinstTy := Defeq.instLevel lsFun hty₁
    have hinstV := Defeq.instLevel lsFun hv₁
    simpa [Metalean.Entry.constType, Metalean.Entry.defValue, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using
      (Defeq.delta (E := P.E.snoc entry) (Γ := .nil) (η := .here)
        (ls := lsFun) (u := ev.u{lsFun})
        (by simpa [Metalean.Entry.constType, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using hinstTy)
        (by simpa [Metalean.Entry.constType, Metalean.Entry.defValue, Metalean.Entry.map, Env.get, Expr.wkClosed, entry] using hinstV))
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ hk; cases hk

/-- Structural predecessor extension for safe axioms. -/
noncomputable def extendAxiom (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .axiom rs)
    (ev : ConstCheckEv P sig none false) : Pred :=
  extendConstAux P hP hrows (.axiom ev.A)
    (EntryWF.axiom ⟨ev.u, ev.tyOk.typing_nil⟩)
    (fun _ η => by
      cases η with
      | here => exact .inr ⟨rfl, rfl, rfl, rfl⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩)
    (fun _ => ⟨ev.hnd, ev.tyOk.1⟩)
    (.inl rfl)
    (fun _ => rowReadsT_new_axiom P ev)

theorem extendAxiom_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .axiom rs) (ev : ConstCheckEv P sig none false) :
    (extendAxiom P hP hrows ev).ζ = P.ζ.snoc (.const .axiom sig.params.length) := rfl

theorem extendAxiom_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .axiom rs) (ev : ConstCheckEv P sig none false) :
    (extendAxiom P hP hrows ev).E = P.E.snoc (.axiom ev.A) := rfl

theorem extendAxiom_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .axiom rs) (ev : ConstCheckEv P sig none false) :
    (extendAxiom P hP hrows ev).pre = P.pre.step := rfl

theorem extendAxiom_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .axiom rs) (ev : ConstCheckEv P sig none false) :
    (extendAxiom P hP hrows ev).ρ =
      P.ρ.snocConst (.axiom ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows) := rfl

theorem extendAxiom_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .axiom rs) (ev : ConstCheckEv P sig none false) :
    (extendAxiom P hP hrows ev).rows = P.rows ++ rs := rfl

/-- Structural predecessor extension for safe definitions. -/
noncomputable def extendDef (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {hints : Hints} {rs : List Row}
    (hrows : RowsOfSafeConst before sig (.definition vTree hints) rs)
    (ev : ConstCheckEv P sig (some vTree) false) : Pred :=
  let v := Classical.choose (ev.valOk vTree rfl)
  let hv := Classical.choose_spec (ev.valOk vTree rfl)
  extendConstAux P hP hrows (.def ev.A v)
    (EntryWF.def ⟨ev.u, ev.tyOk.typing_nil⟩ hv.typing_nil)
    (fun _ η => by cases η with | there η₀ => exact .inl ⟨η₀, rfl⟩)
    (fun h => by cases h)
    (.inr (.inl ⟨vTree, hints, rfl⟩))
    (fun _ => rowReadsT_new_def P ev hv)

theorem extendDef_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {hints : Hints} {rs : List Row}
    (hrows : RowsOfSafeConst before sig (.definition vTree hints) rs)
    (ev : ConstCheckEv P sig (some vTree) false) :
    (extendDef P hP hrows ev).ζ = P.ζ.snoc (.const .def sig.params.length) := rfl

theorem extendDef_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {hints : Hints} {rs : List Row}
    (hrows : RowsOfSafeConst before sig (.definition vTree hints) rs)
    (ev : ConstCheckEv P sig (some vTree) false) :
    (extendDef P hP hrows ev).E = P.E.snoc (.def ev.A (Classical.choose (ev.valOk vTree rfl))) := rfl

theorem extendDef_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {hints : Hints} {rs : List Row}
    (hrows : RowsOfSafeConst before sig (.definition vTree hints) rs)
    (ev : ConstCheckEv P sig (some vTree) false) :
    (extendDef P hP hrows ev).pre = P.pre.step := rfl

theorem extendDef_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {hints : Hints} {rs : List Row}
    (hrows : RowsOfSafeConst before sig (.definition vTree hints) rs)
    (ev : ConstCheckEv P sig (some vTree) false) :
    (extendDef P hP hrows ev).ρ =
      P.ρ.snocConst (.def ev.A (Classical.choose (ev.valOk vTree rfl))) sig.name
        (fresh_of_rowsOfSafeConst P hP hrows) := rfl

theorem extendDef_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {hints : Hints} {rs : List Row}
    (hrows : RowsOfSafeConst before sig (.definition vTree hints) rs)
    (ev : ConstCheckEv P sig (some vTree) false) :
    (extendDef P hP hrows ev).rows = P.rows ++ rs := rfl

/-- Structural predecessor extension for safe theorems and safe opaque constants. -/
noncomputable def extendOpaque (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {isThm : Bool} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .opaque rs)
    (ev : ConstCheckEv P sig (some vTree) isThm) : Pred :=
  extendConstAux P hP hrows (.opaque ev.A)
    (by
      obtain ⟨v, hv⟩ := ev.valOk vTree rfl
      exact EntryWF.opaque hv.typing_nil ⟨ev.u, ev.tyOk.typing_nil⟩)
    (fun _ η => by cases η with | there η₀ => exact .inl ⟨η₀, rfl⟩)
    (fun h => by cases h)
    (.inr (.inr rfl))
    (fun _ => rowReadsT_new_opaque P ev)

theorem extendOpaque_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {isThm : Bool} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .opaque rs)
    (ev : ConstCheckEv P sig (some vTree) isThm) :
    (extendOpaque P hP hrows ev).ζ = P.ζ.snoc (.const .opaque sig.params.length) := rfl

theorem extendOpaque_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {isThm : Bool} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .opaque rs)
    (ev : ConstCheckEv P sig (some vTree) isThm) :
    (extendOpaque P hP hrows ev).E = P.E.snoc (.opaque ev.A) := rfl

theorem extendOpaque_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {isThm : Bool} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .opaque rs)
    (ev : ConstCheckEv P sig (some vTree) isThm) :
    (extendOpaque P hP hrows ev).pre = P.pre.step := rfl

theorem extendOpaque_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {isThm : Bool} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .opaque rs)
    (ev : ConstCheckEv P sig (some vTree) isThm) :
    (extendOpaque P hP hrows ev).ρ =
      P.ρ.snocConst (.opaque ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows) := rfl

theorem extendOpaque_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {vTree : Term} {isThm : Bool} {rs : List Row}
    (hrows : RowsOfSafeConst before sig .opaque rs)
    (ev : ConstCheckEv P sig (some vTree) isThm) :
    (extendOpaque P hP hrows ev).rows = P.rows ++ rs := rfl

/-- Flagged single declarations contribute no logical rows. -/
theorem logical_single_flagged {before : List Entry} {d : Decl} {sig : Signature} {k : Kind}
    {u p : Bool} {rs : List Row} {sp : List Name}
    (hrows : RowsOfSingleFlagged before sig k u p rs) :
    logical ([⟨d, rs, true, sp⟩]) = List.nil := by
  obtain ⟨hflag, _, _, _, rfl⟩ := hrows
  rcases hflag with rfl | rfl <;> simp [logical]

/-- Flagged mutual definition blocks contribute no logical rows. -/
theorem logical_mutual_flagged {before : List Entry} {d : Decl} {defs : List MutualDef}
    {s : Safety} {rs : List Row} {sp : List Name}
    (hrows : RowsOfMutualFlagged before defs s rs) :
    logical ([⟨d, rs, true, sp⟩]) = List.nil := by
  obtain ⟨_, hs, _, _, rfl⟩ := hrows
  simp only [logical, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filter_eq_nil_iff, List.mem_map]
  rintro r ⟨m, _, rfl⟩
  rcases hs with rfl | rfl <;> simp

end Model
