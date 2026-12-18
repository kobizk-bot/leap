module

public import Model.Const
public import SessionTheory.QuotSig
public import SessionTheory.ArmQuot

/-!
# Quotient declarations and `extendQuot`

Family form: `quotName`, `quotArity`, `canonicalQuotTypeAt`, `RowsOfQuot`,
canonical signature readings, and `extendQuot`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check
open Leap.SessionTheory (PropProjMotiveOKStable envMap_step decor_map_mapHead sigsPrefix_eq
  block_map quotTypeA quotTypeA_typed quotTySpec quotHeadSpec_type quotMkA quotMkSpec
  quotHeadSpec_mk quotMk_converts quotIndA quotInd_converts quotLiftA quotLift_converts quotHeadTy)

/-! ### Quotient names, arities, canonical signatures, and row layout -/

def quotName : QuotKind → Name
  | .type => `Quot
  | .ctor => `Quot.mk
  | .lift => `Quot.lift
  | .ind => `Quot.ind

def quotArity : QuotKind → Nat
  | .lift => 2
  | _ => 1

/-- Canonical type tree for a quotient member of kind `qk` in family `(fam, mkName, eqName)`. -/
def canonicalQuotTypeAt (qk : QuotKind) (fam mkName eqName : Name) (ps : List Name) : Term :=
  let relTerm : Term := .pi (.bound 0) (.pi (.bound 1) (.sort .zero))
  match qk, ps with
  | .type, [u] =>
      .pi (.sort (.param u)) (.pi relTerm (.sort (.param u)))
  | .ctor, [u] =>
      .pi (.sort (.param u))
        (.pi relTerm
          (.pi (.bound 1)
            (.app (.app (.const fam ([.param u])) (.bound 2)) (.bound 1))))
  | .lift, [u, v] =>
      .pi (.sort (.param u))
        (.pi relTerm
          (.pi (.sort (.param v))
            (.pi (.pi (.bound 2) (.bound 1))
              (.pi
                (.pi (.bound 3)
                  (.pi (.bound 4)
                    (.pi (.app (.app (.bound 4) (.bound 1)) (.bound 0))
                      (.app
                        (.app
                          (.app (.const eqName ([.param v])) (.bound 4))
                          (.app (.bound 3) (.bound 2)))
                        (.app (.bound 3) (.bound 1))))))
                (.pi (.app (.app (.const fam ([.param u])) (.bound 4)) (.bound 3))
                  (.bound 3))))))
  | .ind, [u] =>
      .pi (.sort (.param u))
        (.pi relTerm
          (.pi (.pi (.app (.app (.const fam ([.param u])) (.bound 1)) (.bound 0)) (.sort .zero))
            (.pi
              (.pi (.bound 2)
                (.app (.bound 1)
                  (.app (.app (.app (.const mkName ([.param u])) (.bound 3)) (.bound 2)) (.bound 0))))
              (.pi (.app (.app (.const fam ([.param u])) (.bound 3)) (.bound 2))
                (.app (.bound 2) (.bound 0))))))
  | _, _ => .sort .zero

/-- Row layout for a quotient declaration (family form). -/
def RowsOfQuot (before : List Entry) (sig : Signature) (qk : QuotKind) (rs : List Row) : Prop :=
  ∃ (fam mkName eqName : Name),
    let r : Row := ⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩
    sig.params.length = quotArity qk ∧
    sig.params.Nodup ∧
    FreshName before sig.name ∧
    ReservedOK (allRows before) r ∧
    HasCanonicalEqAt eqName (logical before) ∧
    ((sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = quotName qk ∧ fam = `Quot ∧ eqName = `Eq) ∧
    (qk = .type → fam = sig.name) ∧
    (qk ≠ .type →
      (∃ rQ ∈ logical before, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
      ¬ ∃ r' ∈ logical before, ∃ eq', r'.kind = .quotient qk fam eq') ∧
    (qk = .ind →
      ∃ rMk ∈ logical before, rMk.name = mkName ∧ rMk.kind = .quotient .ctor fam eqName) ∧
    sig.type = canonicalQuotTypeAt qk fam mkName eqName sig.params ∧
    rs = ([r])

/-! ### Extending `Roles` for a `.quot` type entry or a quotient member -/

/-- Extend `ρ` along `Env.Prefix.step .refl` for a new `.quot ηEq` entry bound to `name`. -/
def Roles.snocQuotTy {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (ηEq : Head ζ (.inductive Eq.sig)) (name : Name)
    (_hfresh : ρ.coord name = none) :
    Roles (E.snoc (.quot ηEq)) pre.step where
  coord n :=
    if n = name then some (.quotTy .here)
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
        (Env.Prefix.step pre (entry := .quot ηEq)).sigs).position =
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

theorem Roles.snocQuotTy_extends {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (ηEq : Head ζ (.inductive Eq.sig)) (name : Name)
    (hfresh : ρ.coord name = none) :
    Roles.Extends ρ (ρ.snocQuotTy ηEq name hfresh) (Env.Prefix.step .refl) where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc₀ hrc₀ := by
    have hne : n ≠ name := by
      intro heq; subst heq; rw [hfresh] at hrc₀; cases hrc₀
    simp only [Roles.snocQuotTy, hne, ↓reduceIte, hrc₀, Option.map_some, Option.some.injEq]
    rfl
  indDecor_mono η d hd := by
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (ρ.indDecor η) = _
    simp [hd]

theorem propProj_snocQuotTy {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (ηEq : Head ζ (.inductive Eq.sig)) (name : Name)
    (hfresh : ρ.coord name = none) (h₀ : PropProjMotiveOKStable E pre ρ.indDecor) :
    PropProjMotiveOKStable (E.snoc (.quot ηEq)) pre.step
      (ρ.snocQuotTy ηEq name hfresh).indDecor := by
  intro ι η dec hdec
  cases η with
  | there η₀ =>
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (ρ.indDecor η₀) = some dec at hdec
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hdec
    intro ζ₂ E₂ hE₂ pre₂ r hM hseed
    have hM' : EnvMap E E₂ (r.comp (Sigs.Prefix.step (sig := .quot) .refl).toHeadRen) :=
      hM.comp (envMap_step E (.quot ηEq))
    have hseed' : (r.comp (Sigs.Prefix.step (sig := .quot) .refl).toHeadRen).apply
        (Head.here.map pre.sigs) = Head.here.map pre₂.sigs := by
      refine Eq.trans ?_ hseed
      exact congrArg r.apply ((head_map_trans _ _ _).trans
        (congrArg (fun p => Head.map p Head.here) (sigsPrefix_eq _ _)))
    have h0 := h₀ η₀ d₀ hd₀ hE₂ pre₂ _ hM' hseed'
    have hmap := decor_map_mapHead (E₂ := E₂) (Env.Prefix.step (E₁ := E) (entry := .quot ηEq) .refl) r d₀
    exact hmap.symm ▸ h0

/-- Extend `ρ` without growing `E` by binding a fresh `name` to a fresh role coordinate `rcNew`. -/
def Roles.addCoord {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (name : Name) (rcNew : RoleCoord (ζ := ζ))
    (_hfresh : ρ.coord name = none) (hroleFresh : ∀ n, ρ.coord n ≠ some rcNew)
    (hseed : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position) :
    Roles E pre where
  coord n := if n = name then some rcNew else ρ.coord n
  indDecor := ρ.indDecor
  coordInj := by
    intro n₁ n₂ rc h₁ h₂
    by_cases hn₁ : n₁ = name <;> by_cases hn₂ : n₂ = name
    · exact hn₁.trans hn₂.symm
    · simp only [hn₁, ↓reduceIte, Option.some.injEq] at h₁
      simp only [hn₂, ↓reduceIte] at h₂
      exact absurd (h₁ ▸ h₂) (hroleFresh n₂)
    · simp only [hn₁, ↓reduceIte] at h₁
      simp only [hn₂, ↓reduceIte, Option.some.injEq] at h₂
      exact absurd (h₂ ▸ h₁) (hroleFresh n₁)
    · simp only [hn₁, hn₂, ↓reduceIte] at h₁ h₂
      exact ρ.coordInj n₁ n₂ rc h₁ h₂
  seedPriv := by
    intro n rc h
    by_cases hn : n = name
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h; subst h; exact hseed
    · simp only [hn, ↓reduceIte] at h; exact ρ.seedPriv n rc h

theorem indBlockDecor_map_refl {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η) :
    d.map (Env.Prefix.refl (E := E)) = d := by
  cases d
  simp only [IndBlockDecor.map, Env.Prefix.sigs]
  congr 1
  funext s c
  exact (Ctx.functor _ _ _).map_id_apply _ _

theorem expr_map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.map (Sigs.Prefix.refl (ζ := ζ)) = e :=
  (Expr.functor ℓ n).map_id_apply ζ e

theorem Roles.addCoord_extends {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (name : Name) (rcNew : RoleCoord (ζ := ζ))
    (hfresh : ρ.coord name = none) (hroleFresh : ∀ n, ρ.coord n ≠ some rcNew)
    (hseed : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position) :
    Roles.Extends ρ (ρ.addCoord name rcNew hfresh hroleFresh hseed) .refl where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc₀ hrc₀ := by
    have hne : n ≠ name := by
      intro heq; subst heq; rw [hfresh] at hrc₀; cases hrc₀
    simp only [Roles.addCoord, hne, ↓reduceIte, hrc₀, Env.Prefix.sigs, roleCoord_map_refl]
  indDecor_mono η d hd := by
    change ρ.indDecor η = some (d.map .refl)
    rw [hd, indBlockDecor_map_refl]
    rfl

theorem Roles.addCoord_coord {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (name : Name) (rcNew : RoleCoord (ζ := ζ))
    (hfresh : ρ.coord name = none) (hroleFresh : ∀ n, ρ.coord n ≠ some rcNew)
    (hseed : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position)
    {n : Name} {rc : RoleCoord (ζ := ζ)} (h : ρ.coord n = some rc) :
    (ρ.addCoord name rcNew hfresh hroleFresh hseed).coord n = some rc := by
  have hne : n ≠ name := fun heq => by subst heq; rw [hfresh] at h; cases h
  simp only [Roles.addCoord, hne, ↓reduceIte, h]

theorem Roles.addCoord_head {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) (name : Name) (rcNew : RoleCoord (ζ := ζ))
    (hfresh : ρ.coord name = none) (hroleFresh : ∀ n, ρ.coord n ≠ some rcNew)
    (hseed : rcNew.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position)
    {ℓ : Nat} {n : Name} {ls : List (Level ℓ)} {t : Expr ζ ℓ 0} (h : ρ.head n ls = some t) :
    (ρ.addCoord name rcNew hfresh hroleFresh hseed).head n ls = some t := by
  simp only [Roles.head, Bind.bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨rc, hrc, hden⟩ := h
  exact ⟨rc, ρ.addCoord_coord name rcNew hfresh hroleFresh hseed hrc, hden⟩

/-! ### Canonical quotient signature readings on trees -/

private theorem read_bound {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)} {i : Nat} {v : Var n}
    (hlt : i < n) (hv : v.val = n - 1 - i) :
    Reads E R ρ ps hnd Ξ φ (.bound i) (.var v) := by
  have : v = ⟨n - 1 - i, by omega⟩ := Fin.ext hv
  rw [this]
  exact .bound hlt

theorem reads_quotType {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} (fam mkName eqName u : Name) (hnd : ([u]).Nodup) :
    Reads E .all ρ ([u]) hnd .nil (fun _ => none)
      (canonicalQuotTypeAt .type fam mkName eqName ([u])) (quotTypeA (.param 0)) := by
  simp only [canonicalQuotTypeAt, quotTypeA, Quot.relType]
  exact .pi (.sort (.param ⟨0, by simp⟩))
    (.pi (.pi (read_bound (by decide) (by decide))
      (.pi (read_bound (by decide) (by decide)) (.sort .zero)))
      (.sort (.param ⟨0, by simp⟩)))

theorem reads_quotMk {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {fam : Name} (mkName eqName : Name) {ηQ : Head ζ .quot} (u : Name) (hnd : ([u]).Nodup)
    (hQ : ρ.coord fam = some (.quotTy ηQ)) :
    Reads E .all ρ ([u]) hnd .nil (fun _ => none)
      (canonicalQuotTypeAt .ctor fam mkName eqName ([u])) (quotMkA ηQ (.param 0)) := by
  have hhdQ : ρ.head fam ([Level.param (0 : Param 1)]) = some (quotTySpec ηQ (.param 0)).term := by
    simp [Roles.head, hQ, Roles.denote, quotHeadSpec_type]
  simp only [canonicalQuotTypeAt, quotMkA, Quot.relType]
  exact .pi (.sort (.param ⟨0, by simp⟩))
    (.pi (.pi (read_bound (by decide) (by decide))
      (.pi (read_bound (by decide) (by decide)) (.sort .zero)))
      (.pi (read_bound (by decide) (by decide))
        (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdQ)
          (read_bound (by decide) (by decide)))
          (read_bound (by decide) (by decide)))))

theorem reads_quotInd {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {fam mkName : Name} (eqName : Name) {ηQ : Head ζ .quot} (u : Name) (hnd : ([u]).Nodup)
    (hQ : ρ.coord fam = some (.quotTy ηQ)) (hMk : ρ.coord mkName = some (.quotMk ηQ)) :
    Reads E .all ρ ([u]) hnd .nil (fun _ => none)
      (canonicalQuotTypeAt .ind fam mkName eqName ([u])) (quotIndA ηQ (.param 0)) := by
  have hhdQ : ρ.head fam ([Level.param (0 : Param 1)]) = some (quotTySpec ηQ (.param 0)).term := by
    simp [Roles.head, hQ, Roles.denote, quotHeadSpec_type]
  have hhdMk : ρ.head mkName ([Level.param (0 : Param 1)]) = some (quotMkSpec ηQ (.param 0)).term := by
    simp [Roles.head, hMk, Roles.denote, quotHeadSpec_mk]
  simp only [canonicalQuotTypeAt, quotIndA, Quot.relType]
  exact .pi (.sort (.param ⟨0, by simp⟩))
    (.pi (.pi (read_bound (by decide) (by decide))
      (.pi (read_bound (by decide) (by decide)) (.sort .zero)))
      (.pi (.pi (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdQ)
          (read_bound (by decide) (by decide)))
          (read_bound (by decide) (by decide))) (.sort .zero))
        (.pi (.pi (read_bound (by decide) (by decide))
            (.app (read_bound (by decide) (by decide))
              (.app (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdMk)
                (read_bound (by decide) (by decide)))
                (read_bound (by decide) (by decide)))
                (read_bound (by decide) (by decide)))))
          (.pi (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdQ)
              (read_bound (by decide) (by decide)))
              (read_bound (by decide) (by decide)))
            (.app (read_bound (by decide) (by decide))
              (read_bound (by decide) (by decide)))))))

theorem reads_quotLift {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {fam : Name} (mkName : Name) {eqName : Name} {ηQ : Head ζ .quot}
    {ηEq : Head ζ (.inductive Eq.sig)} (u v : Name) (hnd : ([u, v]).Nodup)
    (hQ : ρ.coord fam = some (.quotTy ηQ))
    (hEq : ρ.coord eqName = some (.ind ηEq ⟨0, by decide⟩)) :
    Reads E .all ρ ([u, v]) hnd .nil (fun _ => none)
      (canonicalQuotTypeAt .lift fam mkName eqName ([u, v])) (quotLiftA E ηQ ηEq) := by
  have hhdQ : ρ.head fam ([Level.param (⟨0, by decide⟩ : Param 2)]) =
      some (quotTySpec ηQ (.param (⟨0, by decide⟩ : Param 2))).term := by
    simp [Roles.head, hQ, Roles.denote, quotHeadSpec_type]
  have hhdEq : ρ.head eqName ([Level.param (⟨1, by decide⟩ : Param 2)]) =
      some (Leap.SessionTheory.eqHeadT E ηEq) := by
    simp only [Roles.head, hEq, Bind.bind, Option.bind_some, Roles.denote, listToFinFun,
      Leap.SessionTheory.eqHeadT]
    simp only [List.length_cons, List.length_nil, Eq.sig, ↓reduceDIte, Option.map_some]
  simp only [canonicalQuotTypeAt, quotLiftA, Quot.relType]
  exact .pi (.sort (.param ⟨0, by simp⟩))
    (.pi (.pi (read_bound (by decide) (by decide))
      (.pi (read_bound (by decide) (by decide)) (.sort .zero)))
      (.pi (.sort (.param ⟨1, by simp⟩))
        (.pi (.pi (read_bound (by decide) (by decide)) (read_bound (by decide) (by decide)))
          (.pi (.pi (read_bound (by decide) (by decide))
              (.pi (read_bound (by decide) (by decide))
                (.pi (.app (.app (read_bound (by decide) (by decide))
                    (read_bound (by decide) (by decide)))
                    (read_bound (by decide) (by decide)))
                  (.app (.app (.app (.const (.cons (.param ⟨1, by simp⟩) .nil) hhdEq)
                      (read_bound (by decide) (by decide)))
                      (.app (read_bound (by decide) (by decide))
                        (read_bound (by decide) (by decide))))
                      (.app (read_bound (by decide) (by decide))
                        (read_bound (by decide) (by decide)))))))
            (.pi (.app (.app (.const (.cons (.param ⟨0, by simp⟩) .nil) hhdQ)
                (read_bound (by decide) (by decide)))
                (read_bound (by decide) (by decide)))
              (read_bound (by decide) (by decide)))))))

theorem rowReadsT_new_quot {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {d : Row} {hnd : d.params.Nodup} {qk : QuotKind} {fam eqName : Name}
    {η : Head ζ .quot} {rc : RoleCoord (ζ := ζ)}
    {ty₀ : Expr ζ d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .quotient qk fam eqName)
    (hco : ρ.coord d.name = some rc)
    (hqRole : (qk = .type → rc = .quotTy η) ∧ (qk = .ctor → rc = .quotMk η) ∧
      (qk = .lift → rc = .quotLift η) ∧ (qk = .ind → rc = .quotInd η))
    (hrcKind : ∃ kq : KQuotKind,
      (rc = .quotTy η ∧ kq = .type) ∨ (rc = .quotMk η ∧ kq = .mk) ∨
      (rc = .quotLift η ∧ kq = .lift) ∨ (rc = .quotInd η ∧ kq = .ind))
    (htyD : Reads E .all ρ d.params hnd .nil (fun _ => none) d.type ty₀)
    (htyTy : E[.nil] ⊢ ty₀ : .sort u)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length) (kq : KQuotKind),
      ((rc = .quotTy η ∧ kq = .type) ∨ (rc = .quotMk η ∧ kq = .mk) ∨
       (rc = .quotLift η ∧ kq = .lift) ∨ (rc = .quotInd η ∧ kq = .ind)) →
      ∃ Hs : HeadSpec ζ ℓ,
        quotHeadSpec E η kq ls = some Hs ∧
        (E[.nil] ⊢ Hs.type ≡ ty₀{fun i : Param d.params.length => ls[i.val]'(by rw [hlen]; exact i.isLt)} typ)) :
    RowReadsT E ρ d := by
  refine ⟨rc, hnd, ty₀, u, hco, htyD, htyD.projTeleOK, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨kq, hkq⟩ := hrcKind
    obtain ⟨Hs, hH, hEq⟩ := hHeadTy ls hlen kq hkq
    have ⟨hTele, hBody⟩ := quotHeadSpec_wf hE hH
    have hTm : E[.nil] ⊢ Hs.term : Hs.type := by
      simpa [Expr.wkClosed] using Hs.term_hasType (Γ := .nil) hTele hBody
    refine ⟨Hs.term, ?_, TypeEq.conv hEq hTm⟩
    rcases hkq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Roles.denote, hH]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro q' _ _ hk; rw [hKind] at hk; cases hk; exact ⟨η, hqRole⟩

/-! ### Structural extension definition (`extendQuot`) and witness extractors -/

noncomputable def quotFam {before : List Entry} {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) : Name :=
  Classical.choose hrows

noncomputable def quotMkName {before : List Entry} {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) : Name :=
  Classical.choose (Classical.choose_spec hrows)

noncomputable def quotEqName {before : List Entry} {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) : Name :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec hrows))

theorem quotRowsSpec {before : List Entry} {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) :
    let fam := quotFam hrows
    let mkName := quotMkName hrows
    let eqName := quotEqName hrows
    let r : Row := ⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩
    sig.params.length = quotArity qk ∧
    sig.params.Nodup ∧
    FreshName before sig.name ∧
    ReservedOK (allRows before) r ∧
    HasCanonicalEqAt eqName (logical before) ∧
    ((sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = quotName qk ∧ fam = `Quot ∧ eqName = `Eq) ∧
    (qk = .type → fam = sig.name) ∧
    (qk ≠ .type →
      (∃ rQ ∈ logical before, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
      ¬ ∃ r' ∈ logical before, ∃ eq', r'.kind = .quotient qk fam eq') ∧
    (qk = .ind →
      ∃ rMk ∈ logical before, rMk.name = mkName ∧ rMk.kind = .quotient .ctor fam eqName) ∧
    sig.type = canonicalQuotTypeAt qk fam mkName eqName sig.params ∧
    rs = ([r]) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrows))

theorem quotFresh (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) :
    P.ρ.coord sig.name = none := by
  have hnotMem : sig.name ∉ P.rows.map (·.name) := by
    rw [hP]; exact (quotRowsSpec hrows).2.2.1.not_mem_logical
  cases h : P.ρ.coord sig.name with
  | none => rfl
  | some rc => exact absurd ((P.denotes.dom sig.name).mp ⟨rc, h⟩) hnotMem

theorem quotCanEqP (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) :
    HasCanonicalEqAt (quotEqName hrows) P.rows :=
  hP ▸ (quotRowsSpec hrows).2.2.2.2.1

noncomputable def quotEqHead (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) : Head P.ζ (.inductive Eq.sig) :=
  Classical.choose (P.denotes.canonicalEq (quotEqName hrows) (quotCanEqP P hP hrows))

theorem quotEqHead_spec (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) :
    P.ρ.coord (quotEqName hrows) = some (.ind (quotEqHead P hP hrows) ⟨0, by decide⟩) ∧
    (P.E.get (quotEqHead P hP hrows)).block = Eq.block :=
  Classical.choose_spec (P.denotes.canonicalEq (quotEqName hrows) (quotCanEqP P hP hrows))

theorem quotFamHeadEx (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) (hne : qk ≠ .type) :
    ∃ ηQ : Head P.ζ .quot, P.ρ.coord (quotFam hrows) = some (.quotTy ηQ) := by
  obtain ⟨⟨rQ, hrQ, hnmQ, hkQ⟩, _⟩ := (quotRowsSpec hrows).2.2.2.2.2.2.2.1 hne
  have hrQP : rQ ∈ P.rows := hP ▸ hrQ
  obtain ⟨_, _, _, _, hcoQ, _, _, _, _, _, _, _, _, hqQ⟩ := P.denotes.reads rQ hrQP
  obtain ⟨ηQ, htyQ, _, _, _⟩ := hqQ _ _ _ hkQ
  exact ⟨ηQ, hnmQ ▸ htyQ rfl ▸ hcoQ⟩

noncomputable def quotFamHead (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) (hne : qk ≠ .type) : Head P.ζ .quot :=
  Classical.choose (quotFamHeadEx P hP hrows hne)

theorem quotFamHead_coord (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) (hne : qk ≠ .type) :
    P.ρ.coord (quotFam hrows) = some (.quotTy (quotFamHead P hP hrows hne)) :=
  Classical.choose_spec (quotFamHeadEx P hP hrows hne)

theorem quotRoleFresh_ctor (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row} (hrows : RowsOfQuot before sig .ctor rs) :
    ∀ n, P.ρ.coord n ≠ some (.quotMk (quotFamHead P hP hrows (by decide))) := by
  have hcoFam := quotFamHead_coord P hP hrows (by decide)
  have hnoPrior := ((quotRowsSpec hrows).2.2.2.2.2.2.2.1 (by decide)).2
  intro n hn
  have hmem := (P.denotes.dom n).mp ⟨.quotMk (quotFamHead P hP hrows (by decide)), hn⟩
  rw [List.mem_map] at hmem
  obtain ⟨r', hr', rfl⟩ := hmem
  obtain ⟨fm', eq', hk', hfm'⟩ := (P.denotes.quotName r' hr' (quotFamHead P hP hrows (by decide))).2.1 hn
  have hfeq : fm' = quotFam hrows := P.ρ.coordInj fm' (quotFam hrows) (.quotTy _) hfm' hcoFam
  subst hfeq
  exact hnoPrior ⟨r', hP ▸ hr', eq', hk'⟩

theorem quotRoleFresh_lift (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row} (hrows : RowsOfQuot before sig .lift rs) :
    ∀ n, P.ρ.coord n ≠ some (.quotLift (quotFamHead P hP hrows (by decide))) := by
  have hcoFam := quotFamHead_coord P hP hrows (by decide)
  have hnoPrior := ((quotRowsSpec hrows).2.2.2.2.2.2.2.1 (by decide)).2
  intro n hn
  have hmem := (P.denotes.dom n).mp ⟨.quotLift (quotFamHead P hP hrows (by decide)), hn⟩
  rw [List.mem_map] at hmem
  obtain ⟨r', hr', rfl⟩ := hmem
  obtain ⟨fm', eq', hk', hfm'⟩ := (P.denotes.quotName r' hr' (quotFamHead P hP hrows (by decide))).2.2.1 hn
  have hfeq : fm' = quotFam hrows := P.ρ.coordInj fm' (quotFam hrows) (.quotTy _) hfm' hcoFam
  subst hfeq
  exact hnoPrior ⟨r', hP ▸ hr', eq', hk'⟩

theorem quotRoleFresh_ind (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row} (hrows : RowsOfQuot before sig .ind rs) :
    ∀ n, P.ρ.coord n ≠ some (.quotInd (quotFamHead P hP hrows (by decide))) := by
  have hcoFam := quotFamHead_coord P hP hrows (by decide)
  have hnoPrior := ((quotRowsSpec hrows).2.2.2.2.2.2.2.1 (by decide)).2
  intro n hn
  have hmem := (P.denotes.dom n).mp ⟨.quotInd (quotFamHead P hP hrows (by decide)), hn⟩
  rw [List.mem_map] at hmem
  obtain ⟨r', hr', rfl⟩ := hmem
  obtain ⟨fm', eq', hk', hfm'⟩ := (P.denotes.quotName r' hr' (quotFamHead P hP hrows (by decide))).2.2.2 hn
  have hfeq : fm' = quotFam hrows := P.ρ.coordInj fm' (quotFam hrows) (.quotTy _) hfm' hcoFam
  subst hfeq
  exact hnoPrior ⟨r', hP ▸ hr', eq', hk'⟩

theorem quotSeedPriv_ctor (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row} (hrows : RowsOfQuot before sig .ctor rs) :
    (RoleCoord.quotMk (quotFamHead P hP hrows (by decide))).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position :=
  P.ρ.seedPriv (quotFam hrows) (.quotTy (quotFamHead P hP hrows (by decide)))
    (quotFamHead_coord P hP hrows (by decide))

theorem quotSeedPriv_lift (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row} (hrows : RowsOfQuot before sig .lift rs) :
    (RoleCoord.quotLift (quotFamHead P hP hrows (by decide))).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position :=
  P.ρ.seedPriv (quotFam hrows) (.quotTy (quotFamHead P hP hrows (by decide)))
    (quotFamHead_coord P hP hrows (by decide))

theorem quotSeedPriv_ind (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row} (hrows : RowsOfQuot before sig .ind rs) :
    (RoleCoord.quotInd (quotFamHead P hP hrows (by decide))).entryIndex ≠
      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position :=
  P.ρ.seedPriv (quotFam hrows) (.quotTy (quotFamHead P hP hrows (by decide)))
    (quotFamHead_coord P hP hrows (by decide))

private theorem extendQuot_ind_denotes (P : Pred) {before : List Entry}
    (hP : P.rows = logical before) {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ind rs) :
    RowsDenote P.E
      (P.ρ.addCoord sig.name (.quotInd (quotFamHead P hP hrows (by decide)))
        (quotFresh P hP hrows) (quotRoleFresh_ind P hP hrows) (quotSeedPriv_ind P hP hrows))
      (P.rows ++ rs) := by
  let fam := quotFam hrows
  let mkName := quotMkName hrows
  let eqName := quotEqName hrows
  let ηQ := quotFamHead P hP hrows (by decide)
  have hfresh : P.ρ.coord sig.name = none := quotFresh P hP hrows
  have hroleFresh := quotRoleFresh_ind P hP hrows
  have hseed := quotSeedPriv_ind P hP hrows
  have hcoFam : P.ρ.coord fam = some (.quotTy ηQ) := quotFamHead_coord P hP hrows (by decide)
  obtain ⟨hlen, hnd, hfreshName, hresOK, _, hfixed, _, hneTy, hmkPre, htyEq, hrs⟩ :=
    quotRowsSpec hrows
  obtain ⟨_, hnoPrior⟩ := hneTy (by decide)
  obtain ⟨rMk, hrMk, hnmMk, hkMk⟩ := hmkPre rfl
  have hrMkP : rMk ∈ P.rows := hP ▸ hrMk
  obtain ⟨_, _, _, _, hcoMk, _, _, _, _, _, _, _, _, hqMk⟩ := P.denotes.reads rMk hrMkP
  obtain ⟨ηMk, _, hmkRole, _, _⟩ := hqMk _ _ _ hkMk
  have hcoMk0 : P.ρ.coord rMk.name = some (.quotMk ηMk) := hmkRole rfl ▸ hcoMk
  obtain ⟨fm', _, hkMk', hfm'⟩ := (P.denotes.quotName rMk hrMkP ηMk).2.1 hcoMk0
  rw [hkMk] at hkMk'; injection hkMk' with _ hfmEq _
  subst hfmEq
  rw [hcoFam] at hfm'; injection hfm' with hηEq; injection hηEq with hηEq
  subst hηEq
  have hcoMkName : P.ρ.coord mkName = some (.quotMk ηQ) := by
    change P.ρ.coord (quotMkName hrows) = _
    rw [← hnmMk]; exact hcoMk0
  have hnotMem : sig.name ∉ P.rows.map (·.name) := by
    rw [hP]; exact hfreshName.not_mem_logical
  have hnotInd := ReservedOK.quot_not_reserved_ind hresOK ⟨.ind, fam, eqName, rfl⟩
  let ρ' := P.ρ.addCoord sig.name (.quotInd ηQ) hfresh hroleFresh hseed
  have hext : Roles.Extends P.ρ ρ' .refl :=
    P.ρ.addCoord_extends sig.name (.quotInd ηQ) hfresh hroleFresh hseed
  have hcoFam' : ρ'.coord fam = some (.quotTy ηQ) := by
    simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono fam _ hcoFam
  have hcoMk' : ρ'.coord mkName = some (.quotMk ηQ) := by
    simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono mkName _ hcoMkName
  let r : Row := ⟨sig.name, sig.params, sig.type, .quotient .ind fam eqName, false, false⟩
  have hnewRow : RowReadsT P.E ρ' r := by
    cases hps : sig.params with
    | nil => simp [hps, quotArity] at hlen
    | cons u rest =>
      cases rest with
      | cons _ _ => simp [hps, quotArity] at hlen
      | nil =>
        have hrEq : r = ⟨sig.name, ([u]), canonicalQuotTypeAt .ind fam mkName eqName ([u]),
            .quotient .ind fam eqName, false, false⟩ := by
          dsimp only [r, fam, mkName, eqName]
          rw [htyEq, hps]
        rw [hrEq]
        obtain ⟨Hs₀, hH₀, hConv₀⟩ := quotInd_converts P.wf ηQ (.param (0 : Param 1))
        obtain ⟨uTy, hTy₀⟩ := hConv₀.left
        refine rowReadsT_new_quot P.wf (qk := .ind) (fam := fam) (eqName := eqName)
          (η := ηQ) (rc := .quotInd ηQ) (hnd := hps ▸ hnd) rfl
          (by simp [ρ', Roles.addCoord])
          ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ => rfl⟩
          ⟨.ind, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
          (reads_quotInd eqName u (hps ▸ hnd) hcoFam' hcoMk') hTy₀ ?_
        intro ℓ ls hls kq hkq
        rcases hkq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · cases h
        · cases h
        · exact quotHeadTy hH₀ hConv₀ ls hls
  change RowsDenote P.E ρ' (P.rows ++ rs)
  refine hrs.symm ▸ (?_ : RowsDenote P.E ρ' (P.rows ++ ([r])))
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
          exact ⟨fun _ => .inr rfl, fun _ => ⟨.quotInd ηQ, by simp [ρ', Roles.addCoord]⟩⟩
        · simp only [ρ', Roles.addCoord, hn, ↓reduceIte]
          exact (P.denotes.dom n).trans ⟨.inl, fun h => h.resolve_right hn⟩
      bound := by
        intro sig' η
        cases sig' with
        | const ck' nl' =>
          obtain ⟨n, hn⟩ := P.denotes.bound (.const ck' nl') η
          exact ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩
        | «inductive» ι =>
          have h0 := P.denotes.bound (.inductive ι) η
          simp only [RolesBound] at h0 ⊢
          split at h0 <;> rename_i hs
          · simp only [hs, ↓reduceIte]; exact h0
          · simp only [hs, ↓reduceIte]
            obtain ⟨hd, hinds, hctors, hrecrs⟩ := h0
            refine ⟨hd,
              fun s => let ⟨n, hn⟩ := hinds s; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩,
              fun s c => let ⟨n, hn⟩ := hctors s c; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩,
              fun s => let ⟨n, hn⟩ := hrecrs s; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩⟩
        | quot =>
          obtain ⟨n, hn⟩ := P.denotes.bound .quot η
          exact ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩
      reads := by
        intro r' hr'
        rcases List.mem_append.mp hr' with h1 | h2
        · refine rowReadsT_lift hext ?_ (P.denotes.reads r' h1)
          intro ι η dec₁ hdec₁
          exact ⟨dec₁, hdec₁, (indBlockDecor_map_refl dec₁).symm⟩
        · simp only [List.mem_singleton] at h2; subst h2; exact hnewRow
      ctorKind := by
        intro r' hr' ι η s c hco
        rcases List.mem_append.mp hr' with h1 | h2
        · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
          exact P.denotes.ctorKind r' h1 η s c hco
        · simp only [List.mem_singleton] at h2; subst h2
          simp [ρ', Roles.addCoord, r] at hco
      quotName := by
        intro r' hr' η
        rcases List.mem_append.mp hr' with h1 | h2
        · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
          have hq := P.denotes.quotName r' h1 η
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte]
          refine ⟨hq.1,
            fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.1 h;
              ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩,
            fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.2.1 h;
              ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩,
            fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.2.2 h;
              ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩⟩
        · simp only [List.mem_singleton] at h2; subst h2
          refine ⟨fun h => by simp [ρ', Roles.addCoord, r] at h,
            fun h => by simp [ρ', Roles.addCoord, r] at h,
            fun h => by simp [ρ', Roles.addCoord, r] at h,
            fun h => by
              simp only [ρ', Roles.addCoord, r, ↓reduceIte, Option.some.injEq,
                RoleCoord.quotInd.injEq] at h
              subst h
              exact ⟨fam, eqName, rfl, hcoFam'⟩⟩
      quotOne := by
        intro r₁ hr₁ r₂ hr₂ qk' fm eq₁ eq₂ hk₁ hk₂
        rcases List.mem_append.mp hr₁ with h1 | h1 <;>
          rcases List.mem_append.mp hr₂ with h2 | h2
        · exact P.denotes.quotOne r₁ h1 r₂ h2 qk' fm eq₁ eq₂ hk₁ hk₂
        · simp only [List.mem_singleton] at h2; subst h2
          simp only [r, Kind.quotient.injEq] at hk₂
          obtain ⟨rfl, rfl, _⟩ := hk₂
          exact absurd ⟨r₁, hP ▸ h1, eq₁, hk₁⟩ hnoPrior
        · simp only [List.mem_singleton] at h1; subst h1
          simp only [r, Kind.quotient.injEq] at hk₁
          obtain ⟨rfl, rfl, _⟩ := hk₁
          exact absurd ⟨r₂, hP ▸ h2, eq₂, hk₂⟩ hnoPrior
        · simp only [List.mem_singleton] at h1 h2; subst h1; subst h2; rfl
      quotEq := by
        intro r' hr' fm eqN ηQ' hk' hcoQ'
        rcases List.mem_append.mp hr' with h1 | h1
        · have hneQ : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
          simp only [ρ', Roles.addCoord, hneQ, ↓reduceIte] at hcoQ'
          have hcoEq₀ := P.denotes.quotEq r' h1 fm eqN ηQ' hk' hcoQ'
          simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqN _ hcoEq₀
        · simp only [List.mem_singleton] at h1; subst h1; simp [r] at hk'
      canonicalEq := by
        intro eqN hcan
        obtain ⟨rEq, rRefl, hrEq, hrRefl, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
          hlenRefl, hkRefl, htyEq, htyRefl⟩ := hcan
        have hrEq₀ : rEq ∈ P.rows := by
          rcases List.mem_append.mp hrEq with h | h
          · exact h
          · simp only [List.mem_singleton] at h; subst h; simp [r] at hkEq
        have hrRefl₀ : rRefl ∈ P.rows := by
          rcases List.mem_append.mp hrRefl with h | h
          · exact h
          · simp only [List.mem_singleton] at h; subst h; simp [r] at hkRefl
        obtain ⟨ηE, hcoE, hblk⟩ := P.denotes.canonicalEq eqN
          ⟨rEq, rRefl, hrEq₀, hrRefl₀, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
            hlenRefl, hkRefl, htyEq, htyRefl⟩
        exact ⟨ηE, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqN _ hcoE, hblk⟩
      reserved := {
        nat := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨natT, zeroT, succT, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat h1
            exact ⟨natT, zeroT, succT,
              P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hN,
              P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hZ,
              P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hS, hZt, hSt⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotInd.1
        zero := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨t, ht⟩ := P.denotes.reserved.zero h1
            exact ⟨t, P.ρ.addCoord_head _ _ hfresh hroleFresh hseed ht⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotInd.2.1
        succ := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨t, ht⟩ := P.denotes.reserved.succ h1
            exact ⟨t, P.ρ.addCoord_head _ _ hfresh hroleFresh hseed ht⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotInd.2.2.1
        bool := fun hmem => by
          rw [List.map_append, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · obtain ⟨bT, bt, bf, hB, hT, hF, hTt, hFt⟩ := P.denotes.reserved.bool h1
            exact ⟨bT, bt, bf,
              P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hB,
              P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hT,
              P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hF, hTt, hFt⟩
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            exact absurd h2.symm hnotInd.2.2.2.1
        eq := fun rc hco => by
          have hne : (`Eq : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.1.symm
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
          exact P.denotes.reserved.eq rc hco
        iff := fun rc hco => by
          have hne : (`Iff : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.1.symm
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
          exact P.denotes.reserved.iff rc hco
        nonempty := fun rc hco => by
          have hne : (`Nonempty : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.2.symm
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
          exact P.denotes.reserved.nonempty rc hco
        quot := fun rc hco => by
          have hne : (`Quot : Name) ≠ sig.name := fun heq => by
            have h := hfixed (.inl heq.symm)
            rw [← heq] at h; simp [quotName] at h
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
          exact P.denotes.reserved.quot rc hco
        quotMk := fun rc hco => by
          have hne : (`Quot.mk : Name) ≠ sig.name := fun heq => by
            have h := hfixed (.inr (.inl heq.symm))
            rw [← heq] at h; simp [quotName] at h
          simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
          obtain ⟨η', rfl, hq⟩ := P.denotes.reserved.quotMk rc hco
          exact ⟨η', rfl, P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hq⟩
      }
      propProj := P.denotes.propProj
      axioms := fun η =>
        let ⟨r₀, hr₀, hk₀, hco₀, hnd₀, hlen₀, hread₀⟩ := P.denotes.axioms η
        ⟨r₀, List.mem_append_left _ hr₀, hk₀,
          P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hco₀, hnd₀, hlen₀,
          by simpa [Env.Prefix.sigs, expr_map_refl, localTeleMap] using Reads.map hext hread₀⟩
    }

/-- Structural predecessor extension for quotient declarations (family form).
`_ev` is kept intentionally as the uniform check-evidence precondition restricting `extendQuot`
to checked quotient declarations (matching `extendAxiom`, `extendDef`, and `extendOpaque` in
`extendPred`). -/
noncomputable def extendQuot (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs)
    (_ev : ConstCheckEv P sig none false) : Pred :=
  match qk with
  | .type =>
    { ζ := P.ζ.snoc .quot
      E := P.E.snoc (.quot (quotEqHead P hP hrows))
      pre := P.pre.step
      wf := EnvWF.snoc P.wf (EntryWF.quot (quotEqHead_spec P hP hrows).2)
      rows := P.rows ++ rs
      ρ := P.ρ.snocQuotTy (quotEqHead P hP hrows) sig.name (quotFresh P hP hrows)
      denotes := by
        let fam := quotFam hrows
        let mkName := quotMkName hrows
        let eqName := quotEqName hrows
        let ηEq := quotEqHead P hP hrows
        have hfresh : P.ρ.coord sig.name = none := quotFresh P hP hrows
        obtain ⟨hcoEq, hblkEq⟩ := quotEqHead_spec P hP hrows
        obtain ⟨hlen, hnd, hfreshName, hresOK, _, hfixed, hfamTy, _, _, htyEq, hrs⟩ :=
          quotRowsSpec hrows
        have hfam : fam = sig.name := hfamTy rfl
        have hnotMem : sig.name ∉ P.rows.map (·.name) := by
          rw [hP]; exact hfreshName.not_mem_logical
        have hnotInd := ReservedOK.quot_not_reserved_ind hresOK ⟨.type, fam, eqName, rfl⟩
        have hE' : EnvWF (P.E.snoc (.quot ηEq)) := EnvWF.snoc P.wf (EntryWF.quot hblkEq)
        let ρ' := P.ρ.snocQuotTy ηEq sig.name hfresh
        have hext : Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) :=
          P.ρ.snocQuotTy_extends ηEq sig.name hfresh
        let r : Row := ⟨sig.name, sig.params, sig.type, .quotient .type fam eqName, false, false⟩
        have hnewRow : RowReadsT (P.E.snoc (.quot ηEq)) ρ' r := by
          cases hps : sig.params with
          | nil => simp [hps, quotArity] at hlen
          | cons u rest =>
            cases rest with
            | cons _ _ => simp [hps, quotArity] at hlen
            | nil =>
              have hrEq : r = ⟨sig.name, ([u]), canonicalQuotTypeAt .type sig.name mkName eqName ([u]),
                  .quotient .type fam eqName, false, false⟩ := by
                dsimp only [r, fam, mkName, eqName] at hfam ⊢
                rw [htyEq, hps, hfam]
              rw [hrEq]
              refine rowReadsT_new_quot hE' (qk := .type) (fam := fam) (eqName := eqName)
                (η := .here) (rc := .quotTy .here) (hnd := hps ▸ hnd) rfl
                (by simp [ρ', Roles.snocQuotTy])
                ⟨fun _ => rfl, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
                ⟨.type, .inl ⟨rfl, rfl⟩⟩ (reads_quotType sig.name mkName eqName u (hps ▸ hnd))
                (quotTypeA_typed (.param 0)) ?_
              intro ℓ ls hls kq hkq
              rcases hkq with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · refine quotHeadTy (E := P.E.snoc (.quot ηEq)) (η := .here) (kq := .type)
                  (Hs₀ := quotTySpec .here (.param 0)) rfl
                  (IsType.typeEq ⟨_, quotTypeA_typed (.param 0)⟩) ls hls
              · cases h
              · cases h
              · cases h
        change RowsDenote (P.E.snoc (.quot ηEq)) ρ' (P.rows ++ rs)
        refine hrs.symm ▸ (?_ : RowsDenote (P.E.snoc (.quot ηEq)) ρ' (P.rows ++ ([r])))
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
                exact ⟨fun _ => .inr rfl, fun _ => ⟨.quotTy .here, by simp [ρ', Roles.snocQuotTy]⟩⟩
              · constructor
                · rintro ⟨rc, hrc⟩
                  simp only [ρ', Roles.snocQuotTy, hn, ↓reduceIte, Option.map_eq_some_iff] at hrc
                  obtain ⟨rc₀, hrc₀, _⟩ := hrc
                  exact .inl ((P.denotes.dom n).mp ⟨rc₀, hrc₀⟩)
                · rintro (h1 | h2)
                  · obtain ⟨rc₀, hrc₀⟩ := (P.denotes.dom n).mpr h1
                    exact ⟨rc₀.map (.step .refl), hext.coord_mono n rc₀ hrc₀⟩
                  · exact absurd h2 hn
            bound := by
              intro sig' η
              cases η with
              | here => exact ⟨sig.name, by simp [ρ', Roles.snocQuotTy]⟩
              | there η₀ =>
                cases sig' with
                | const ck' nl' =>
                  obtain ⟨n, hn⟩ := P.denotes.bound (.const ck' nl') η₀
                  exact ⟨n, hext.coord_mono n _ hn⟩
                | «inductive» ι =>
                  have h0 := P.denotes.bound (.inductive ι) η₀
                  simp only [RolesBound] at h0 ⊢
                  have hpos : (Head.there η₀ : Head (P.ζ.snoc .quot) (.inductive ι)).position = η₀.position := rfl
                  have hseedPos : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
                      (Env.Prefix.step P.pre (entry := .quot ηEq)).sigs).position =
                      ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position := rfl
                  rw [hpos, hseedPos]
                  split at h0 <;> rename_i hs
                  · simp only [hs, ↓reduceIte, ρ', Roles.snocQuotTy]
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
              · simp only [List.mem_singleton] at h2; subst h2; exact hnewRow
            ctorKind := by
              intro r' hr' ι η s c hco
              rcases List.mem_append.mp hr' with h1 | h2
              · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
                obtain ⟨rc₀, hrc₀, hmap⟩ := hco
                cases rc₀ <;> simp [RoleCoord.map] at hmap
                rename_i ι₀ η₀ s₀ c₀
                obtain ⟨rfl, hη, hs, hc⟩ := hmap
                cases hη; cases hs; cases hc
                exact P.denotes.ctorKind r' h1 η₀ s₀ c₀ hrc₀
              · simp only [List.mem_singleton] at h2; subst h2
                simp [ρ', Roles.snocQuotTy, r] at hco
            quotName := by
              intro r' hr' η
              rcases List.mem_append.mp hr' with h1 | h2
              · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                cases η with
                | here =>
                  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
                    (simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at h;
                     obtain ⟨rc₀, _, hmap⟩ := h;
                     cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap)
                | there η₀ =>
                  have hq := P.denotes.quotName r' h1 η₀
                  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
                    (simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at h;
                     obtain ⟨rc₀, hrc₀, hmap⟩ := h;
                     cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap;
                     subst hmap)
                  · exact hq.1 hrc₀
                  · obtain ⟨fm, eqn, hk, hfm⟩ := hq.2.1 hrc₀
                    exact ⟨fm, eqn, hk, hext.coord_mono fm _ hfm⟩
                  · obtain ⟨fm, eqn, hk, hfm⟩ := hq.2.2.1 hrc₀
                    exact ⟨fm, eqn, hk, hext.coord_mono fm _ hfm⟩
                  · obtain ⟨fm, eqn, hk, hfm⟩ := hq.2.2.2 hrc₀
                    exact ⟨fm, eqn, hk, hext.coord_mono fm _ hfm⟩
              · simp only [List.mem_singleton] at h2; subst h2
                refine ⟨fun _ => ⟨eqName, by simp [r, hfam]⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
                  simp [ρ', Roles.snocQuotTy, r] at h
            quotOne := by
              intro r₁ hr₁ r₂ hr₂ qk' fm eq₁ eq₂ hk₁ hk₂
              rcases List.mem_append.mp hr₁ with h1 | h1 <;>
                rcases List.mem_append.mp hr₂ with h2 | h2
              · exact P.denotes.quotOne r₁ h1 r₂ h2 qk' fm eq₁ eq₂ hk₁ hk₂
              · simp only [List.mem_singleton] at h2; subst h2
                simp only [r, Kind.quotient.injEq] at hk₂
                obtain ⟨rfl, rfl, _⟩ := hk₂
                obtain ⟨_, _, _, _, hco₁, _, _, _, _, _, _, _, _, hq₁⟩ := P.denotes.reads r₁ h1
                obtain ⟨η₁, hty₁, _, _, _⟩ := hq₁ _ _ _ hk₁
                have hco₁' : P.ρ.coord r₁.name = some (.quotTy η₁) := hty₁ rfl ▸ hco₁
                have ⟨_, hkr₁⟩ := (P.denotes.quotName r₁ h1 η₁).1 hco₁'
                rw [hk₁] at hkr₁; injection hkr₁ with _ hnm _
                exact absurd (hfam ▸ hnm ▸ List.mem_map_of_mem h1) hnotMem
              · simp only [List.mem_singleton] at h1; subst h1
                simp only [r, Kind.quotient.injEq] at hk₁
                obtain ⟨rfl, rfl, _⟩ := hk₁
                obtain ⟨_, _, _, _, hco₂, _, _, _, _, _, _, _, _, hq₂⟩ := P.denotes.reads r₂ h2
                obtain ⟨η₂, hty₂, _, _, _⟩ := hq₂ _ _ _ hk₂
                have hco₂' : P.ρ.coord r₂.name = some (.quotTy η₂) := hty₂ rfl ▸ hco₂
                have ⟨_, hkr₂⟩ := (P.denotes.quotName r₂ h2 η₂).1 hco₂'
                rw [hk₂] at hkr₂
                simp only [Kind.quotient.injEq] at hkr₂
                exact absurd (hfam ▸ hkr₂.2.1 ▸ List.mem_map_of_mem h2) hnotMem
              · simp only [List.mem_singleton] at h1 h2; subst h1; subst h2; rfl
            quotEq := by
              intro r' hr' fm eqN ηQ hk' hcoQ
              rcases List.mem_append.mp hr' with h1 | h1
              · have hneQ : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                cases ηQ with
                | here =>
                  simp only [ρ', Roles.snocQuotTy, hneQ, ↓reduceIte, Option.map_eq_some_iff] at hcoQ
                  obtain ⟨rc₀, _, hmap⟩ := hcoQ
                  cases rc₀ <;> simp [RoleCoord.map, Head.map] at hmap
                | there ηQ₀ =>
                  simp only [ρ', Roles.snocQuotTy, hneQ, ↓reduceIte, Option.map_eq_some_iff] at hcoQ
                  obtain ⟨rcQ₀, hrcQ₀, hmapQ⟩ := hcoQ
                  cases rcQ₀ <;> simp [RoleCoord.map, Head.map] at hmapQ
                  subst hmapQ
                  have hcoEq₀ := P.denotes.quotEq r' h1 fm eqN _ hk' hrcQ₀
                  have hcoEq₁ := hext.coord_mono eqN _ hcoEq₀
                  simp only [Env.get]
                  cases hget : P.E.get _ with
                  | quot η' =>
                    simp only [hget, Metalean.Entry.eqHead] at hcoEq₁
                    simpa [RoleCoord.map, Env.Prefix.sigs, Metalean.Entry.map, Metalean.Entry.eqHead, Head.map] using hcoEq₁
              · simp only [List.mem_singleton] at h1; subst h1
                simp only [r, Kind.quotient.injEq] at hk'
                obtain ⟨_, rfl, rfl⟩ := hk'
                simp only [ρ', Roles.snocQuotTy, r, ↓reduceIte, Option.some.injEq,
                  RoleCoord.quotTy.injEq] at hcoQ
                subst hcoQ
                have hcoEq₁ := hext.coord_mono eqName _ hcoEq
                simpa [RoleCoord.map, Env.Prefix.sigs, Env.get, Metalean.Entry.map, Metalean.Entry.eqHead, Head.map, ηEq] using hcoEq₁
            canonicalEq := by
              intro eqN hcan
              obtain ⟨rEq, rRefl, hrEq, hrRefl, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
                hlenRefl, hkRefl, htyEq, htyRefl⟩ := hcan
              have hrEq₀ : rEq ∈ P.rows := by
                rcases List.mem_append.mp hrEq with h | h
                · exact h
                · simp only [List.mem_singleton] at h; subst h; simp [r] at hkEq
              have hrRefl₀ : rRefl ∈ P.rows := by
                rcases List.mem_append.mp hrRefl with h | h
                · exact h
                · simp only [List.mem_singleton] at h; subst h; simp [r] at hkRefl
              obtain ⟨ηE, hcoE, hblk⟩ := P.denotes.canonicalEq eqN
                ⟨rEq, rRefl, hrEq₀, hrRefl₀, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
                  hlenRefl, hkRefl, htyEq, htyRefl⟩
              refine ⟨ηE.map (.step .refl), hext.coord_mono eqN _ hcoE, ?_⟩
              have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl) ηE
              simpa [Env.Prefix.sigs, hblk, Eq.block_map] using hbm
            reserved := {
              nat := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨natT, zeroT, succT, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat h1
                  exact ⟨natT.map (.step .refl), zeroT.map (.step .refl), succT.map (.step .refl),
                    Roles.head_map hext hN, Roles.head_map hext hZ, Roles.head_map hext hS,
                    by simpa [Env.Prefix.sigs] using hZt.map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl),
                    by simpa [Env.Prefix.sigs, Expr.map_wk] using hSt.map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl)⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.1
              zero := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨t, ht⟩ := P.denotes.reserved.zero h1
                  exact ⟨t.map (.step .refl), Roles.head_map hext ht⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.2.1
              succ := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨t, ht⟩ := P.denotes.reserved.succ h1
                  exact ⟨t.map (.step .refl), Roles.head_map hext ht⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.2.2.1
              bool := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨bT, bt, bf, hB, hT, hF, hTt, hFt⟩ := P.denotes.reserved.bool h1
                  exact ⟨bT.map (.step .refl), bt.map (.step .refl), bf.map (.step .refl),
                    Roles.head_map hext hB, Roles.head_map hext hT, Roles.head_map hext hF,
                    by simpa [Env.Prefix.sigs] using hTt.map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl),
                    by simpa [Env.Prefix.sigs] using hFt.map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl)⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.2.2.2.1
              eq := fun rc hco => by
                have hne : (`Eq : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.1.symm
                simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
                obtain ⟨rc₀, hrc₀, rfl⟩ := hco
                obtain ⟨ηE, rfl, hblk⟩ := P.denotes.reserved.eq rc₀ hrc₀
                refine ⟨ηE.map (.step .refl), rfl, ?_⟩
                have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl) ηE
                simpa [Env.Prefix.sigs, hblk, Eq.block_map] using hbm
              iff := fun rc hco => by
                have hne : (`Iff : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.1.symm
                simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
                obtain ⟨rc₀, hrc₀, rfl⟩ := hco
                obtain ⟨ηIff, rfl, hblk⟩ := P.denotes.reserved.iff rc₀ hrc₀
                refine ⟨ηIff.map (.step .refl), rfl, ?_⟩
                have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl) ηIff
                simpa [Env.Prefix.sigs, hblk, Iff.block_map] using hbm
              nonempty := fun rc hco => by
                have hne : (`Nonempty : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.2.symm
                simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
                obtain ⟨rc₀, hrc₀, rfl⟩ := hco
                obtain ⟨ηNe, rfl, hblk⟩ := P.denotes.reserved.nonempty rc₀ hrc₀
                refine ⟨ηNe.map (.step .refl), rfl, ?_⟩
                have hbm := block_map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl) ηNe
                simpa [Env.Prefix.sigs, hblk, Nonempty.block_map] using hbm
              quot := fun rc hco => by
                by_cases hne : (`Quot : Name) = sig.name
                · simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.some.injEq] at hco
                  exact ⟨.here, hco.symm⟩
                · simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
                  obtain ⟨rc₀, hrc₀, rfl⟩ := hco
                  obtain ⟨ηQ, rfl⟩ := P.denotes.reserved.quot rc₀ hrc₀
                  exact ⟨ηQ.map (.step .refl), rfl⟩
              quotMk := fun rc hco => by
                have hne : (`Quot.mk : Name) ≠ sig.name := fun heq => by
                  have h := hfixed (.inr (.inl heq.symm))
                  rw [← heq] at h; simp [quotName] at h
                simp only [ρ', Roles.snocQuotTy, hne, ↓reduceIte, Option.map_eq_some_iff] at hco
                obtain ⟨rc₀, hrc₀, rfl⟩ := hco
                obtain ⟨ηQ, rfl, hq⟩ := P.denotes.reserved.quotMk rc₀ hrc₀
                exact ⟨ηQ.map (.step .refl), rfl, hext.coord_mono `Quot _ hq⟩
            }
            propProj := propProj_snocQuotTy P.ρ ηEq sig.name hfresh P.denotes.propProj
            axioms := by
              intro ℓ η
              cases η with | there η₀ =>
              obtain ⟨r₀, hr₀, hk₀, hco₀, hnd₀, hlen₀, hread₀⟩ := P.denotes.axioms η₀
              refine ⟨r₀, List.mem_append_left _ hr₀, hk₀, hext.coord_mono r₀.name _ hco₀,
                hnd₀, hlen₀, ?_⟩
              have hcast : ∀ {n : Nat} (hn : n = ℓ) (e : Expr P.ζ ℓ 0),
                  (hn.symm ▸ e.map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl).sigs : Expr (P.ζ.snoc _) n 0) =
                  (hn.symm ▸ e : Expr P.ζ n 0).map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl).sigs := by
                intro n hn e; subst hn; rfl
              have hget : ((P.E.snoc (.quot ηEq)).get (.there η₀)).constType =
                  (P.E.get η₀).constType.map (Env.Prefix.step (E₁ := P.E) (entry := .quot ηEq) .refl).sigs := by
                cases hg : P.E.get η₀ with
                | «axiom» ty => simp [Env.get, hg, Metalean.Entry.map, Metalean.Entry.constType, Env.Prefix.sigs]
              rw [hget, hcast hlen₀]
              exact Reads.map hext hread₀
          }
      supported := P.supported.step True.intro }
  | .ctor =>
    { ζ := P.ζ
      E := P.E
      pre := P.pre
      wf := P.wf
      rows := P.rows ++ rs
      ρ := P.ρ.addCoord sig.name (.quotMk (quotFamHead P hP hrows (by decide)))
             (quotFresh P hP hrows) (quotRoleFresh_ctor P hP hrows) (quotSeedPriv_ctor P hP hrows)
      denotes := by
        let fam := quotFam hrows
        let mkName := quotMkName hrows
        let eqName := quotEqName hrows
        let ηQ := quotFamHead P hP hrows (by decide)
        have hfresh : P.ρ.coord sig.name = none := quotFresh P hP hrows
        have hroleFresh := quotRoleFresh_ctor P hP hrows
        have hseed := quotSeedPriv_ctor P hP hrows
        have hcoFam : P.ρ.coord fam = some (.quotTy ηQ) := quotFamHead_coord P hP hrows (by decide)
        obtain ⟨hlen, hnd, hfreshName, hresOK, _, hfixed, _, hneTy, _, htyEq, hrs⟩ :=
          quotRowsSpec hrows
        obtain ⟨_, hnoPrior⟩ := hneTy (by decide)
        have hnotMem : sig.name ∉ P.rows.map (·.name) := by
          rw [hP]; exact hfreshName.not_mem_logical
        have hnotInd := ReservedOK.quot_not_reserved_ind hresOK ⟨.ctor, fam, eqName, rfl⟩
        let ρ' := P.ρ.addCoord sig.name (.quotMk ηQ) hfresh hroleFresh hseed
        have hext : Roles.Extends P.ρ ρ' .refl :=
          P.ρ.addCoord_extends sig.name (.quotMk ηQ) hfresh hroleFresh hseed
        have hcoFam' : ρ'.coord fam = some (.quotTy ηQ) := by
          simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono fam _ hcoFam
        let r : Row := ⟨sig.name, sig.params, sig.type, .quotient .ctor fam eqName, false, false⟩
        have hnewRow : RowReadsT P.E ρ' r := by
          cases hps : sig.params with
          | nil => simp [hps, quotArity] at hlen
          | cons u rest =>
            cases rest with
            | cons _ _ => simp [hps, quotArity] at hlen
            | nil =>
              have hrEq : r = ⟨sig.name, ([u]), canonicalQuotTypeAt .ctor fam mkName eqName ([u]),
                  .quotient .ctor fam eqName, false, false⟩ := by
                dsimp only [r, fam, mkName, eqName]
                rw [htyEq, hps]
              rw [hrEq]
              obtain ⟨Hs₀, hH₀, hConv₀⟩ := quotMk_converts P.wf ηQ (.param (0 : Param 1))
              obtain ⟨uTy, hTy₀⟩ := hConv₀.left
              refine rowReadsT_new_quot P.wf (qk := .ctor) (fam := fam) (eqName := eqName)
                (η := ηQ) (rc := .quotMk ηQ) (hnd := hps ▸ hnd) rfl
                (by simp [ρ', Roles.addCoord])
                ⟨fun h => (by cases h), fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
                ⟨.mk, .inr (.inl ⟨rfl, rfl⟩)⟩ (reads_quotMk mkName eqName u (hps ▸ hnd) hcoFam') hTy₀ ?_
              intro ℓ ls hls kq hkq
              rcases hkq with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · exact quotHeadTy hH₀ hConv₀ ls hls
              · cases h
              · cases h
        change RowsDenote P.E ρ' (P.rows ++ rs)
        refine hrs.symm ▸ (?_ : RowsDenote P.E ρ' (P.rows ++ ([r])))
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
                exact ⟨fun _ => .inr rfl, fun _ => ⟨.quotMk ηQ, by simp [ρ', Roles.addCoord]⟩⟩
              · simp only [ρ', Roles.addCoord, hn, ↓reduceIte]
                exact (P.denotes.dom n).trans ⟨.inl, fun h => h.resolve_right hn⟩
            bound := by
              intro sig' η
              cases sig' with
              | const ck' nl' =>
                obtain ⟨n, hn⟩ := P.denotes.bound (.const ck' nl') η
                exact ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩
              | «inductive» ι =>
                have h0 := P.denotes.bound (.inductive ι) η
                simp only [RolesBound] at h0 ⊢
                split at h0 <;> rename_i hs
                · simp only [hs, ↓reduceIte]; exact h0
                · simp only [hs, ↓reduceIte]
                  obtain ⟨hd, hinds, hctors, hrecrs⟩ := h0
                  refine ⟨hd,
                    fun s => let ⟨n, hn⟩ := hinds s; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩,
                    fun s c => let ⟨n, hn⟩ := hctors s c; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩,
                    fun s => let ⟨n, hn⟩ := hrecrs s; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩⟩
              | quot =>
                obtain ⟨n, hn⟩ := P.denotes.bound .quot η
                exact ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩
            reads := by
              intro r' hr'
              rcases List.mem_append.mp hr' with h1 | h2
              · refine rowReadsT_lift hext ?_ (P.denotes.reads r' h1)
                intro ι η dec₁ hdec₁
                exact ⟨dec₁, hdec₁, (indBlockDecor_map_refl dec₁).symm⟩
              · simp only [List.mem_singleton] at h2; subst h2; exact hnewRow
            ctorKind := by
              intro r' hr' ι η s c hco
              rcases List.mem_append.mp hr' with h1 | h2
              · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                exact P.denotes.ctorKind r' h1 η s c hco
              · simp only [List.mem_singleton] at h2; subst h2
                simp [ρ', Roles.addCoord, r] at hco
            quotName := by
              intro r' hr' η
              rcases List.mem_append.mp hr' with h1 | h2
              · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                have hq := P.denotes.quotName r' h1 η
                simp only [ρ', Roles.addCoord, hne, ↓reduceIte]
                refine ⟨hq.1,
                  fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.1 h;
                    ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩,
                  fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.2.1 h;
                    ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩,
                  fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.2.2 h;
                    ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩⟩
              · simp only [List.mem_singleton] at h2; subst h2
                refine ⟨fun h => by simp [ρ', Roles.addCoord, r] at h,
                  fun h => by
                    simp only [ρ', Roles.addCoord, r, ↓reduceIte, Option.some.injEq,
                      RoleCoord.quotMk.injEq] at h
                    subst h
                    exact ⟨fam, eqName, rfl, hcoFam'⟩,
                  fun h => by simp [ρ', Roles.addCoord, r] at h,
                  fun h => by simp [ρ', Roles.addCoord, r] at h⟩
            quotOne := by
              intro r₁ hr₁ r₂ hr₂ qk' fm eq₁ eq₂ hk₁ hk₂
              rcases List.mem_append.mp hr₁ with h1 | h1 <;>
                rcases List.mem_append.mp hr₂ with h2 | h2
              · exact P.denotes.quotOne r₁ h1 r₂ h2 qk' fm eq₁ eq₂ hk₁ hk₂
              · simp only [List.mem_singleton] at h2; subst h2
                simp only [r, Kind.quotient.injEq] at hk₂
                obtain ⟨rfl, rfl, _⟩ := hk₂
                exact absurd ⟨r₁, hP ▸ h1, eq₁, hk₁⟩ hnoPrior
              · simp only [List.mem_singleton] at h1; subst h1
                simp only [r, Kind.quotient.injEq] at hk₁
                obtain ⟨rfl, rfl, _⟩ := hk₁
                exact absurd ⟨r₂, hP ▸ h2, eq₂, hk₂⟩ hnoPrior
              · simp only [List.mem_singleton] at h1 h2; subst h1; subst h2; rfl
            quotEq := by
              intro r' hr' fm eqN ηQ' hk' hcoQ'
              rcases List.mem_append.mp hr' with h1 | h1
              · have hneQ : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                simp only [ρ', Roles.addCoord, hneQ, ↓reduceIte] at hcoQ'
                have hcoEq₀ := P.denotes.quotEq r' h1 fm eqN ηQ' hk' hcoQ'
                simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqN _ hcoEq₀
              · simp only [List.mem_singleton] at h1; subst h1; simp [r] at hk'
            canonicalEq := by
              intro eqN hcan
              obtain ⟨rEq, rRefl, hrEq, hrRefl, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
                hlenRefl, hkRefl, htyEq, htyRefl⟩ := hcan
              have hrEq₀ : rEq ∈ P.rows := by
                rcases List.mem_append.mp hrEq with h | h
                · exact h
                · simp only [List.mem_singleton] at h; subst h; simp [r] at hkEq
              have hrRefl₀ : rRefl ∈ P.rows := by
                rcases List.mem_append.mp hrRefl with h | h
                · exact h
                · simp only [List.mem_singleton] at h; subst h; simp [r] at hkRefl
              obtain ⟨ηE, hcoE, hblk⟩ := P.denotes.canonicalEq eqN
                ⟨rEq, rRefl, hrEq₀, hrRefl₀, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
                  hlenRefl, hkRefl, htyEq, htyRefl⟩
              exact ⟨ηE, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqN _ hcoE, hblk⟩
            reserved := {
              nat := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨natT, zeroT, succT, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat h1
                  exact ⟨natT, zeroT, succT,
                    P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hN,
                    P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hZ,
                    P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hS, hZt, hSt⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.1
              zero := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨t, ht⟩ := P.denotes.reserved.zero h1
                  exact ⟨t, P.ρ.addCoord_head _ _ hfresh hroleFresh hseed ht⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.2.1
              succ := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨t, ht⟩ := P.denotes.reserved.succ h1
                  exact ⟨t, P.ρ.addCoord_head _ _ hfresh hroleFresh hseed ht⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.2.2.1
              bool := fun hmem => by
                rw [List.map_append, List.mem_append] at hmem
                rcases hmem with h1 | h2
                · obtain ⟨bT, bt, bf, hB, hT, hF, hTt, hFt⟩ := P.denotes.reserved.bool h1
                  exact ⟨bT, bt, bf,
                    P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hB,
                    P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hT,
                    P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hF, hTt, hFt⟩
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                  exact absurd h2.symm hnotInd.2.2.2.1
              eq := fun rc hco => by
                have hne : (`Eq : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.1.symm
                simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                exact P.denotes.reserved.eq rc hco
              iff := fun rc hco => by
                have hne : (`Iff : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.1.symm
                simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                exact P.denotes.reserved.iff rc hco
              nonempty := fun rc hco => by
                have hne : (`Nonempty : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.2.symm
                simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                exact P.denotes.reserved.nonempty rc hco
              quot := fun rc hco => by
                have hne : (`Quot : Name) ≠ sig.name := fun heq => by
                  have h := hfixed (.inl heq.symm)
                  rw [← heq] at h; simp [quotName] at h
                simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                exact P.denotes.reserved.quot rc hco
              quotMk := fun rc hco => by
                by_cases hne : (`Quot.mk : Name) = sig.name
                · simp only [ρ', Roles.addCoord, hne, ↓reduceIte, Option.some.injEq] at hco
                  have hf := hfixed (.inr (.inl hne.symm))
                  exact ⟨ηQ, hco.symm, hf.2.1 ▸ hcoFam'⟩
                · simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  obtain ⟨η', rfl, hq⟩ := P.denotes.reserved.quotMk rc hco
                  exact ⟨η', rfl, P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hq⟩
            }
            propProj := P.denotes.propProj
            axioms := fun η =>
              let ⟨r₀, hr₀, hk₀, hco₀, hnd₀, hlen₀, hread₀⟩ := P.denotes.axioms η
              ⟨r₀, List.mem_append_left _ hr₀, hk₀,
                P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hco₀, hnd₀, hlen₀,
                by simpa [Env.Prefix.sigs, expr_map_refl, localTeleMap] using Reads.map hext hread₀⟩
          }
      supported := P.supported }
  | .lift =>
    { ζ := P.ζ
      E := P.E
      pre := P.pre
      wf := P.wf
      rows := P.rows ++ rs
      ρ := P.ρ.addCoord sig.name (.quotLift (quotFamHead P hP hrows (by decide)))
             (quotFresh P hP hrows) (quotRoleFresh_lift P hP hrows) (quotSeedPriv_lift P hP hrows)
      denotes := by
        let fam := quotFam hrows
        let mkName := quotMkName hrows
        let eqName := quotEqName hrows
        let ηEq := quotEqHead P hP hrows
        let ηQ := quotFamHead P hP hrows (by decide)
        have hfresh : P.ρ.coord sig.name = none := quotFresh P hP hrows
        have hroleFresh := quotRoleFresh_lift P hP hrows
        have hseed := quotSeedPriv_lift P hP hrows
        obtain ⟨hcoEq, hblkEq⟩ := quotEqHead_spec P hP hrows
        have hcoFam : P.ρ.coord fam = some (.quotTy ηQ) := quotFamHead_coord P hP hrows (by decide)
        obtain ⟨hlen, hnd, hfreshName, hresOK, _, hfixed, _, hneTy, _, htyEq, hrs⟩ :=
          quotRowsSpec hrows
        obtain ⟨⟨rQ, hrQ, hnmQ, hkQ⟩, hnoPrior⟩ := hneTy (by decide)
        have hrQP : rQ ∈ P.rows := hP ▸ hrQ
        have heqQ : (P.E.get ηQ).eqHead = ηEq :=
          P.denotes.quotEq_head hrQP hkQ (hnmQ ▸ hcoFam) hcoEq
        have hnotMem : sig.name ∉ P.rows.map (·.name) := by
          rw [hP]; exact hfreshName.not_mem_logical
        have hnotInd := ReservedOK.quot_not_reserved_ind hresOK ⟨.lift, fam, eqName, rfl⟩
        let ρ' := P.ρ.addCoord sig.name (.quotLift ηQ) hfresh hroleFresh hseed
        have hext : Roles.Extends P.ρ ρ' .refl :=
          P.ρ.addCoord_extends sig.name (.quotLift ηQ) hfresh hroleFresh hseed
        have hcoFam' : ρ'.coord fam = some (.quotTy ηQ) := by
          simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono fam _ hcoFam
        have hcoEq' : ρ'.coord eqName = some (.ind ηEq ⟨0, by decide⟩) := by
          simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqName _ hcoEq
        let r : Row := ⟨sig.name, sig.params, sig.type, .quotient .lift fam eqName, false, false⟩
        have hnewRow : RowReadsT P.E ρ' r := by
          cases hps : sig.params with
          | nil => simp [hps, quotArity] at hlen
          | cons u rest =>
            cases rest with
            | nil => simp [hps, quotArity] at hlen
            | cons v rest2 =>
              cases rest2 with
              | cons _ _ => simp [hps, quotArity] at hlen
              | nil =>
                have hrEq : r = ⟨sig.name, ([u, v]), canonicalQuotTypeAt .lift fam mkName eqName ([u, v]),
                    .quotient .lift fam eqName, false, false⟩ := by
                  dsimp only [r, fam, mkName, eqName]
                  rw [htyEq, hps]
                rw [hrEq]
                obtain ⟨Hs₀, hH₀, hConv₀⟩ := quotLift_converts P.wf ηQ ηEq hblkEq heqQ
                obtain ⟨uTy, hTy₀⟩ := hConv₀.left
                refine rowReadsT_new_quot P.wf (qk := .lift) (fam := fam) (eqName := eqName)
                  (η := ηQ) (rc := .quotLift ηQ) (hnd := hps ▸ hnd) rfl
                  (by simp [ρ', Roles.addCoord])
                  ⟨fun h => (by cases h), fun h => (by cases h), fun _ => rfl, fun h => (by cases h)⟩
                  ⟨.lift, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
                  (reads_quotLift mkName u v (hps ▸ hnd) hcoFam' hcoEq') hTy₀ ?_
                intro ℓ ls hls kq hkq
                rcases hkq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
                · cases h
                · cases h
                · exact quotHeadTy hH₀ hConv₀ ls hls
                · cases h
        change RowsDenote P.E ρ' (P.rows ++ rs)
        refine hrs.symm ▸ (?_ : RowsDenote P.E ρ' (P.rows ++ ([r])))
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
                  exact ⟨fun _ => .inr rfl, fun _ => ⟨.quotLift ηQ, by simp [ρ', Roles.addCoord]⟩⟩
                · simp only [ρ', Roles.addCoord, hn, ↓reduceIte]
                  exact (P.denotes.dom n).trans ⟨.inl, fun h => h.resolve_right hn⟩
              bound := by
                intro sig' η
                cases sig' with
                | const ck' nl' =>
                  obtain ⟨n, hn⟩ := P.denotes.bound (.const ck' nl') η
                  exact ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩
                | «inductive» ι =>
                  have h0 := P.denotes.bound (.inductive ι) η
                  simp only [RolesBound] at h0 ⊢
                  split at h0 <;> rename_i hs
                  · simp only [hs, ↓reduceIte]; exact h0
                  · simp only [hs, ↓reduceIte]
                    obtain ⟨hd, hinds, hctors, hrecrs⟩ := h0
                    refine ⟨hd,
                      fun s => let ⟨n, hn⟩ := hinds s; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩,
                      fun s c => let ⟨n, hn⟩ := hctors s c; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩,
                      fun s => let ⟨n, hn⟩ := hrecrs s; ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩⟩
                | quot =>
                  obtain ⟨n, hn⟩ := P.denotes.bound .quot η
                  exact ⟨n, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono n _ hn⟩
              reads := by
                intro r' hr'
                rcases List.mem_append.mp hr' with h1 | h2
                · refine rowReadsT_lift hext ?_ (P.denotes.reads r' h1)
                  intro ι η dec₁ hdec₁
                  refine ⟨dec₁, hdec₁, ?_⟩
                  cases dec₁
                  simp only [IndBlockDecor.map]
                  congr 1; funext s c
                  exact ((Ctx.functor _ _ _).map_id_apply _ _).symm
                · simp only [List.mem_singleton] at h2; subst h2; exact hnewRow
              ctorKind := by
                intro r' hr' ι η s c hco
                rcases List.mem_append.mp hr' with h1 | h2
                · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  exact P.denotes.ctorKind r' h1 η s c hco
                · simp only [List.mem_singleton] at h2; subst h2
                  simp [ρ', Roles.addCoord, r] at hco
              quotName := by
                intro r' hr' η
                rcases List.mem_append.mp hr' with h1 | h2
                · have hne : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                  have hq := P.denotes.quotName r' h1 η
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte]
                  refine ⟨hq.1,
                    fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.1 h;
                      ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩,
                    fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.2.1 h;
                      ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩,
                    fun h => let ⟨fm, eq', hk', hfm⟩ := hq.2.2.2 h;
                      ⟨fm, eq', hk', P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hfm⟩⟩
                · simp only [List.mem_singleton] at h2; subst h2
                  refine ⟨fun h => by simp [ρ', Roles.addCoord, r] at h,
                    fun h => by simp [ρ', Roles.addCoord, r] at h,
                    fun h => by
                      simp only [ρ', Roles.addCoord, r, ↓reduceIte, Option.some.injEq,
                        RoleCoord.quotLift.injEq] at h
                      subst h
                      exact ⟨fam, eqName, rfl, hcoFam'⟩,
                    fun h => by simp [ρ', Roles.addCoord, r] at h⟩
              quotOne := by
                intro r₁ hr₁ r₂ hr₂ qk' fm eq₁ eq₂ hk₁ hk₂
                rcases List.mem_append.mp hr₁ with h1 | h1 <;>
                  rcases List.mem_append.mp hr₂ with h2 | h2
                · exact P.denotes.quotOne r₁ h1 r₂ h2 qk' fm eq₁ eq₂ hk₁ hk₂
                · simp only [List.mem_singleton] at h2; subst h2
                  simp only [r, Kind.quotient.injEq] at hk₂
                  obtain ⟨rfl, rfl, _⟩ := hk₂
                  exact absurd ⟨r₁, hP ▸ h1, eq₁, hk₁⟩ hnoPrior
                · simp only [List.mem_singleton] at h1; subst h1
                  simp only [r, Kind.quotient.injEq] at hk₁
                  obtain ⟨rfl, rfl, _⟩ := hk₁
                  exact absurd ⟨r₂, hP ▸ h2, eq₂, hk₂⟩ hnoPrior
                · simp only [List.mem_singleton] at h1 h2; subst h1; subst h2; rfl
              quotEq := by
                intro r' hr' fm eqN ηQ' hk' hcoQ'
                rcases List.mem_append.mp hr' with h1 | h1
                · have hneQ : r'.name ≠ sig.name := fun heq => hnotMem (heq ▸ List.mem_map_of_mem h1)
                  simp only [ρ', Roles.addCoord, hneQ, ↓reduceIte] at hcoQ'
                  have hcoEq₀ := P.denotes.quotEq r' h1 fm eqN ηQ' hk' hcoQ'
                  simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqN _ hcoEq₀
                · simp only [List.mem_singleton] at h1; subst h1; simp [r] at hk'
              canonicalEq := by
                intro eqN hcan
                obtain ⟨rEq, rRefl, hrEq, hrRefl, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
                  hlenRefl, hkRefl, htyEq, htyRefl⟩ := hcan
                have hrEq₀ : rEq ∈ P.rows := by
                  rcases List.mem_append.mp hrEq with h | h
                  · exact h
                  · simp only [List.mem_singleton] at h; subst h; simp [r] at hkEq
                have hrRefl₀ : rRefl ∈ P.rows := by
                  rcases List.mem_append.mp hrRefl with h | h
                  · exact h
                  · simp only [List.mem_singleton] at h; subst h; simp [r] at hkRefl
                obtain ⟨ηE, hcoE, hblk⟩ := P.denotes.canonicalEq eqN
                  ⟨rEq, rRefl, hrEq₀, hrRefl₀, hnmEq, hlenEq, ⟨rec_, refl_, res_, idx_, hkEq⟩,
                    hlenRefl, hkRefl, htyEq, htyRefl⟩
                exact ⟨ηE, by simpa [Env.Prefix.sigs, roleCoord_map_refl] using hext.coord_mono eqN _ hcoE, hblk⟩
              reserved := {
                nat := fun hmem => by
                  rw [List.map_append, List.mem_append] at hmem
                  rcases hmem with h1 | h2
                  · obtain ⟨natT, zeroT, succT, hN, hZ, hS, hZt, hSt⟩ := P.denotes.reserved.nat h1
                    exact ⟨natT, zeroT, succT,
                      P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hN,
                      P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hZ,
                      P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hS, hZt, hSt⟩
                  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                    exact absurd h2.symm hnotInd.1
                zero := fun hmem => by
                  rw [List.map_append, List.mem_append] at hmem
                  rcases hmem with h1 | h2
                  · obtain ⟨t, ht⟩ := P.denotes.reserved.zero h1
                    exact ⟨t, P.ρ.addCoord_head _ _ hfresh hroleFresh hseed ht⟩
                  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                    exact absurd h2.symm hnotInd.2.1
                succ := fun hmem => by
                  rw [List.map_append, List.mem_append] at hmem
                  rcases hmem with h1 | h2
                  · obtain ⟨t, ht⟩ := P.denotes.reserved.succ h1
                    exact ⟨t, P.ρ.addCoord_head _ _ hfresh hroleFresh hseed ht⟩
                  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                    exact absurd h2.symm hnotInd.2.2.1
                bool := fun hmem => by
                  rw [List.map_append, List.mem_append] at hmem
                  rcases hmem with h1 | h2
                  · obtain ⟨bT, bt, bf, hB, hT, hF, hTt, hFt⟩ := P.denotes.reserved.bool h1
                    exact ⟨bT, bt, bf,
                      P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hB,
                      P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hT,
                      P.ρ.addCoord_head _ _ hfresh hroleFresh hseed hF, hTt, hFt⟩
                  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                    exact absurd h2.symm hnotInd.2.2.2.1
                eq := fun rc hco => by
                  have hne : (`Eq : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.1.symm
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  exact P.denotes.reserved.eq rc hco
                iff := fun rc hco => by
                  have hne : (`Iff : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.1.symm
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  exact P.denotes.reserved.iff rc hco
                nonempty := fun rc hco => by
                  have hne : (`Nonempty : Name) ≠ sig.name := hnotInd.2.2.2.2.2.2.2.2.symm
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  exact P.denotes.reserved.nonempty rc hco
                quot := fun rc hco => by
                  have hne : (`Quot : Name) ≠ sig.name := fun heq => by
                    have h := hfixed (.inl heq.symm)
                    rw [← heq] at h; simp [quotName] at h
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  exact P.denotes.reserved.quot rc hco
                quotMk := fun rc hco => by
                  have hne : (`Quot.mk : Name) ≠ sig.name := fun heq => by
                    have h := hfixed (.inr (.inl heq.symm))
                    rw [← heq] at h; simp [quotName] at h
                  simp only [ρ', Roles.addCoord, hne, ↓reduceIte] at hco
                  obtain ⟨η', rfl, hq⟩ := P.denotes.reserved.quotMk rc hco
                  exact ⟨η', rfl, P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hq⟩
              }
              propProj := P.denotes.propProj
              axioms := fun η =>
                let ⟨r₀, hr₀, hk₀, hco₀, hnd₀, hlen₀, hread₀⟩ := P.denotes.axioms η
                ⟨r₀, List.mem_append_left _ hr₀, hk₀,
                  P.ρ.addCoord_coord _ _ hfresh hroleFresh hseed hco₀, hnd₀, hlen₀,
                  by simpa [Env.Prefix.sigs, expr_map_refl, localTeleMap] using Reads.map hext hread₀⟩
            }
      supported := P.supported }
  | .ind =>
    { ζ := P.ζ
      E := P.E
      pre := P.pre
      wf := P.wf
      rows := P.rows ++ rs
      ρ := P.ρ.addCoord sig.name (.quotInd (quotFamHead P hP hrows (by decide)))
             (quotFresh P hP hrows) (quotRoleFresh_ind P hP hrows) (quotSeedPriv_ind P hP hrows)
      denotes := by exact extendQuot_ind_denotes P hP hrows
      supported := P.supported }

/-! #### Definitional (`rfl`) shape lemmas for `extendQuot` -/

theorem extendQuot_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOfQuot before sig qk rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).rows = P.rows ++ rs := by
  cases qk <;> rfl

theorem extendQuot_type_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .type rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ζ = P.ζ.snoc .quot := rfl

theorem extendQuot_type_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .type rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).E = P.E.snoc (.quot (quotEqHead P hP hrows)) := rfl

theorem extendQuot_type_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .type rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).pre = P.pre.step := rfl

theorem extendQuot_type_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .type rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ρ =
      P.ρ.snocQuotTy (quotEqHead P hP hrows) sig.name (quotFresh P hP hrows) := rfl

theorem extendQuot_type_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .type rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).rows = P.rows ++ rs := rfl

theorem extendQuot_ctor_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ctor rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ζ = P.ζ := rfl

theorem extendQuot_ctor_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ctor rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).E = P.E := rfl

theorem extendQuot_ctor_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ctor rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).pre = P.pre := rfl

theorem extendQuot_ctor_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ctor rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ρ =
      P.ρ.addCoord sig.name (.quotMk (quotFamHead P hP hrows (by decide)))
        (quotFresh P hP hrows) (quotRoleFresh_ctor P hP hrows) (quotSeedPriv_ctor P hP hrows) := rfl

theorem extendQuot_ctor_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ctor rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).rows = P.rows ++ rs := rfl

theorem extendQuot_lift_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .lift rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ζ = P.ζ := rfl

theorem extendQuot_lift_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .lift rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).E = P.E := rfl

theorem extendQuot_lift_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .lift rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).pre = P.pre := rfl

theorem extendQuot_lift_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .lift rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ρ =
      P.ρ.addCoord sig.name (.quotLift (quotFamHead P hP hrows (by decide)))
        (quotFresh P hP hrows) (quotRoleFresh_lift P hP hrows) (quotSeedPriv_lift P hP hrows) := rfl

theorem extendQuot_lift_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .lift rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).rows = P.rows ++ rs := rfl

theorem extendQuot_ind_ζ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ind rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ζ = P.ζ := rfl

theorem extendQuot_ind_E (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ind rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).E = P.E := rfl

theorem extendQuot_ind_pre (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ind rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).pre = P.pre := rfl

theorem extendQuot_ind_ρ (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ind rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).ρ =
      P.ρ.addCoord sig.name (.quotInd (quotFamHead P hP hrows (by decide)))
        (quotFresh P hP hrows) (quotRoleFresh_ind P hP hrows) (quotSeedPriv_ind P hP hrows) := rfl

theorem extendQuot_ind_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOfQuot before sig .ind rs) (ev : ConstCheckEv P sig none false) :
    (extendQuot P hP hrows ev).rows = P.rows ++ rs := rfl

end Model
