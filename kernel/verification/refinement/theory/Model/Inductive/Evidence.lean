module

public import Model.Inductive.Layout
public import Model.Const
public import SessionTheory.Inductive.Evidence

/-!
# Typed evidence of an inductive block

Closing open trees (`OpenTerm.close`, `GenTerm.close`, `exists_fresh_names`), roles over a
family-axiom world (`axPre`, `axRoles`, `axRoles_coord_none`, `axRoles_coord_fam`,
`axRoles_extends`, `Roles.Extends.trans`), the eight reading predicates, and `BlockEv`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead FormerEv EntryEv ExitEv CtorEv PubCtorEv SupportEv
  SupportTyped Qualifies supportThin supportField supportTele supportTeleW
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)

/-! ### 1.3.1 Closing an open tree and fresh private names -/

def SessionHead.close (priv : Nat → Name) : SessionHead → Name
  | .name n => n
  | .priv a => priv a

def OpenTerm.close (priv : Nat → Name) : OpenTerm → Term
  | .bound i => .bound i
  | .free x => .free x
  | .sort l => .sort l
  | .const h us => .const (SessionHead.close priv h) us
  | .app f a => .app (OpenTerm.close priv f) (OpenTerm.close priv a)
  | .lam t b => .lam (OpenTerm.close priv t) (OpenTerm.close priv b)
  | .pi t b => .pi (OpenTerm.close priv t) (OpenTerm.close priv b)
  | .letE t v b => .letE (OpenTerm.close priv t) (OpenTerm.close priv v) (OpenTerm.close priv b)
  | .proj h i s => .proj (SessionHead.close priv h) i (OpenTerm.close priv s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

theorem OpenTerm.close_toOpen (priv : Nat → Name) : ∀ t : Term, OpenTerm.close priv t.toOpen = t
  | .bound _ => rfl
  | .free _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => congrArg₂ Term.app (close_toOpen priv f) (close_toOpen priv a)
  | .lam t b => congrArg₂ Term.lam (close_toOpen priv t) (close_toOpen priv b)
  | .pi t b => congrArg₂ Term.pi (close_toOpen priv t) (close_toOpen priv b)
  | .letE t v b => by
      simp only [Term.toOpen, OpenTerm.close, close_toOpen priv t, close_toOpen priv v,
        close_toOpen priv b]
  | .proj _ _ s => congrArg (Term.proj _ _) (close_toOpen priv s)
  | .natLit _ => rfl
  | .strLit _ => rfl

def GenHead.close (priv : Nat → Name) : GenHead → Name
  | .name n => n
  | .privFam a => priv a
  | .privCtor _ _ => .anonymous
  | .privRec _ => .anonymous

def GenTerm.close (priv : Nat → Name) : GenTerm → Term
  | .bound i => .bound i
  | .free x => .free x
  | .sort l => .sort l
  | .const h us => .const (GenHead.close priv h) us
  | .app f a => .app (GenTerm.close priv f) (GenTerm.close priv a)
  | .lam t b => .lam (GenTerm.close priv t) (GenTerm.close priv b)
  | .pi t b => .pi (GenTerm.close priv t) (GenTerm.close priv b)
  | .letE t v b => .letE (GenTerm.close priv t) (GenTerm.close priv v) (GenTerm.close priv b)
  | .proj h i s => .proj (GenHead.close priv h) i (GenTerm.close priv s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

/-- Closing an open term preserves membership of all universe parameters in `ps`. -/
theorem openTerm_levelsIn_close_iff (priv : Nat → Name) (ps : List Name) :
    ∀ t : OpenTerm, Term.LevelsIn ps (OpenTerm.close priv t) ↔ t.LevelsIn ps
  | .bound _ | .free _ | .natLit _ | .strLit _ | .sort _ | .const _ _ => Iff.rfl
  | .app a b | .lam a b | .pi a b =>
    and_congr (openTerm_levelsIn_close_iff priv ps a) (openTerm_levelsIn_close_iff priv ps b)
  | .letE t v b =>
    and_congr (openTerm_levelsIn_close_iff priv ps t)
      (and_congr (openTerm_levelsIn_close_iff priv ps v) (openTerm_levelsIn_close_iff priv ps b))
  | .proj _ _ s => openTerm_levelsIn_close_iff priv ps s

/-- Closing a generated term preserves membership of all universe parameters in `ps`. -/
theorem genTerm_levelsIn_close_iff (priv : Nat → Name) (ps : List Name) :
    ∀ t : GenTerm, Term.LevelsIn ps (GenTerm.close priv t) ↔ t.LevelsIn ps
  | .bound _ | .free _ | .natLit _ | .strLit _ | .sort _ | .const _ _ => Iff.rfl
  | .app a b | .lam a b | .pi a b =>
    and_congr (genTerm_levelsIn_close_iff priv ps a) (genTerm_levelsIn_close_iff priv ps b)
  | .letE t v b =>
    and_congr (genTerm_levelsIn_close_iff priv ps t)
      (and_congr (genTerm_levelsIn_close_iff priv ps v) (genTerm_levelsIn_close_iff priv ps b))
  | .proj _ _ s => genTerm_levelsIn_close_iff priv ps s

private def anonNumBound : List Name → Nat
  | [] => 0
  | .num .anonymous k :: rest => Nat.max (k + 1) (anonNumBound rest)
  | _ :: rest => anonNumBound rest

private theorem anonNumBound_gt : ∀ (xs : List Name) (k : Nat),
    Lean.Name.num .anonymous k ∈ xs → k < anonNumBound xs
  | [], _, h => nomatch h
  | x :: rest, k, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · simp only [anonNumBound]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_left _ _)
    · have ih := anonNumBound_gt rest k hrest
      cases x with
      | anonymous => exact ih
      | str _ _ => exact ih
      | num p n =>
        cases p with
        | anonymous => simp only [anonNumBound]; exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)
        | str _ _ => exact ih
        | num _ _ => exact ih

/-- Fresh injective family of private names avoiding `avoid`. -/
theorem exists_fresh_names (avoid : List Name) :
    ∃ priv : Nat → Name, Function.Injective priv ∧ ∀ a, priv a ∉ avoid := by
  let m := anonNumBound avoid
  refine ⟨fun a => Lean.Name.num .anonymous (m + a), ?_, ?_⟩
  · intro a₁ a₂ h
    injection h with _ hnum
    omega
  · intro a hmem
    have hlt := anonNumBound_gt avoid (m + a) hmem
    omega

/-! ### 1.3.2 Roles over a family-axiom world -/

private theorem head_map_comp_prefix {ζ₀ ζ₁ ζ₂ : Sigs} (p₁ : ζ₀ ⟶ ζ₁) :
    ∀ (p₂ : ζ₁ ⟶ ζ₂) {sig : Sig} (η : Head ζ₀ sig), (η.map p₁).map p₂ = η.map (p₁ ≫ p₂)
  | .refl, _, _ => rfl
  | .step p₂', _, η => congrArg Head.there (head_map_comp_prefix p₁ p₂' η)

theorem Roles.Extends.trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
    {ρ₀ : Roles E₀ pre₀} {ρ₁ : Roles E₁ pre₁} {ρ₂ : Roles E₂ pre₂}
    {e₁ : E₀.as ⟶ E₁.as} {e₂ : E₁.as ⟶ E₂.as}
    (h₁ : Roles.Extends ρ₀ ρ₁ e₁) (h₂ : Roles.Extends ρ₁ ρ₂ e₂) :
    Roles.Extends ρ₀ ρ₂ (e₁ ≫ e₂) where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc₀ hrc₀ := by
    have h1 := h₁.coord_mono n rc₀ hrc₀
    have h2 := h₂.coord_mono n (rc₀.map e₁.sigs) h1
    rw [h2]
    congr 1
    have hhm : ∀ {sig : Sig} (η : Head ζ₀ sig),
        (η.map e₁.sigs).map e₂.sigs = η.map (e₁ ≫ e₂).sigs := fun η => by
      have hs : e₁.sigs ≫ e₂.sigs = (e₁ ≫ e₂).sigs := sigsPrefix_eq _ _
      rw [← hs]
      exact head_map_comp_prefix e₁.sigs e₂.sigs η
    cases rc₀ <;> simp only [RoleCoord.map, hhm]
  indDecor_mono η d hd := by
    have h1 := h₁.indDecor_mono η d hd
    have h2 := h₂.indDecor_mono (η.map e₁.sigs) (d.map e₁) h1
    have hs : e₁.sigs ≫ e₂.sigs = (e₁ ≫ e₂).sigs := sigsPrefix_eq _ _
    have hhead : (η.map e₁.sigs).map e₂.sigs = η.map (e₁ ≫ e₂).sigs := by
      rw [← hs]; exact head_map_comp_prefix e₁.sigs e₂.sigs η
    have hcm : ∀ {ℓ a b : Nat} (Δ : Ctx ζ₀ ℓ a b),
        Ctx.map e₂.sigs (Ctx.map e₁.sigs Δ) = Ctx.map (e₁ ≫ e₂).sigs Δ := by
      intro ℓ a b Δ
      induction Δ with
      | nil => rfl
      | snoc Δ t ih =>
        change (Ctx.map e₂.sigs (Ctx.map e₁.sigs Δ)).snoc ((t.map e₁.sigs).map e₂.sigs) =
          (Ctx.map (e₁ ≫ e₂).sigs Δ).snoc (t.map (e₁ ≫ e₂).sigs)
        rw [ih, ← hs]
        exact congrArg _ ((Expr.functor ℓ _).map_comp_apply e₁.sigs e₂.sigs t).symm
    have htransport : ∀ {η' : Head ζ₂ (.inductive _)} (heq : (η.map e₁.sigs).map e₂.sigs = η')
        (d' : IndBlockDecor E₂ η'),
        d'.ctorPerm = d.ctorPerm →
        (∀ s c, d'.srcFields s c = Ctx.map e₂.sigs (Ctx.map e₁.sigs (d.srcFields s c))) →
        d'.onlyProp = d.onlyProp →
        ρ₂.indDecor η' = some d' →
        ρ₂.indDecor (η.map (e₁ ≫ e₂).sigs) = some (d.map (e₁ ≫ e₂)) := by
      intro η' heq d' hcp hsf hop hdec
      cases hhead.symm.trans heq
      rw [hdec]; congr 1
      cases d'; cases d
      dsimp only [IndBlockDecor.map] at hcp hsf hop ⊢
      subst hcp; subst hop
      congr 1; funext s c; exact (hsf s c).trans (hcm _)
    exact htransport rfl ((d.map e₁).map e₂) rfl (fun _ _ => rfl) rfl h2

section AxRoles

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}

def axPre (pre : Env.Prefix punitEnv E₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    (i : Nat) → (hi : i ≤ k) → Env.Prefix punitEnv (axEnvAux E₀ A i hi)
  | 0, _ => pre
  | i + 1, hi => (axPre pre A i (Nat.le_of_succ_le hi)).step

def axRolesAux {pre : Env.Prefix punitEnv E₀} (ρ : Roles E₀ pre) (A : Fin k → Expr ζ₀ ℓ₀ 0)
    (names : Fin k → Name) (hinj : Function.Injective names) (hfresh : ∀ j, ρ.coord (names j) = none) :
    (i : Nat) → (hi : i ≤ k) →
    { ρ' : Roles (axEnvAux E₀ A i hi) (axPre pre A i hi) //
      ∀ n, ρ.coord n = none → (∀ j : Fin k, j.val < i → names j ≠ n) → ρ'.coord n = none }
  | 0, _ => ⟨ρ, fun _ hn _ => hn⟩
  | i + 1, hi =>
    let prev := axRolesAux ρ A names hinj hfresh i (Nat.le_of_succ_le hi)
    let hfr : prev.1.coord (names ⟨i, hi⟩) = none :=
      prev.2 (names ⟨i, hi⟩) (hfresh _) fun j hj h => by
        have hv := congrArg Fin.val (hinj h); dsimp only at hv; omega
    let ρ' := prev.1.snocConst (.axiom ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i))) (names ⟨i, hi⟩) hfr
    ⟨ρ', fun n hn hne => by
      have hneLast : n ≠ names ⟨i, hi⟩ := fun h => hne ⟨i, hi⟩ (Nat.lt_succ_self i) h.symm
      have hprev := prev.2 n hn fun j hj => hne j (Nat.lt_succ_of_lt hj)
      change (if n = names ⟨i, hi⟩ then _ else (prev.1.coord n).map _) = none
      simp only [hneLast, ↓reduceIte, hprev]; rfl⟩

/-- `ρ` extended by `names j ↦ .const .axiom ℓ₀ (famAxHeadOf ζ₀ ℓ₀ i j)` for `j < i`. -/
def axRoles {pre : Env.Prefix punitEnv E₀} (ρ : Roles E₀ pre) (A : Fin k → Expr ζ₀ ℓ₀ 0)
    (names : Fin k → Name) (hinj : Function.Injective names) (hfresh : ∀ j, ρ.coord (names j) = none)
    (i : Nat) (hi : i ≤ k) : Roles (axEnvAux E₀ A i hi) (axPre pre A i hi) :=
  (axRolesAux ρ A names hinj hfresh i hi).1

theorem axRoles_coord_none {pre : Env.Prefix punitEnv E₀} (ρ : Roles E₀ pre)
    (A : Fin k → Expr ζ₀ ℓ₀ 0) (names : Fin k → Name)
    (hinj : Function.Injective names) (hfresh : ∀ j, ρ.coord (names j) = none)
    (i : Nat) (hi : i ≤ k) (n : Name) (hn : ρ.coord n = none)
    (hne : ∀ j : Fin k, j.val < i → names j ≠ n) :
    (axRoles ρ A names hinj hfresh i hi).coord n = none :=
  (axRolesAux ρ A names hinj hfresh i hi).2 n hn hne

theorem axRoles_coord_fam {pre : Env.Prefix punitEnv E₀} (ρ : Roles E₀ pre)
    (A : Fin k → Expr ζ₀ ℓ₀ 0) (names : Fin k → Name)
    (hinj : Function.Injective names) (hfresh : ∀ j, ρ.coord (names j) = none)
    (i : Nat) (hi : i ≤ k) (j : Fin k) (hj : j.val < i) :
    (axRoles ρ A names hinj hfresh i hi).coord (names j) =
      some (.const .axiom ℓ₀ (famAxHeadOf ζ₀ ℓ₀ i ⟨j.val, hj⟩)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hji : j.val = i
    · have hjEq : j = ⟨i, hi⟩ := Fin.ext hji
      subst hjEq
      simp only [axRoles, axRolesAux, Roles.snocConst, ↓reduceIte, famAxHeadOf, ↓reduceDIte]
      rfl
    · have hne : names j ≠ names ⟨i, hi⟩ := fun h => hji (congrArg Fin.val (hinj h))
      have hjlt : j.val < i := by omega
      have hprev := ih (Nat.le_of_succ_le hi) hjlt
      simp only [axRoles, axRolesAux, Roles.snocConst, hne, ↓reduceIte, famAxHeadOf, hji, ↓reduceDIte]
      change ((axRoles ρ A names hinj hfresh i (Nat.le_of_succ_le hi)).coord (names j)).map _ = _
      rw [hprev]
      rfl

theorem axRoles_extends {pre : Env.Prefix punitEnv E₀} (ρ : Roles E₀ pre)
    (A : Fin k → Expr ζ₀ ℓ₀ 0) (names : Fin k → Name)
    (hinj : Function.Injective names) (hfresh : ∀ j, ρ.coord (names j) = none)
    (i : Nat) (hi : i ≤ k) :
    Roles.Extends ρ (axRoles ρ A names hinj hfresh i hi) (axEnvPrefix E₀ A i hi) := by
  induction i with
  | zero =>
    have hctxRefl : ∀ {ℓ a b : Nat} (Δ : Ctx ζ₀ ℓ a b), Ctx.map Sigs.Prefix.refl Δ = Δ := by
      intro ℓ a b Δ
      induction Δ with
      | nil => rfl
      | snoc Δ t ih =>
        change (Ctx.map Sigs.Prefix.refl Δ).snoc (t.map Sigs.Prefix.refl) = Δ.snoc t
        rw [ih]; exact congrArg (Δ.snoc ·) ((Expr.functor ℓ _).map_id_apply ζ₀ t)
    exact
      { pre_sigs := rfl
        coord_mono := fun _ rc₀ hrc₀ => by
          have hmap : rc₀.map (axEnvPrefix E₀ A 0 hi).sigs = rc₀ := by
            cases rc₀ <;> rfl
          rw [hmap]; exact hrc₀
        indDecor_mono := fun _ d hd => by
          have hmap : d.map (axEnvPrefix E₀ A 0 hi) = d := by
            cases d; unfold IndBlockDecor.map; congr 1; funext s c; exact hctxRefl _
          rw [hmap]; exact hd }
  | succ i ih =>
    have h1 := ih (Nat.le_of_succ_le hi)
    have h2 := Roles.snocConst_extends (axRoles ρ A names hinj hfresh i (Nat.le_of_succ_le hi))
      (.axiom ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i))) (names ⟨i, hi⟩)
      (axRoles_coord_none ρ A names hinj hfresh i (Nat.le_of_succ_le hi) (names ⟨i, hi⟩)
        (hfresh _) fun j hj h => by have hv := congrArg Fin.val (hinj h); dsimp only at hv; omega)
    exact h1.trans h2

end AxRoles

/-! ### 1.3.3 Support helpers, elimination evidence, readings, and `BlockEv` -/

/-- The fields before `g` whose local occurs in the domain of `g`. -/
def directSupportT (fields : List OpenBinderT) (g : Nat) : List Nat :=
  (List.range g).filter fun j => match fields[j]?, fields[g]? with
    | some (x, _), some (_, dom) => dom.freeIn x
    | _, _ => false

theorem mem_directSupportT {fields : List OpenBinderT} {g j : Nat}
    (h : j ∈ directSupportT fields g) : j < g :=
  List.mem_range.mp (List.mem_of_mem_filter h)

/-- The strict transitive support of field `g`, in increasing order. -/
def supportOfT (fields : List OpenBinderT) : Nat → List Nat
  | g => ((directSupportT fields g).attach.flatMap fun ⟨j, hj⟩ =>
      have := mem_directSupportT hj
      j :: supportOfT fields j).dedup.mergeSort (· ≤ ·)
termination_by g => g

/-- The support of field `g` of a public constructor as earlier fields. -/
def supportFinsT (fields : List OpenBinderT) (g : Nat) : List (Fin g) :=
  (supportOfT fields g).filterMap fun j => if hj : j < g then some ⟨j, hj⟩ else none

/-- Field `g` of constructor `c` of member `j` is fixed by the return indices. -/
def BlockSyn.Fixed {b : BlockDecl} (syn : BlockSyn b)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (g : Fin (syn.fields j c).length) : Prop :=
  OpenTermH.free ((syn.fields j c)[g]).1 ∈ (syn.ret j c).spine.2.drop b.params

/-- The elimination evidence of a block (`T/Inductive/Checked.lean:36-47`). -/
def BlockSyn.EliminationEv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ : Nat} {b : BlockDecl} (syn : BlockSyn b)
    (fe : FormerEv E₀ ℓ₀ (b.types.length + syn.registry.length))
    (ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  syn.onlyProp = false →
    (1 < memberCountT b syn.registry → Level.one ≤ fe.level) ∧
    (memberCountT b syn.registry = 1 → Level.one ≤ fe.level ∨
      (∀ j : Fin (memberCountT b syn.registry), ctorsOfT syn.outss j.val = 0) ∨
      ∃ (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val)),
        ctorsOfT syn.outss j.val = 1 ∧
        ∀ g : Fin (syn.fields j c).length,
          syn.Fixed j c g ∨ (ctor j c).u ⟨g.val, by rw [dims]; exact g.isLt⟩ = .zero)

/-- The free map of the opened locals `xs`: the `i`-th local is variable `i`. -/
def localMapT (xs : List Nat) (n : Nat) : Nat → Option (Var n) :=
  fun x => match xs.idxOf? x with
    | some i => if h : i < n then some ⟨i, h⟩ else none
    | none => none

/-- The literal Π domains of the first `n` binders of an open tree. -/
def openPiDoms : Nat → OpenTerm → Option (List OpenTerm)
  | 0, _ => some []
  | n + 1, .pi A B => (openPiDoms n B).map (A :: ·)
  | _ + 1, _ => none

/-- Certified reading of a closed `Term`: both `Reads` at `.all` and `ProjTeleOK`. -/
def CertReads {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as} (ρ : Roles E pre)
    (ps : List Name) (hnd : ps.Nodup) {n m : Nat} (Ξ : LocalContext ζ ps.length n m)
    (φ : Nat → Option (Var n)) (t : Term) (X : Expr ζ ps.length n) : Prop :=
  Reads E .all ρ ps hnd Ξ φ t X ∧ ProjTeleOK E ρ t X

/-- Primary former names of `b`. -/
def primNamesFn (b : BlockDecl) : Fin b.types.length → Name :=
  fun s => (b.types[s]).sig.name

/-- All expanded family names: primary former names followed by `priv a`. -/
def expNamesFn (b : BlockDecl) (syn : BlockSyn b) (priv : Nat → Name) :
    Fin (b.types.length + syn.registry.length) → Name :=
  Fin.append (primNamesFn b) (fun a => priv a.val)

theorem primNamesFn_mem_blockRowNames (b : BlockDecl) (syn : BlockSyn b) (s : Fin b.types.length) :
    primNamesFn b s ∈ blockRowNames b syn := by
  unfold blockRowNames primNamesFn
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨s, rfl⟩

theorem primNamesFn_inj {b : BlockDecl} (hnd : (b.types.map (·.sig.name)).Nodup) :
    Function.Injective (primNamesFn b) := by
  intro s₁ s₂ h
  have h1 : (b.types.map (·.sig.name))[s₁.val]'(by simp) = (b.types[s₁]).sig.name := by simp
  have h2 : (b.types.map (·.sig.name))[s₂.val]'(by simp) = (b.types[s₂]).sig.name := by simp
  have hval := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (h.trans h2.symm))
  exact Fin.ext hval

theorem expNamesFn_inj {b : BlockDecl} {syn : BlockSyn b} {priv : Nat → Name}
    (hnd : (b.types.map (·.sig.name)).Nodup) (hpinj : Function.Injective priv)
    (hpfr : ∀ a, priv a ∉ blockRowNames b syn) :
    Function.Injective (expNamesFn b syn priv) := by
  intro j₁ j₂ h
  cases j₁ using Fin.addCases with
  | left s₁ =>
    cases j₂ using Fin.addCases with
    | left s₂ =>
      simp only [expNamesFn, Fin.append_left] at h
      exact congrArg (Fin.castAdd _) (primNamesFn_inj hnd h)
    | right a₂ =>
      simp only [expNamesFn, Fin.append_left, Fin.append_right] at h
      exact absurd (h ▸ primNamesFn_mem_blockRowNames b syn s₁) (hpfr a₂.val)
  | right a₁ =>
    cases j₂ using Fin.addCases with
    | left s₂ =>
      simp only [expNamesFn, Fin.append_left, Fin.append_right] at h
      exact absurd (h.symm ▸ primNamesFn_mem_blockRowNames b syn s₂) (hpfr a₁.val)
    | right a₂ =>
      simp only [expNamesFn, Fin.append_right] at h
      exact congrArg (Fin.natAdd _) (Fin.ext (hpinj h))

theorem coord_none_of_not_mem_rows (P : Pred) {n : Name} (hn : n ∉ P.rows.map (·.name)) :
    P.ρ.coord n = none := by
  cases h : P.ρ.coord n with
  | none => rfl
  | some rc => exact absurd ((P.denotes.dom n).mp ⟨rc, h⟩) hn

/-- Public family-axiom role map `ρpub` over `fe.pubEnv`. -/
def pubAxRoles (P : Pred) {b : BlockDecl} {syn : BlockSyn b}
    (fe : FormerEv P.E syn.universes.length (b.types.length + syn.registry.length))
    (hprimNd : (b.types.map (·.sig.name)).Nodup)
    (hnamesFresh : ∀ n ∈ blockRowNames b syn, n ∉ P.rows.map (·.name)) :
    Roles fe.pubEnv (axPre P.pre (fun s : Fin b.types.length => fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl _)) :=
  axRoles P.ρ (fun s : Fin b.types.length => fe.A (Fin.castAdd syn.registry.length s))
    (primNamesFn b) (primNamesFn_inj hprimNd)
    (fun s => coord_none_of_not_mem_rows P (hnamesFresh _ (primNamesFn_mem_blockRowNames b syn s)))
    b.types.length (Nat.le_refl _)

/-- Expanded family-axiom role map `ρexp` over `fe.expEnv`. -/
def expAxRoles (P : Pred) {b : BlockDecl} {syn : BlockSyn b}
    (fe : FormerEv P.E syn.universes.length (b.types.length + syn.registry.length))
    (hprimNd : (b.types.map (·.sig.name)).Nodup)
    (priv : Nat → Name) (hprivInj : Function.Injective priv)
    (hprivFresh : ∀ a, priv a ∉ P.rows.map (·.name) ∧ priv a ∉ blockRowNames b syn)
    (hnamesFresh : ∀ n ∈ blockRowNames b syn, n ∉ P.rows.map (·.name)) :
    Roles fe.expEnv (axPre P.pre fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)) :=
  axRoles P.ρ fe.A (expNamesFn b syn priv)
    (expNamesFn_inj hprimNd hprivInj (fun a => (hprivFresh a).2))
    (fun j => by
      cases j using Fin.addCases with
      | left s =>
        simp only [expNamesFn, Fin.append_left]
        exact coord_none_of_not_mem_rows P (hnamesFresh _ (primNamesFn_mem_blockRowNames b syn s))
      | right a =>
        simp only [expNamesFn, Fin.append_right]
        exact coord_none_of_not_mem_rows P (hprivFresh a.val).1)
    (b.types.length + syn.registry.length) (Nat.le_refl _)

section ReadingPreds

variable (P : Pred) {b : BlockDecl} (syn : BlockSyn b)
  (hnd : syn.universes.Nodup) (hprimNd : (b.types.map (·.sig.name)).Nodup)
  (priv : Nat → Name) (hprivInj : Function.Injective priv)
  (hprivFresh : ∀ a, priv a ∉ P.rows.map (·.name) ∧ priv a ∉ blockRowNames b syn)
  (hnamesFresh : ∀ n ∈ blockRowNames b syn, n ∉ P.rows.map (·.name))
  (fe : FormerEv P.E syn.universes.length (b.types.length + syn.registry.length))

def RootReadsT
    (ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j)
    (pubCtor : (s : Fin b.types.length) → Fin ((b.types[s]).ctors.length) → PubCtorEv fe s) : Prop :=
  let ρpub := pubAxRoles P fe hprimNd hnamesFresh
  let ρexp := expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh
  (∀ j, CertReads P.E P.ρ syn.universes hnd .nil (fun _ => none)
      (OpenTerm.close priv (syn.former j)) (fe.A j)) ∧
  ULevel.Denotes syn.universes syn.resultLevel fe.level ∧
  (∀ s c, CertReads fe.pubEnv ρpub syn.universes hnd .nil (fun _ => none)
      (syn.pubRoot s c) (pubCtor s c).ty) ∧
  (∀ j c, CertReads fe.expEnv ρexp syn.universes hnd .nil (fun _ => none)
      (OpenTerm.close priv (syn.expandedRoot j c)) (ctor j c).ty)

def FieldReadsT
    (ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  let ρexp := expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh
  ∀ j c (g : Fin (syn.fields j c).length),
    let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
    let xs := syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst
    let Γ := fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le
    CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx Γ) (localMapT xs (fe.np + g.val))
      (OpenTerm.close priv ((syn.fields j c)[g]).2) ((ctor j c).Φw gc) ∧
    ∃ hu : g.val < (syn.unannotated j c).length,
      CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx Γ) (localMapT xs (fe.np + g.val))
        (OpenTerm.close priv ((syn.unannotated j c)[g.val]'hu)) (teleAt (ctor j c).Φ gc)

def ExitReadsT
    (ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  let ρexp := expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh
  ∀ j c (g : Fin (syn.fields j c).length),
    let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
    let xs := syn.P.map Prod.fst ++ ((syn.fields j c).take g.val).map Prod.fst
    let args := syn.args j c g
    let Γ := fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le
    match syn.exits j c g, (ctor j c).exit gc with
    | .ordinary, .ordinary O _ =>
        CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx Γ) (localMapT xs (fe.np + g.val))
          (OpenTerm.close priv (OpenTermH.bindRaw false args (syn.tails j c g))) O
    | .recursive t idx, .recursive arity Δ t' κ _ _ =>
        args.length = arity ∧
        (match t with | .inl s => s.val | .inr a => b.types.length + a.val) = t'.val ∧
        (∀ (i : Fin arity) (hi : i.val < args.length),
          let Γi := Γ ++ teleTake Δ i.val i.isLt.le
          CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx Γi)
            (localMapT (xs ++ (args.take i.val).map Prod.fst) (fe.np + g.val + i.val))
            (OpenTerm.close priv (args[i.val]'hi).2) (teleAt Δ i)) ∧
        (∀ (i : Fin (fe.nidx t')) (hi : i.val < idx.length),
          CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx (Γ ++ Δ))
            (localMapT (xs ++ args.map Prod.fst) (fe.np + g.val + arity))
            (OpenTerm.close priv (idx[i.val]'hi)) (κ i))
    | _, _ => False

def ReturnReadsT
    (ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j) :
    Prop :=
  let ρexp := expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh
  ∀ j c (i : Fin (fe.nidx j)),
    ∃ hi : i.val < ((syn.ret j c).spine.2.drop b.params).length,
      let Γ := fe.paramsUp (b.types.length + syn.registry.length) ++ (ctor j c).Φ
      CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx Γ)
        (localMapT (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) (fe.np + (ctor j c).nf))
        (OpenTerm.close priv (((syn.ret j c).spine.2.drop b.params)[i.val]'hi)) ((ctor j c).is i)

def PublicReadsT
    (pubCtor : (s : Fin b.types.length) → Fin ((b.types[s]).ctors.length) → PubCtorEv fe s) : Prop :=
  let ρpub := pubAxRoles P fe hprimNd hnamesFresh
  ∀ s c, ∃ doms, openPiDoms (b.params + (pubCtor s c).nf) (syn.pubRoot s c).toOpen = some doms ∧
    ∀ (g : Fin (pubCtor s c).nf), ∃ (hg : b.params + g.val < doms.length) (u : OpenTerm),
      UnannotatesT syn.unaryGadgets syn.binaryGadgets (doms[b.params + g.val]'hg) u ∧
      let Γ := fe.paramsUp b.types.length ++ teleTake (pubCtor s c).Wu g g.isLt.le
      CertReads fe.pubEnv ρpub syn.universes hnd (LocalContext.ofCtx Γ) (fun _ => none)
        (OpenTerm.close priv u) (teleAt (pubCtor s c).Wu g)

def EntryReadsT (entry : (a : Fin syn.registry.length) → EntryEv fe a) : Prop :=
  let ρpub := pubAxRoles P fe hprimNd hnamesFresh
  ∀ a : Fin syn.registry.length,
    let key := (syn.registry[a]).key
    let us := key.rawLevels.map ULevel.ofRaw
    let args := key.abstractedParams.map OpenTerm.ofDExpr
    P.ρ.coord key.containerOcc = some (.ind (entry a).η (entry a).sort) ∧
    (∃ hus : us.length = (entry a).J.nlevels, ∀ i : Fin (entry a).J.nlevels,
      ULevel.Denotes syn.universes (us[i.val]'(by rw [hus]; exact i.isLt)) ((entry a).us i)) ∧
    ∃ hargs : args.length = (entry a).J.nparams, ∀ i : Fin (entry a).J.nparams,
      CertReads fe.pubEnv ρpub syn.universes hnd (LocalContext.ofCtx (fe.paramsUp b.types.length))
        (fun _ => none) (OpenTerm.close priv (args[i.val]'(by rw [hargs]; exact i.isLt))) ((entry a).d i)

def FormerReadsT : Prop :=
  (∃ hP : syn.genP.length = fe.np, ∀ i : Fin fe.np,
    ∀ (hndRec : syn.recUniverses.Nodup) (rLs : Param syn.universes.length → Level syn.recUniverses.length),
      (∀ a : Fin syn.universes.length, ULevel.Denotes syn.recUniverses (.param syn.universes[a]) (rLs a)) →
      ∃ D u,
        CertReads P.E P.ρ syn.recUniverses hndRec
          (LocalContext.ofCtx ((teleTake (closedTele fe.params) i i.isLt.le){rLs}))
          (localMapT ((syn.genP.take i.val).map Prod.fst) (0 + i.val))
          (GenTerm.close priv (syn.genP[i.val]'(by rw [hP]; exact i.isLt)).2) D ∧
        (P.E[(teleTake (closedTele fe.params) i i.isLt.le){rLs}] ⊢
          D ≡ (teleAt (closedTele fe.params) i){rLs} : .sort u)) ∧
  ∀ j : Fin (memberCountT b syn.registry),
    ∃ hI : (syn.genSorts j).indices.length = fe.nidx j, ∀ i : Fin (fe.nidx j),
      ∀ (hndRec : syn.recUniverses.Nodup) (rLs : Param syn.universes.length → Level syn.recUniverses.length),
        (∀ a : Fin syn.universes.length, ULevel.Denotes syn.recUniverses (.param syn.universes[a]) (rLs a)) →
        ∃ D u,
          CertReads P.E P.ρ syn.recUniverses hndRec
            (LocalContext.ofCtx ((fe.params ++ teleTake (fe.indices j) i i.isLt.le){rLs}))
            (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take i.val).map Prod.fst)
              (fe.np + i.val))
            (GenTerm.close priv ((syn.genSorts j).indices[i.val]'(by rw [hI]; exact i.isLt)).2) D ∧
          (P.E[(fe.params ++ teleTake (fe.indices j) i i.isLt.le){rLs}] ⊢
            D ≡ (teleAt (fe.indices j) i){rLs} : .sort u)

def SupportReadsT
    (ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j)
    (pubCtor : (s : Fin b.types.length) → Fin ((b.types[s]).ctors.length) → PubCtorEv fe s)
    (dims_prim_ctors : ∀ s : Fin b.types.length, (b.types[s]).ctors.length = ctorsOfT syn.outss s.val)
    (nf_eq : ∀ s c, (pubCtor s c).nf = (ctor (Fin.castAdd syn.registry.length s) (c.cast (dims_prim_ctors s))).nf)
    (support : ∀ s c, Qualifies fe (fun s => (b.types[s]).ctors.length) s →
      ∀ g, SupportEv fe (ctor (Fin.castAdd syn.registry.length s) (c.cast (dims_prim_ctors s)))
        (pubCtor s c) (nf_eq s c) (fun g => supportFinsT (syn.pubFields s c) g.val) g)
    (inc : ∀ s c (_ : Qualifies fe (fun s => (b.types[s]).ctors.length) s)
      (g : Fin (ctor (Fin.castAdd syn.registry.length s) (c.cast (dims_prim_ctors s))).nf)
      (i : Fin (supportFinsT (syn.pubFields s c) g.val).length),
      Fin (fe.np + (supportFinsT (syn.pubFields s c)
        (supportField fe g ((supportFinsT (syn.pubFields s c) g.val).get i)).val).length) →
        Fin (fe.np + i)) : Prop :=
  let ρpub := pubAxRoles P fe hprimNd hnamesFresh
  let ρexp := expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh
  ∀ s c hq g,
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (dims_prim_ctors s)
    let L := supportFinsT (syn.pubFields s c) g.val
    let expIds := L.filterMap fun i => ((syn.fields j cExp)[i.val]?).map Prod.fst
    let pubIds := L.filterMap fun i => ((syn.pubFields s c)[i.val]?).map Prod.fst
    (∃ x dom, (syn.fields j cExp)[g.val]? = some (x, dom) ∧
      let Γ := fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele fe (support s c hq) (inc s c hq) g
      CertReads fe.expEnv ρexp syn.universes hnd (LocalContext.ofCtx Γ)
        (localMapT (syn.P.map Prod.fst ++ expIds) (fe.np + L.length))
        (OpenTerm.close priv dom) (support s c hq g).dom) ∧
    ∃ x dom, (syn.pubFields s c)[g.val]? = some (x, dom) ∧
      let Γ := fe.paramsUp b.types.length ++ supportTeleW fe (support s c hq) (inc s c hq) g
      CertReads fe.pubEnv ρpub syn.universes hnd (LocalContext.ofCtx Γ)
        (localMapT (syn.P.map Prod.fst ++ pubIds) (fe.np + L.length))
        (OpenTerm.close priv dom) (support s c hq g).domW

end ReadingPreds

/-- Typed check evidence of a safe inductive block over host `P`. -/
structure BlockEv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) : Type where
  universes_nodup : syn.universes.Nodup
  primNames_nodup : (b.types.map (·.sig.name)).Nodup
  priv : Nat → Name
  priv_inj : Function.Injective priv
  priv_fresh : ∀ a, priv a ∉ P.rows.map (·.name) ∧ priv a ∉ blockRowNames b syn
  names_fresh : ∀ n ∈ blockRowNames b syn, n ∉ P.rows.map (·.name)
  fe : FormerEv P.E syn.universes.length (b.types.length + syn.registry.length)
  np_eq : fe.np = b.params
  entry : (a : Fin syn.registry.length) → EntryEv fe a
  entryDecor : (a : Fin syn.registry.length) → IndBlockDecor P.E (entry a).η
  entryDecor_eq : ∀ a, P.ρ.indDecor (entry a).η = some (entryDecor a)
  ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j
  pubCtor : (s : Fin b.types.length) → Fin ((b.types[s]).ctors.length) → PubCtorEv fe s
  dims_idx : ∀ j, fe.nidx j = syn.arity j.val
  dims_ctor : ∀ j c, (ctor j c).nf = (syn.fields j c).length
  dims_pub : ∀ s c, (pubCtor s c).nf = (syn.pubFields s c).length
  dims_prim_ctors : ∀ s : Fin b.types.length, (b.types[s]).ctors.length = ctorsOfT syn.outss s.val
  dims_aux_ctors : ∀ a : Fin syn.registry.length,
    (entry a).J.nctors (entry a).sort = ctorsOfT syn.outss (b.types.length + a.val)
  dims_aux_nf : ∀ (a : Fin syn.registry.length) (c : Fin ((entry a).J.nctors (entry a).sort)),
    (ctor (Fin.natAdd b.types.length a) (c.cast (dims_aux_ctors a))).nf =
      (entry a).J.allCtorArity (.inl (entry a).sort) c
  nf_eq : ∀ s c, (pubCtor s c).nf = (ctor (Fin.castAdd _ s) (c.cast (dims_prim_ctors s))).nf
  support : ∀ s c, Qualifies fe (fun s => (b.types[s]).ctors.length) s →
    ∀ g, SupportEv fe (ctor (Fin.castAdd _ s) (c.cast (dims_prim_ctors s))) (pubCtor s c) (nf_eq s c)
      (fun g => supportFinsT (syn.pubFields s c) g.val) g
  inc : ∀ s c (_ : Qualifies fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (ctor (Fin.castAdd _ s) (c.cast (dims_prim_ctors s))).nf)
    (i : Fin (supportFinsT (syn.pubFields s c) g.val).length),
    Fin (fe.np + (supportFinsT (syn.pubFields s c)
      (supportField fe g ((supportFinsT (syn.pubFields s c) g.val).get i)).val).length) →
      Fin (fe.np + i)
  inc_eq : ∀ s c hq g i v,
    (supportThin (np := fe.np) (supportFinsT (syn.pubFields s c) g.val) i.val i.isLt.le
        (inc s c hq g i v)).val =
      (supportThin (np := fe.np) (supportFinsT (syn.pubFields s c)
        (supportField fe g ((supportFinsT (syn.pubFields s c) g.val).get i)).val)
        _ (Nat.le_refl _) v).val
  supported : ∀ s c hq g, SupportTyped fe (support s c hq) (inc s c hq) g
  reads :
    RootReadsT P syn universes_nodup primNames_nodup priv priv_inj priv_fresh names_fresh fe ctor pubCtor ∧
    FieldReadsT P syn universes_nodup primNames_nodup priv priv_inj priv_fresh names_fresh fe ctor dims_ctor ∧
    ExitReadsT P syn universes_nodup primNames_nodup priv priv_inj priv_fresh names_fresh fe ctor dims_ctor ∧
    ReturnReadsT P syn universes_nodup primNames_nodup priv priv_inj priv_fresh names_fresh fe ctor ∧
    PublicReadsT P syn universes_nodup primNames_nodup priv names_fresh fe pubCtor ∧
    EntryReadsT P syn universes_nodup primNames_nodup priv names_fresh fe entry ∧
    FormerReadsT P syn priv fe
  restrictedReads :
    SupportReadsT P syn universes_nodup primNames_nodup priv priv_inj priv_fresh names_fresh fe ctor
      pubCtor dims_prim_ctors nf_eq support inc
  elimination : syn.EliminationEv fe ctor dims_ctor

end Model
