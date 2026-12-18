module

public import LeapRefinement.Statement.TraceSim

/-!
# Bridging `Model.Answers` and `RowReadsT` to `QueryAnswerHolds` / `InspectAnswerHolds`

Covers both halves of the split clause 3 and assembles the pure M5 trace theorem:
- **Queries (`inferUnder`, `whnfUnder`, `defEqUnder`) at their own post-state `j + 1`:**
  direct instantiation of `Model.Answers` at the flushed state's `Pred` (`P.rows = logical es`),
  using `reads_iff_model` and `typedReads_iff_model`.
- **Row inspections (`getDecl`) at any later `i > j` with `NoRollbackBetween tr iid (j + 1) i`:**
  projects `P_i.denotes.reads` (`RowReadsT`) + `Model.Provenance.{former_extra,recursor_rules_oriented}` to
  `RowMatchesE`, and uses row-name uniqueness across `allRows es` to certify `unsafeFlag ∨ partialFlag`
  for settled flagged declarations.
- **`kernel_sound_of_trace_sim`:** combines `trace_sim_core` with clauses 3a, 3b, 4, and stability.
-/

@[expose] public section

namespace Leap.Statement

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Decl Entry Row Pred K Inv Step RowsOf BlockDecl BlockRows
  Query QueryAnswer Answers logical allRows flaggedNames checkedPrefix)

/-! ### Query-telescope bridges between `Model` and `Statement` -/

/-- `Statement.PeelTeleReads` agrees with `Model.PeelTeleReads` on `(P.E, P.ρ)`.
Proof idea: structural induction on `h`, using `reads_iff_model`. -/
theorem peelTeleReads_iff_model (P : Pred) {ps : List Name} (hnd : ps.Nodup)
    {bs : List (Term ⊕ (Term × Term))} {n m : Nat} {Ξ : LocalContext P.ζ ps.length n m} :
    PeelTeleReads P.E (Roles.ofModel P.ρ) ps bs Ξ ↔ Model.PeelTeleReads P ps hnd bs Ξ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hr ih => exact .snocVar ih ((reads_iff_model hnd).mp hr)
    | snocLet _ ht hv ih =>
      exact .snocLet ih ((reads_iff_model hnd).mp ht) ((reads_iff_model hnd).mp hv)
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hr ih => exact .snocVar ih ((reads_iff_model hnd).mpr hr)
    | snocLet _ ht hv ih =>
      exact .snocLet ih ((reads_iff_model hnd).mpr ht) ((reads_iff_model hnd).mpr hv)

/-- `Statement.LocalTeleWF` agrees with `Model.LocalTeleWF`.
Proof idea: structural induction on `Ξ`. -/
theorem localTeleWF_iff_model {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat} {Ξ : LocalContext ζ ℓ n m} :
    LocalContextWF E Ξ ↔ Model.LocalTeleWF E Ξ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hd ih => exact .snocVar ih ⟨_, hd⟩
    | snocLet _ ht hv ih => exact .snocLet ih ⟨_, ht⟩ hv
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ hd ih => obtain ⟨u, hu⟩ := hd; exact .snocVar ih hu
    | snocLet _ ht hv ih => obtain ⟨u, hu⟩ := ht; exact .snocLet ih hu hv

/-- `Statement.ReturnedDomainsMatch` agrees with `Model.ReturnedDomainsMatch` on `(P.E, P.ρ)`.
Proof idea: structural induction on `h`, using `typedReads_iff_model`. -/
theorem returnedDomainsMatch_iff_model (P : Pred) {ps : List Name} (hnd : ps.Nodup)
    {n m : Nat} {Ξ : LocalContext P.ζ ps.length n m} {doms : List Term} :
    ReturnedDomainsMatch P.E (Roles.ofModel P.ρ) ps Ξ doms ↔
      Model.ReturnedDomainsMatch P ps hnd Ξ doms := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ ht hdq ih => exact .snocVar ih ((typedReads_iff_model hnd).mp ht) hdq
    | snocLet _ ht hdq ih => exact .snocLet ih ((typedReads_iff_model hnd).mp ht) hdq
  · intro h
    induction h with
    | nil => exact .nil
    | snocVar _ ht hdq ih => exact .snocVar ih ((typedReads_iff_model hnd).mpr ht) hdq
    | snocLet _ ht hdq ih => exact .snocLet ih ((typedReads_iff_model hnd).mpr ht) hdq

theorem peelBinders_eq_model (n : Nat) (t : Term) : peelBinders n t = Model.peelBinders n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [peelBinders, Model.peelBinders, ih]

theorem peelPis_eq_model (n : Nat) (t : Term) : peelPis n t = Model.peelPis n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [peelPis, Model.peelPis, ih]

/-! ### Queries at their own post-state (`j + 1`) from `Model.Answers` -/

/-- `Model.Answers es (.infer ps eTree n) (.term resTree)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate `PeelTeleReads`, `LocalTeleWF`,
`ReturnedDomainsMatch`, and `TypedReads` via the `*_iff_model` lemmas. -/
theorem queryAnswerHolds_infer_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : HandleInterp} {iid : InputId} {rawPs : List U32} {e res : U32} {n : Usize}
    {ps : List Name} {eTree resTree : Term}
    (hps : rawPs.mapM m.name = some ps) (he : m.term e = some eTree)
    (hres : m.term res = some resTree)
    (hAns : Answers es (.infer ps eTree n.val) (.term resTree)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.inferUnder iid rawPs e n, .Ok res⟩ := by
  obtain ⟨hnd, hA⟩ := hAns P hP
  refine ⟨ps, eTree, resTree, hps, he, hres, hnd, ?_⟩
  intro bs body hpeel mCtx Ξ hpt hwf
  obtain ⟨piDoms, resBody, e', T, uT, h1, h2, h3, h4, h5, h6⟩ :=
    hA bs body (by rw [← peelBinders_eq_model]; exact hpeel) mCtx Ξ
      ((peelTeleReads_iff_model P hnd).mp hpt) ((localTeleWF_iff_model _).mp hwf)
  exact ⟨piDoms, resBody, e', T, uT, by rw [peelPis_eq_model]; exact h1, (returnedDomainsMatch_iff_model P hnd).mpr h2,
    (typedReads_iff_model hnd).mpr h3, (typedReads_iff_model hnd).mpr h4, h5, h6⟩

/-- `Model.Answers es (.whnf ps eTree n) (.term resTree)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate via `*_iff_model`. -/
theorem queryAnswerHolds_whnf_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : HandleInterp} {iid : InputId} {rawPs : List U32} {e res : U32} {n : Usize}
    {ps : List Name} {eTree resTree : Term}
    (hps : rawPs.mapM m.name = some ps) (he : m.term e = some eTree)
    (hres : m.term res = some resTree)
    (hAns : Answers es (.whnf ps eTree n.val) (.term resTree)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.whnfUnder iid rawPs e n, .Ok res⟩ := by
  obtain ⟨hnd, hA⟩ := hAns P hP
  refine ⟨ps, eTree, resTree, hps, he, hres, hnd, ?_⟩
  intro bs body hpeel mCtx Ξ hpt hwf e' T hr hty
  obtain ⟨lamDoms, resBody, w, h1, h2, h3, h4⟩ :=
    hA bs body (by rw [← peelBinders_eq_model]; exact hpeel) mCtx Ξ
      ((peelTeleReads_iff_model P hnd).mp hpt) ((localTeleWF_iff_model _).mp hwf) e' T ((reads_iff_model hnd).mp hr) hty
  exact ⟨lamDoms, resBody, w, h1, (returnedDomainsMatch_iff_model P hnd).mpr h2,
    (typedReads_iff_model hnd).mpr h3, h4⟩

/-- `Model.Answers es (.defEq ps aTree bTree n) (.flag true)` establishes `QueryAnswerHolds` at `P`
whenever `P.rows = logical es`.
Proof idea: instantiate `hAns P hP` and translate via `*_iff_model`. -/
theorem queryAnswerHolds_defEq_of_model {es : List Entry} {P : Pred} (hP : P.rows = logical es)
    {m : HandleInterp} {iid : InputId} {rawPs : List U32} {a b : U32} {n : Usize}
    {ps : List Name} {aTree bTree : Term}
    (hps : rawPs.mapM m.name = some ps) (ha : m.term a = some aTree)
    (hb : m.term b = some bTree)
    (hAns : Answers es (.defEq ps aTree bTree n.val) (.flag true)) :
    QueryAnswerHolds P.E (Roles.ofModel P.ρ) m ⟨.defEqUnder iid rawPs a b n, .Ok true⟩ := by
  obtain ⟨hnd, hA⟩ := hAns P hP
  refine ⟨ps, aTree, bTree, hps, ha, hb, hnd, ?_⟩
  intro bs₁ body₁ bs₂ body₂ hpeel₁ hpeel₂ mCtx Ξ hpt hwf e₁ e₂ T hr₁ hr₂ ht₁ ht₂
  exact hA bs₁ body₁ (by rw [← peelBinders_eq_model]; exact hpeel₁) mCtx Ξ
    ((peelTeleReads_iff_model P hnd).mp hpt) ((localTeleWF_iff_model _).mp hwf) bs₂ body₂
    (by rw [← peelBinders_eq_model]; exact hpeel₂) e₁ e₂ T ((reads_iff_model hnd).mp hr₁)
    ((reads_iff_model hnd).mp hr₂) ht₁ ht₂

/-- A successful query step flushes and establishes `Answers` at the flushed entries. -/
theorem step_query_answer {k k' : K} {q a} (h : Step k (.query q) (.answer a) k') :
    k' = k.flushed ∧ Answers k.flushed.entries q a := by
  cases h with
  | query _ _ hA => exact ⟨rfl, hA⟩

/-- When every declaration is settled, `settledCount` is the full length. -/
theorem settledCount_of_all {l : List (Decl × Bool)} (h : ∀ p ∈ l, p.2 = true) :
    settledCount l = l.length := by
  unfold settledCount
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.takeWhile_cons_of_pos (by simpa using h x List.mem_cons_self)]
    simp [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- After a successful query step with every declaration settled, the `Pred` at the settled index
denotes the full post-state and the answer holds there. -/
theorem query_pred_rows {k k' : K} {q a} {st' : SettledState} {tids' : List TokenId}
    {chain' : List Pred} (hs : Step k (.query q) (.answer a) k')
    (hall : ∀ p ∈ st'.decls, p.2 = true) (hchain : PredChain k'.entries chain')
    (hsync : AcceptedSync k' tids' st') (hm : settledCount st'.decls < chain'.length) :
    (chain'[settledCount st'.decls]'hm).rows = logical k'.entries ∧ Answers k'.entries q a := by
  obtain ⟨rfl, hA⟩ := step_query_answer hs
  refine ⟨?_, hA⟩
  rw [hchain.rowsAt, List.take_of_length_le]
  have hlen := congrArg List.length hsync.declsEq
  simp only [List.length_map] at hlen
  rw [settledCount_of_all hall, hlen]

/-- For any transcript event `ev` simulated by `ModelEventSim`, `QueryAnswerHolds` holds at the
post-state's `Pred` `(chain (j + 1) ev.input)[m]`.
Proof idea: non-query / error events are `True`; `Ok` query events step via `Step.query`, so
`k (j + 1) ev.input = (k j ev.input).flushed`, `m = (k (j + 1) ev.input).entries.length`,
`P.rows = logical (k (j + 1) ev.input).entries`, and the three `queryAnswerHolds_*_of_model`
lemmas apply directly. -/
theorem queryAnswerHolds_of_modelEventSim {ms : Nat → InputId → HandleInterp} {iid : InputId} {j : Nat}
    {ev : Event} {k k' : K} {tids tids' : List TokenId} {st st' : SettledState}
    {chain' : List Pred}
    (hinput : ev.input = iid)
    (hsim : ModelEventSim ms iid j ev k k' tids tids')
    (hst' : st' = stepSettled ms iid j ev st)
    (hchain : PredChain k'.entries chain')
    (hsync : AcceptedSync k' tids' st') :
    let m := settledCount st'.decls
    let hm : m < chain'.length := by
      have h1 := hsync.settledLeChecked
      have h2 := hchain.lenEq
      omega
    QueryAnswerHolds (chain'[m]'hm).E (Roles.ofModel (chain'[m]'hm).ρ) (ms (j + 1) iid) ev := by
  intro m hm
  obtain ⟨c, ret⟩ := ev
  cases c with
  | whnfUnder iid' rawPs e n =>
    cases ret with
    | Err _ => exact trivial
    | Ok res =>
      simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
      subst hinput
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hs, -⟩ := hsim
      have hall : ∀ p ∈ st'.decls, p.2 = true := by
        subst hst'
        intro p hp
        simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
          List.mem_map] at hp
        obtain ⟨⟨d, b⟩, -, rfl⟩ := hp
        rfl
      obtain ⟨hrows, hA⟩ := query_pred_rows hs hall hchain hsync hm
      exact queryAnswerHolds_whnf_of_model hrows hps h₁ h₂ hA
  | inferUnder iid' rawPs e n =>
    cases ret with
    | Err _ => exact trivial
    | Ok res =>
      simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
      subst hinput
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hs, -⟩ := hsim
      have hall : ∀ p ∈ st'.decls, p.2 = true := by
        subst hst'
        intro p hp
        simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
          List.mem_map] at hp
        obtain ⟨⟨d, b⟩, -, rfl⟩ := hp
        rfl
      obtain ⟨hrows, hA⟩ := query_pred_rows hs hall hchain hsync hm
      exact queryAnswerHolds_infer_of_model hrows hps h₁ h₂ hA
  | defEqUnder iid' rawPs a b n =>
    cases ret with
    | Err _ => exact trivial
    | Ok flag =>
      cases flag with
      | false => exact trivial
      | true =>
        simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
        subst hinput
        simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
        obtain ⟨ps, t₁, t₂, hps, h₁, h₂, hs, -⟩ := hsim
        have hall : ∀ p ∈ st'.decls, p.2 = true := by
          subst hst'
          intro p hp
          simp only [stepSettled, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte,
            List.mem_map] at hp
          obtain ⟨⟨d, b⟩, -, rfl⟩ := hp
          rfl
        obtain ⟨hrows, hA⟩ := query_pred_rows hs hall hchain hsync hm
        exact queryAnswerHolds_defEq_of_model hrows hps h₁ h₂ hA
  | _ => exact trivial

/-! ### Row inspections (`getDecl`) at any later `i` via `RowReadsT` -/

/-- Every row installed for a flagged declaration (`Decl.safe d = false`) carries
`unsafeFlag = true ∨ partialFlag = true`.
Proof idea: case split on `d` in `RowsOf`; safe arms contradict `hflag`, single/mutual flagged
arms set `unsafeFlag` or `partialFlag`, and unsafe inductive blocks use `BlockRows.flagged_rows`. -/
theorem flagged_row_of_rowsOf {before : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf before d rs) (hflag : Decl.safe d = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true := by
  intro r hr
  by_contra hcon
  have hs : r.unsafeFlag = false ∧ r.partialFlag = false := by
    cases hu : r.unsafeFlag <;> cases hp : r.partialFlag <;> simp_all
  rw [entry_safe_of_safe_row hrows hr hs] at hflag
  cases hflag

/-- Every model step other than a successful rollback keeps all installed rows. -/
theorem step_allRows_mono {k k' : K} {c : Model.Call} {o : Model.Outcome} (hs : Step k c o k')
    (hno : ¬ (c = .rollback ∧ o = .ok)) : ∀ r ∈ allRows k.entries, r ∈ allRows k'.entries := by
  have hfl : ∀ r ∈ allRows k.entries, r ∈ allRows k.flushed.entries := by
    intro r hr
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
    exact List.mem_flatMap.mpr ⟨{ e with checked := true }, List.mem_map_of_mem he, hre⟩
  cases hs
  all_goals first
    | exact fun r h => h
    | exact hfl
    | exact absurd ⟨rfl, rfl⟩ hno
    | (intro r hr
       obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
       exact List.mem_flatMap.mpr ⟨e, List.mem_append_left _ he, hre⟩)

/-- Every simulated event other than an `Ok` rollback of `iid` leaves `iid`'s state unchanged or takes
a model step other than a successful rollback. -/
theorem modelEventSim_step {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} (hsim : ModelEventSim ms iid i ev k k' tids tids')
    (hno : ¬ ∃ tid, ev = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩) :
    k' = k ∨ ∃ c o, Step k c o k' ∧ ¬ (c = .rollback ∧ o = .ok) := by
  obtain ⟨c, ret⟩ := ev
  by_cases hT : Call.targetInput c = some iid
  swap
  · simp only [ModelEventSim, ne_eq, hT, not_false_eq_true, ↓reduceIte] at hsim
    obtain ⟨rfl, -⟩ := hsim
    exact .inl rfl
  have keep : ∀ {c' : Model.Call} {o : Model.Outcome}, Step k c' o k' → ¬ (c' = .rollback ∧ o = .ok) →
      k' = k ∨ ∃ c o, Step k c o k' ∧ ¬ (c = .rollback ∧ o = .ok) := fun hs hn => .inr ⟨_, _, hs, hn⟩
  cases c with
  | newInput t => simp [Call.targetInput] at hT
  | mkStrName iid' p str | mkNumName iid' p n | level iid' u | node iid' e | viewOp iid' op
  | releaseCheckingMemory iid' | takeRelease iid' | inspect iid' op =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    unfold ModelEventSim at hsim
    simp only [Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
    first
      | (obtain ⟨rfl, -⟩ := hsim; exact .inl rfl)
      | (split at hsim <;> first
          | contradiction
          | (obtain ⟨rfl, -⟩ := hsim; exact .inl rfl))
  | declare iid' raw =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok u =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, -, -, hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨⟨_, hst⟩, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | flush iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret <;>
    · simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | whnfUnder iid' ps e n | inferUnder iid' ps e n | defEqUnder iid' ps e₁ e₂ n =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok res =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, _, _, -, -, -, hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨⟨_, hst⟩, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | checkpoint iid' =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret <;>
    · simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | commitCheckpoint iid' tid =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok u =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨_, -, hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨h, -⟩; cases h)
  | rollbackCheckpoint iid' tid =>
    simp only [Call.targetInput, Option.some.injEq] at hT
    subst iid'
    cases ret with
    | Ok u =>
      cases u
      exact absurd ⟨tid, rfl⟩ hno
    | Err err =>
      simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte] at hsim
      obtain ⟨hst, -⟩ := hsim
      exact keep hst (by rintro ⟨-, h⟩; cases h)

/-- Every simulated event other than an `Ok` rollback of `iid` keeps all installed rows of `iid`. -/
theorem modelEventSim_allRows {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat} {ev : Event}
    {k k' : K} {tids tids' : List TokenId} (hsim : ModelEventSim ms iid i ev k k' tids tids')
    (hno : ¬ ∃ tid, ev = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩) :
    ∀ r ∈ allRows k.entries, r ∈ allRows k'.entries := by
  rcases modelEventSim_step hsim hno with rfl | ⟨_, _, hs, hn⟩
  · exact fun _ h => h
  · exact step_allRows_mono hs hn

/-- A model step from a failed state other than a successful rollback keeps the state failed and its
entries unchanged. -/
theorem step_failed_frozen {k k' : K} {c : Model.Call} {o : Model.Outcome} (hs : Step k c o k')
    (hf : k.failed = true) (hno : ¬ (c = .rollback ∧ o = .ok)) :
    k'.failed = true ∧ k'.entries = k.entries := by
  cases hs with
  | other | refusedBefore | rollbackRefused => exact ⟨hf, rfl⟩
  | declareRefused | flushRefused | refusedInFlush => exact ⟨rfl, rfl⟩
  | rollback _ => exact absurd ⟨rfl, rfl⟩ hno
  | declareIdentical h | declareNow h | declareDeferred h | flush h | query h | checkpoint h
  | commit h | refusedAfter _ _ h =>
    rw [hf] at h
    cases h

/-- Every simulated event other than an `Ok` rollback of `iid` keeps a failed state failed with its
entries unchanged. -/
theorem modelEventSim_failed_frozen {ms : Nat → InputId → HandleInterp} {iid : InputId} {i : Nat}
    {ev : Event} {k k' : K} {tids tids' : List TokenId}
    (hsim : ModelEventSim ms iid i ev k k' tids tids')
    (hno : ¬ ∃ tid, ev = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩) (hf : k.failed = true) :
    k'.failed = true ∧ k'.entries = k.entries := by
  rcases modelEventSim_step hsim hno with rfl | ⟨_, _, hs, hn⟩
  · exact ⟨hf, rfl⟩
  · exact step_failed_frozen hs hf hn

/-- Without a rollback on `iid` between `i₀` and `i`, every row in `allRows (k i₀ iid).entries`
remains in `allRows (k i iid).entries`.
Proof idea: induction on `i - i₀`; every non-rollback `Model.Step` either keeps `entries` with
identical `(decl, rows)` (`flushed`, `refused*`, `checkpoint`, `commit`, `declareIdentical`,
`other`) or appends an entry (`declareNow`, `declareDeferred`). -/
theorem allRows_subset_of_noRollback {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {i₀ i : Nat} {iid : InputId} (hle : i₀ ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid i₀ i) :
    ∀ r ∈ allRows (k i₀ iid).entries, r ∈ allRows (k i iid).entries := by
  induction i, hle using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j hle ih =>
    intro r hr
    have hj : j < tr.length := by omega
    have ih' := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega)) r hr
    have hev : tr[j]? = some tr[j] := List.getElem?_eq_getElem hj
    refine modelEventSim_allRows (hstep j tr[j] iid hev) ?_ r ih'
    rintro ⟨tid, htid⟩
    exact hno j tr[j] hle (by omega) hev (by rw [htid]; rfl) (by rw [htid]; trivial)

/-- A recursor role denotes its public head at the row's own universe parameters. -/
theorem denote_recr_ownLevels {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} (idx : ι.SortIdx) {dec : IndBlockDecor E η}
    (hdec : ρ.indDecor η = some dec) {n : Nat}
    (hps : n = if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :
    ρ.denote (.recr η idx) (ownLevels n) = some (recrHeadSpecWithPerm E η idx
      (fun j => if hop : dec.onlyProp then
          .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
        else
          .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩)
      (if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hps; omega⟩) dec).term := by
  by_cases hop : dec.onlyProp
  · have hn : n = ι.nlevels := by simpa [hop] using hps
    subst hn
    have hl : listToFinFun (ownLevels ι.nlevels) ι.nlevels = some Level.param := by
      unfold listToFinFun
      simp only [(ownLevels_spec _).1, ↓reduceDIte]
      exact congrArg some (ownLevels_spec _).2
    simp only [Roles.denote, hdec, hop, ↓reduceIte, hl, ↓reduceDIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
  · have hn : n = ι.nlevels + 1 := by simpa [hop] using hps
    subst hn
    have hown : ownLevels (ι.nlevels + 1) =
        .param 0 :: (List.finRange ι.nlevels).map (fun i => .param i.succ) := by
      simp [ownLevels, List.finRange_succ]
    have hl : listToFinFun ((List.finRange ι.nlevels).map
        (fun i => (.param i.succ : Level (ι.nlevels + 1)))) ι.nlevels =
        some (fun i => .param i.succ) := by
      unfold listToFinFun
      simp
    simp only [Roles.denote, hdec, hop, ↓reduceIte, hown, hl, ↓reduceDIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Bool.false_eq_true]
    rfl

/-- Every row `row ∈ P.rows` of a `Pred` denoting an invariant history `es` with provenance and
realizing `es.map (·.decl)` matches `(P.E, P.ρ)` via `RowMatchesE`.
Proof idea:
- `P.denotes.safe` gives `unsafeFlag = false ∧ partialFlag = false`;
- `P.denotes.reads` gives `RowReadsT P.E P.ρ row`, upgraded to `TypedReads` via `Reads.coherent P.wf`;
- `.axiom`/`.definition`/`.opaque` get `rc = .const ...` from `hreal.kinds` on the owning entry in `es`
  (via `Inv.rows` + `allRows_names_nodup`);
- `.former` gets `nst = ι.nnested` and `all[s']` from `Model.Provenance.former_extra hprov`;
- `.ctor` gets `row.params.length = ι.nlevels` from `RowReadsT`'s `hHeadTy` at `ownLevels`;
- `.recursor` gets `E[.nil] ⊢ A ≡ (recrHeadSpecWithPerm ...).type : .sort u` from `hHeadTy` +
  `Defeq.uniqTy`, and rule ordering + `OrientedRuleRhs` from `Model.Provenance.recursor_rules_oriented hprov`;
- `.quotient` gets `rc = quotRole η qk` directly from `RowReadsT`. -/
theorem rowMatchesE_of_pred {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {P : Pred} (hP : P.rows = logical es) (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl)))
    {row : Row} (hmem : row ∈ P.rows)
    {rc : RoleCoord (ζ := P.ζ)} (hrc : (Roles.ofModel P.ρ).coord row.name = some rc) :
    RowMatchesEnv P.E (Roles.ofModel P.ρ) row rc := by
  have hflags := P.denotes.safe row hmem
  have hrowsT := P.denotes.reads row hmem
  have hmem₀ := hmem
  rw [hP] at hmem
  simp only [logical, List.mem_filter, List.mem_flatMap] at hmem
  obtain ⟨⟨⟨d, rs, chk, sp⟩, he, hre⟩, -⟩ := hmem
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he
  have hrows : RowsOf (es.take i) d rs := h.rows i _ (hei ▸ List.getElem?_eq_getElem hi)
  have hdmem : d ∈ es.map (·.decl) := List.mem_map.mpr ⟨_, he, rfl⟩
  have hsd : Decl.safe d = true := entry_safe_of_safe_row hrows hre hflags
  have hsig : ∀ sig, Decl.sigs d = [sig] → sig ∈ Decl.sigs d := fun sig h => by simp [h]
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨-, -, -, rfl⟩ := hrows
      simp only [List.mem_singleton] at hre
      subst hre
      obtain ⟨hnd, A, hh, u, hty, -, hhead, hhty, -⟩ := hreal.declared _ hdmem hsd sig (hsig sig rfl)
      obtain ⟨η, hk⟩ := hreal.kinds _ hdmem hsd
      obtain rfl := Option.some.inj (hrc.symm.trans hk)
      exact ⟨rfl, rfl, hnd, A, hh, u, hty, hhead, hhty, η, rfl⟩
    · simp [Decl.safe] at hsd
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨-, -, -, rfl⟩ := hrows
      simp only [List.mem_singleton] at hre
      subst hre
      obtain ⟨hnd, A, hh, u, hty, -, hhead, hhty, hval⟩ := hreal.declared _ hdmem hsd sig (hsig sig rfl)
      obtain ⟨η, hk⟩ := hreal.kinds _ hdmem hsd
      obtain rfl := Option.some.inj (hrc.symm.trans hk)
      obtain ⟨w, hw, hdef⟩ := hval v true rfl
      exact ⟨rfl, rfl, hnd, A, hh, u, hty, hhead, hhty, η, w, rfl, hw, hdef rfl⟩
    all_goals simp [Decl.safe] at hsd
  | «theorem» sig v =>
    obtain ⟨-, -, -, rfl⟩ := hrows
    simp only [List.mem_singleton] at hre
    subst hre
    obtain ⟨hnd, A, hh, u, hty, -, hhead, hhty, -⟩ := hreal.declared _ hdmem hsd sig (hsig sig rfl)
    obtain ⟨η, hk⟩ := hreal.kinds _ hdmem hsd
    obtain rfl := Option.some.inj (hrc.symm.trans hk)
    exact ⟨rfl, rfl, hnd, A, hh, u, hty, hhead, hhty, η, rfl⟩
  | «opaque» sig v u =>
    cases u
    · obtain ⟨-, -, -, rfl⟩ := hrows
      simp only [List.mem_singleton] at hre
      subst hre
      obtain ⟨hnd, A, hh, u, hty, -, hhead, hhty, -⟩ := hreal.declared _ hdmem hsd sig (hsig sig rfl)
      obtain ⟨η, hk⟩ := hreal.kinds _ hdmem hsd
      obtain rfl := Option.some.inj (hrc.symm.trans hk)
      exact ⟨rfl, rfl, hnd, A, hh, u, hty, hhead, hhty, η, rfl⟩
    · simp [Decl.safe] at hsd
  | quotient sig qk =>
    obtain ⟨fam, mk, eqn, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hrows
    simp only [List.mem_singleton] at hre
    subst hre
    obtain ⟨hnd, A, hh, u, hty, -, hhead, hhty, -⟩ := hreal.declared _ hdmem hsd sig (hsig sig rfl)
    obtain ⟨η, hk⟩ := hreal.kinds _ hdmem hsd
    obtain rfl := Option.some.inj (hrc.symm.trans hk)
    exact ⟨rfl, rfl, hnd, A, hh, u, hty, hhead, hhty, η, rfl⟩
  | «inductive» np types =>
    obtain ⟨hnd, A, hh, u, hty, -, hhead, hhty, -⟩ :=
      declared_of_rowReadsT_no_val P (sig := ⟨row.name, row.params, row.type⟩) hrowsT rfl rfl rfl
    obtain ⟨rc', _, _, _, hc, _, _, _, hden, _, hfor, hctor, hrec, _⟩ := hrowsT
    obtain rfl : rc = rc' := Option.some.inj (hrc.symm.trans hc)
    rcases (show BlockRows _ _ _ rs from hrows).kinds row hre with
      ⟨_, _, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, hk⟩
    · obtain ⟨ι, η, s, -, rfl, -, hnp, hni, -, ⟨hct, hctc⟩, -, -, -, ⟨hEq, -⟩⟩ :=
        hfor _ _ _ _ _ _ _ _ _ hk
      obtain ⟨hnst, ha, hac⟩ := Model.Provenance.former_extra hprov hmem₀ hk hc
      refine ⟨hflags.1, hflags.2, hnd, A, hh, u, hty, hhead, hhty, ?_⟩
      rw [hk]
      exact ⟨ι, η, s, rfl, hEq.symm, hnp, hni, hnst, hct, fun c => hctc c.val c.isLt, ha, hac⟩
    · obtain ⟨ι, η, s, c, rfl, hind, hnp, hnf, -⟩ := hctor _ _ _ hk
      obtain ⟨t, ht, -⟩ := hden (ownLevels row.params.length) (ownLevels_spec _).1
      have hlen : row.params.length = ι.nlevels := by
        by_contra hne
        rw [← (ownLevels_spec row.params.length).1] at hne
        cases hd : P.ρ.indDecor η <;> simp [Model.Roles.denote, hd, listToFinFun, hne] at ht
      refine ⟨hflags.1, hflags.2, hnd, A, hh, u, hty, hhead, hhty, ?_⟩
      rw [hk]
      exact ⟨ι, η, s, c, rfl, hind, hlen, hnp, hnf⟩
    · obtain ⟨ι, η, idx, dec, hps, rfl, hdec, -, hnp, hni, hnm, hnmin, -, hrules⟩ :=
        hrec _ _ _ _ _ _ _ hk
      obtain ⟨hlen, hW⟩ := Model.Provenance.recursor_rules_oriented hprov hmem₀ hk hc hdec
      have hT := Model.Provenance.recursor_head_typed hprov hmem₀ hk hc hdec hps
      have hsub : ∀ e : Expr P.ζ row.params.length 0,
          e.subst (LocalContext.nil : LocalContext P.ζ row.params.length 0 0).letSubst = e :=
        fun e => Expr.subst_closed (n := 0) e _
      have hΓ : P.E[(LocalContext.nil : LocalContext P.ζ row.params.length 0 0).toCtx] ⊢ ok :=
        Tele.Forall.nil
      refine ⟨hflags.1, hflags.2, hnd, A, hh, u, hty, hhead, hhty, ?_⟩
      rw [hk]
      refine ⟨ι, η, idx, dec, hps, rfl, hdec, hnp, hni, hnm, hnmin, ?_⟩
      intro ls l
      refine ⟨?_, hlen, fun c => ?_⟩
      · have hden := denote_recr_ownLevels (Roles.ofModel P.ρ) idx hdec hps
        simp only [Roles.head, Roles.ofModel, hc, Option.bind_eq_bind, Option.bind_some] at hhead
        have hhH : hh = (recrHeadSpecWithPerm P.E η idx ls l dec).term :=
          Option.some.inj (hhead.symm.trans hden)
        subst hhH
        have hA : P.E[.nil] ⊢ A : .sort u := by
          have h := hty.2.1
          rw [hsub] at h
          exact h
        obtain ⟨l', hAH⟩ := TypeEq.sort_uniq P.wf hΓ (Defeq.uniqTy P.wf hΓ hhty hT)
        exact Defeq.retype P.wf hΓ hAH hA
      · intro rule c'
        obtain ⟨hnf, hcoord, horient⟩ := hW c
        obtain ⟨c₀, rhs₀, -, hcoord₀, hread₀, -, htyp₀, hredex₀⟩ :=
          hrules rule (List.getElem_mem c.isLt)
        have hcc : c₀ = c' := by
          cases idx with
          | inl s =>
            have h₀ : P.ρ.coord rule.ctor = some (.ctor η s c₀) := hcoord₀
            have h₁ : P.ρ.coord rule.ctor = some (.ctor η s (c'.cast rfl)) := hcoord
            have h := Option.some.inj (h₀.symm.trans h₁)
            injection h
          | inr a =>
            have h := Option.some.inj (hcoord₀.1.symm.trans hcoord)
            injection h with _ _ _ h3
            exact Fin.ext (show c₀.val = c.val by simpa using congrArg Fin.val h3)
        subst hcc
        have hrd : Reads P.E (Roles.ofModel P.ρ) row.params .nil rule.rhs rhs₀ :=
          (reads_iff_model hnd).mpr hread₀
        refine ⟨hnf, ?_, horient, rhs₀, ⟨hrd, by rw [hsub]; exact htyp₀, fun r' h2 => ?_⟩,
          hredex₀⟩
        · cases idx <;> exact hcoord
        · exact Reads.coherent P.wf hnd hΓ hrd h2 (by rw [hsub]; exact htyp₀)
  | mutualDefs defs sf => simp [Decl.safe] at hsd

/-- Without a rollback on `iid` between `i₀` and `i`, a failed state of `iid` stays failed with its
entries unchanged. -/
theorem entries_frozen_of_noRollback {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {i₀ i : Nat} {iid : InputId} (hle : i₀ ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid i₀ i) (hf : (k i₀ iid).failed = true) :
    (k i iid).failed = true ∧ (k i iid).entries = (k i₀ iid).entries := by
  induction i, hle using Nat.le_induction with
  | base => exact ⟨hf, rfl⟩
  | succ j hle ih =>
    have hj : j < tr.length := by omega
    obtain ⟨hf', he'⟩ := ih (by omega) (fun kk ev hk1 hk2 => hno kk ev hk1 (by omega))
    have hev : tr[j]? = some tr[j] := List.getElem?_eq_getElem hj
    have hnr : ¬ ∃ tid, tr[j] = ⟨.rollbackCheckpoint iid tid, .Ok ()⟩ := by
      rintro ⟨tid, htid⟩
      exact hno j tr[j] hle (by omega) hev (by rw [htid]; rfl) (by rw [htid]; trivial)
    obtain ⟨hf'', he''⟩ := modelEventSim_failed_frozen (hstep j tr[j] iid hev) hnr hf'
    exact ⟨hf'', he''.trans he'⟩

/-- `getDecl` answer stability, live case: if `iid` was not failed at the `getDecl` call `j`, an
installed row named `nm` existed at `j`; without a rollback it stays installed up to `i`, where row
names are distinct, so every row named `nm` at `i` is that row. -/
theorem getDecl_rows_stable_live {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid (j + 1) i) (hinv : Inv (k i iid))
    (hkeq : k (j + 1) iid = k j iid) {row : Row} {nm : Name}
    (hin : ∀ r ∈ allRows (k j iid).entries, r.name = nm → row = eraseQuotMetaRow r)
    (hex : ∃ r ∈ allRows (k j iid).entries, r.name = nm) :
    ∀ r ∈ allRows (k i iid).entries, r.name = nm → row = eraseQuotMetaRow r := by
  obtain ⟨r₀, hr₀, hn₀⟩ := hex
  have hr₀i : r₀ ∈ allRows (k i iid).entries :=
    allRows_subset_of_noRollback hstep hji hi hno r₀ (by rw [hkeq]; exact hr₀)
  intro r hr hn
  obtain rfl : r = r₀ :=
    List.inj_on_of_nodup_map (allRows_names_nodup (inv_entries hinv)) hr hr₀i (hn.trans hn₀.symm)
  exact hin r hr₀ hn₀

/-- `getDecl` answer stability, failed case: if `iid` was failed at the `getDecl` call `j`, its entries
are unchanged up to `i` without a rollback, so the call's agreement with every row named `nm`
carries over. -/
theorem getDecl_rows_stable_failed {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid (j + 1) i)
    (hkeq : k (j + 1) iid = k j iid) (hf : (k j iid).failed = true) {row : Row} {nm : Name}
    (hin : ∀ r ∈ allRows (k j iid).entries, r.name = nm → row = eraseQuotMetaRow r) :
    ∀ r ∈ allRows (k i iid).entries, r.name = nm → row = eraseQuotMetaRow r := by
  rw [(entries_frozen_of_noRollback hstep hji hi hno (by rw [hkeq]; exact hf)).2, hkeq]
  exact hin

/-- `getDecl` answer stability: a `getDecl` answer at `j` agrees with every row named `nm` installed
at any later `i` without a rollback in between. -/
theorem getDecl_rows_stable {tr : Transcript} {ms : Nat → InputId → HandleInterp}
    {k : Nat → InputId → K} {tids : Nat → InputId → List TokenId}
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid))
    {j i : Nat} {iid : InputId} (hji : j + 1 ≤ i) (hi : i ≤ tr.length)
    (hno : NoRollbackBetween tr iid (j + 1) i) (hinv : Inv (k i iid))
    (hkeq : k (j + 1) iid = k j iid) {row : Row} {nm : Name}
    (hin : ∀ r ∈ allRows (k j iid).entries, r.name = nm → row = eraseQuotMetaRow r)
    (hex : (k j iid).failed = false → ∃ r ∈ allRows (k j iid).entries, r.name = nm) :
    ∀ r ∈ allRows (k i iid).entries, r.name = nm → row = eraseQuotMetaRow r := by
  cases hf : (k j iid).failed
  · exact getDecl_rows_stable_live hstep hji hi hno hinv hkeq hin (hex hf)
  · exact getDecl_rows_stable_failed hstep hji hi hno hkeq hf hin

/-- `RowMatchesE` ignores the quotient ghost names that `eraseQuotMetaRow` forgets. -/
theorem rowMatchesE_eraseQuotMetaRow {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {row : Row}
    {rc : RoleCoord (ζ := ζ)} (h : RowMatchesEnv E ρ row rc) :
    RowMatchesEnv E ρ (eraseQuotMetaRow row) rc := by
  obtain ⟨n₀, ps₀, ty₀, kind, u, p⟩ := row
  cases kind <;> exact h

/-- `InspectAnswerHolds` for a `getDecl` event returning `rawRow` decoded to `row ∈ allRows es`,
evaluated at any `P` denoting and realizing a prefix `es.take mIdx` with provenance.
Proof idea:
- If `P.ρ.coord row.name = some rc`, `P.denotes.dom` puts some `row' ∈ P.rows = logical (es.take mIdx)`
  with `row'.name = row.name`; `allRows_names_nodup h` forces `row = eraseQuotMetaRow row'`, so
  `rowMatchesE_of_pred` (on `es.take mIdx` with `hprov` and `hreal`) discharges `RowMatchesE`.
- If `row.name ∈ Decl.primaryNames d` for some flagged `d ∈ ds`, `primaryNames_subset_rowsOf` gives
  `row' ∈ e.rows` with `row'.name = row.name`; `allRows_names_nodup h` forces `row = eraseQuotMetaRow row'`,
  and `flagged_row_of_rowsOf` discharges `row.unsafeFlag = true ∨ row.partialFlag = true`. -/
theorem inspectAnswerHolds_getDecl_of_model {es : List Entry} (h : Inv ⟨es, List.nil, false⟩)
    {mIdx : Nat} {P : Pred} (hP : P.rows = logical (es.take mIdx)) (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ((es.take mIdx).map (·.decl)))
    {m : HandleInterp} {iid : InputId} {rawName : U32} {rawRow : Kernel.env.Decl}
    {nm : Name} {row : Row}
    (hnm : m.name rawName = some nm) (hread : m.readRow rawRow = some row)
    (hnameEq : row.name = nm) (hin : ∀ r ∈ allRows es, r.name = nm → row = eraseQuotMetaRow r) :
    InspectAnswerHolds P.E (Roles.ofModel P.ρ) ((es.take mIdx).map (·.decl)) m
      ⟨.inspect iid (.getDecl rawName), .Ok rawRow⟩ := by
  refine ⟨nm, row, hnm, hread, hnameEq, fun rc hrc => ?_, ?_⟩
  · obtain ⟨row', hrow', rfl⟩ :=
      List.mem_map.mp ((P.denotes.dom nm).mp ⟨rc, hrc⟩)
    have hall : row' ∈ allRows es := by
      rw [hP] at hrow'
      simp only [logical, List.mem_filter, allRows, List.mem_flatMap] at hrow' ⊢
      obtain ⟨⟨e, he, hre⟩, -⟩ := hrow'
      exact ⟨e, List.mem_of_mem_take he, hre⟩
    rw [hin row' hall rfl]
    exact rowMatchesE_eraseQuotMetaRow
      (rowMatchesE_of_pred (inv_take h mIdx) hP hprov hreal hrow' hrc)
  · rintro ⟨d, hd, hflag, hnmd⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    have he' : e ∈ es := List.mem_of_mem_take he
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he'
    have hrows : RowsOf (es.take i) e.decl e.rows := h.rows i _ (hei ▸ List.getElem?_eq_getElem hi)
    obtain ⟨row', hrow', hname'⟩ := List.mem_map.mp (primaryNames_subset_rowsOf hrows nm hnmd)
    have hall : row' ∈ allRows es := List.mem_flatMap.mpr ⟨e, he', hrow'⟩
    rw [hin row' hall hname']
    exact flagged_row_of_rowsOf hrows hflag row' hrow'

/-! ### Top-level pure M5 trace assembly -/

/-- Pure M5 assembly: given a per-event model simulation (`ModelEventSim`) from `K.init` for a
transcript `tr` and handle meanings `ms`, constructs `envAt` satisfying all of `kernel_sound`'s
per-trace clauses (EnvWF, Realizes, clause 3a `InspectAnswerHolds`, clause 3b `QueryAnswerHolds`,
clause 4 per-part `Consistent`, and no-rollback `EnvExtends`).
Proof idea: build `chain` via `trace_sim_core` and define `envAt i hi iid` from
`(chain i iid)[settledCount (acceptedState (tr.take i) ms iid).decls]`:
- `EnvWF`, `Realizes`, clause 4, and stability follow directly as in `envAt_of_trace_sim`;
- clause 3a follows from `ModelEventSim`'s `getDecl` arm, `getDecl_rows_stable`, and
  `inspectAnswerHolds_getDecl_of_model`;
- clause 3b follows from `queryAnswerHolds_of_modelEventSim`. -/
theorem kernel_sound_of_trace_sim (tr : Transcript) (ms : Nat → InputId → HandleInterp)
    (k : Nat → InputId → K) (tids : Nat → InputId → List TokenId)
    (hinit : ∀ iid, k 0 iid = K.init ∧ tids 0 iid = [])
    (hstep : ∀ i ev iid, tr[i]? = some ev →
      ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) :
    ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ : Sigs, Σ E : Env ζ, Roles E),
      (∀ i (hi : i ≤ tr.length) iid,
        let E := (envAt i hi iid).2.1
        let ρ := (envAt i hi iid).2.2
        EnvWF E ∧
        Realizes E ρ (settledDecls (tr.take i) ms iid) ∧
        (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
          InspectAnswerHolds E ρ (settledDecls (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
        (∀ ds', ds'.Sublist (settledDecls (tr.take i) ms iid) →
          DependencyClosed (settledDecls (tr.take i) ms iid) ds' → StandardAxioms ds' →
          ∃ (ζ' : Sigs) (E' : Env ζ') (ρ' : Roles E'),
            EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
      (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
        QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
          (ms (j + 1) ev.input) ev) ∧
      (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
        i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
        EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
          (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  obtain ⟨chain, hTI, hmono⟩ := trace_sim_core tr ms k tids hinit hstep
  have hbound : ∀ i, i ≤ tr.length → ∀ iid,
      settledCount (settledDeclsState (tr.take i) ms iid).decls < (chain i iid).length := by
    intro i hi iid
    obtain ⟨-, -, hc, hs⟩ := hTI i hi iid
    rw [hc.lenEq]; exact Nat.lt_succ_of_le hs.settledLeChecked
  let P : (i : Nat) → i ≤ tr.length → InputId → Pred := fun i hi iid =>
    (chain i iid)[settledCount (settledDeclsState (tr.take i) ms iid).decls]'(hbound i hi iid)
  refine ⟨fun i hi iid => ⟨(P i hi iid).ζ, (P i hi iid).E, Roles.ofModel (P i hi iid).ρ⟩, ?_, ?_, ?_⟩
  · intro i hi iid
    obtain ⟨hinv, hsq, hc, hs⟩ := hTI i hi iid
    have hacc : settledDecls (tr.take i) ms iid =
        ((k i iid).entries.take (settledCount (settledDeclsState (tr.take i) ms iid).decls)).map
          (·.decl) := hs.accepted_eq
    refine ⟨(P i hi iid).wf, ?_, ?_, ?_⟩
    · change Realizes (P i hi iid).E (Roles.ofModel (P i hi iid).ρ) (settledDecls (tr.take i) ms iid)
      rw [hacc]
      exact hc.realizesAt _ (hbound i hi iid)
    · intro j ev hji hev hinput hsince
      change InspectAnswerHolds (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
        (settledDecls (tr.take i) ms iid) (ms (j + 1) iid) ev
      rw [hacc]
      obtain ⟨c, ret⟩ := ev
      cases c with
      | inspect iid' op =>
        cases op with
        | getDecl rawName =>
          cases ret with
          | Err _ => exact trivial
          | Ok rawRow =>
            simp only [Event.input, Call.targetInput, Option.getD_some] at hinput
            subst hinput
            have hsim := hstep j _ iid' hev
            simp only [ModelEventSim, Call.targetInput, ne_eq, not_true_eq_false, ↓reduceIte]
              at hsim
            obtain ⟨hkeq, -, nm, row, hnm, hread, hname, hin, hex⟩ := hsim
            have hno : NoRollbackBetween tr iid' (j + 1) i := hsince
            exact inspectAnswerHolds_getDecl_of_model (inv_entries hinv)
              (hc.rowsAt _ (hbound i hi iid')) (hc.provenanceAt _ (hbound i hi iid'))
              (hc.realizesAt _ (hbound i hi iid')) hnm hread hname
              (getDecl_rows_stable hstep hji hi hno hinv hkeq hin hex)
        | _ => exact trivial
      | _ => exact trivial
    · intro ds' hsub hdep hax
      rw [hacc] at hsub hdep
      refine consistent_of_part (inv_take (inv_entries hinv) _)
        (fun e he => hsq e (List.mem_of_mem_take he)) (fun e he => ?_) hsub hdep hax
      rw [← checkedPrefix_take hs.settledLeChecked] at he
      exact pred_of_mem_takeWhile he
  · intro j hj ev hev
    obtain ⟨-, -, hc, hs⟩ := hTI (j + 1) hj ev.input
    exact queryAnswerHolds_of_modelEventSim rfl (hstep j ev ev.input hev) (acceptedState_succ hev)
      hc hs
  · intro i₀ i hi₀ hi iid hle hnr
    obtain ⟨h1, -, h3⟩ := hmono i₀ i iid hle hi hnr
    obtain ⟨-, -, hc, -⟩ := hTI i hi iid
    have hm₀i : settledCount (settledDeclsState (tr.take i₀) ms iid).decls < (chain i iid).length :=
      lt_of_le_of_lt h1 (hbound i hi iid)
    have heq : P i₀ hi₀ iid =
        (chain i iid)[settledCount (settledDeclsState (tr.take i₀) ms iid).decls]'hm₀i := by
      rw [List.getElem?_eq_getElem (hbound i₀ hi₀ iid), List.getElem?_eq_getElem hm₀i] at h3
      exact Option.some.inj h3
    change EnvExtends (P i₀ hi₀ iid).E (Roles.ofModel (P i₀ hi₀ iid).ρ)
      (P i hi iid).E (Roles.ofModel (P i hi iid).ρ)
    rw [heq]
    exact hc.extends_le h1 (hbound i hi iid)

end Leap.Statement
