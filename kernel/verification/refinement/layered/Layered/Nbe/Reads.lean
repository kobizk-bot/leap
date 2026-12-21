import Layered.Nbe.SlotReading

/-!
# Functionality and Append-Only Monotonicity of Store Readings (`Reads`, `StoreExtends`)

Functionality and append-only monotonicity of store readings (`ReadsVal.neutral_slot`,
`ReadsVal.isNeutral_of_slot`, `EnvRep`, `Rd.*.functional`, `cells_ext`, `Reads.functional`,
`StoreExtends`, `StoreExtends.{refl,trans,lvl,lvls,subst,frameValue,denseFrameValue}`,
`Reads.mono`, `EnvRep.node`) over flat `spine_args`, `CHead.proj`, and `Reads.dense`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement

namespace Layered.Nbe

/-- A neutral reading identifies the tag at the occupied slot. -/
theorem ReadsVal.neutral_slot {R v a slot} (reading : ReadsVal R v a)
    (neutral : a.IsNeutral) (stored : R.s.vals.val[v.val]? = some slot) :
    ∃ head spine, slot.val = .Neutral head spine := by
  cases reading with
  | @neutral _ head spine _ _ raw _ _ =>
    have occupied := congrArg (Option.map nbe.Slot.val) stored
    exact ⟨head, spine, Option.some.inj (occupied.symm.trans raw)⟩
  | _ => cases neutral

/-- A neutral runtime tag identifies a neutral reading. -/
theorem ReadsVal.isNeutral_of_slot {R v a head spine} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Neutral head spine)) : a.IsNeutral := by
  cases reading <;> first | trivial | simp_all

/-- A runtime environment represents a captured environment. -/
abbrev EnvRep (R : Rd) (env : nbe.EnvId) (σ : CEnv) : Prop := Reads R .env env σ

theorem LvlEval.functional {levels : Nat → Option level_ast.Univ} {l u u'}
    (h : LvlEval levels l u) (h' : LvlEval levels l u') : u = u' := by
  induction h generalizing u' with
  | zero h0 =>
    cases h' <;> simp_all
  | param hp =>
    cases h' <;> simp_all
  | succ hs _ ih =>
    cases h' with
    | succ hs' ha' =>
      rw [hs] at hs'; cases hs'; rw [ih ha']
    | _ => simp_all
  | max hm _ _ iha ihb =>
    cases h' with
    | max hm' ha' hb' =>
      rw [hm] at hm'; cases hm'; rw [iha ha', ihb hb']
    | _ => simp_all
  | imax hm _ _ iha ihb =>
    cases h' with
    | imax hm' ha' hb' =>
      rw [hm] at hm'; cases hm'; rw [iha ha', ihb hb']
    | _ => simp_all

theorem LvlEval.mono {levels levels' : Nat → Option level_ast.Univ}
    (ext : ∀ i x, levels i = some x → levels' i = some x) {l u}
    (h : LvlEval levels l u) : LvlEval levels' l u := by
  induction h with
  | zero h0 => exact .zero (ext _ _ h0)
  | param hp => exact .param (ext _ _ hp)
  | succ hs _ ih => exact .succ (ext _ _ hs) ih
  | max hm _ _ iha ihb => exact .max (ext _ _ hm) iha ihb
  | imax hm _ _ iha ihb => exact .imax (ext _ _ hm) iha ihb

private theorem forall₂_functional {α β : Type} {r : α → β → Prop}
    (hf : ∀ {a b c}, r a b → r a c → b = c)
    {xs : List α} {ys zs : List β} (h₁ : List.Forall₂ r xs ys) (h₂ : List.Forall₂ r xs zs) :
    ys = zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; rfl
  | cons hab _ ih =>
    cases h₂ with
    | cons hac ht => exact congrArg₂ List.cons (hf hab hac) (ih ht)

namespace Rd

theorem LvlReads.functional {R : Rd} {l u u'} (h : R.LvlReads l u) (h' : R.LvlReads l u') :
    u = u' :=
  LvlEval.functional h h'

theorem LvlsReads.functional {R : Rd} {l us us'} (h : R.LvlsReads l us)
    (h' : R.LvlsReads l us') : us = us' := by
  obtain ⟨ls, hl, hs⟩ := h
  obtain ⟨ls', hl', hs'⟩ := h'
  rw [hl] at hl'
  cases hl'
  exact forall₂_functional (r := R.LvlReads) (fun h h' => LvlReads.functional h h') hs hs'

theorem SubstReads.functional {R : Rd} {s f f'} (h : R.SubstReads s f)
    (h' : R.SubstReads s f') : f = f' := by
  rcases h with ⟨hs, rfl⟩ | ⟨hs, sb, us, hsb, hus, rfl⟩ <;>
    rcases h' with ⟨hs', rfl⟩ | ⟨hs', sb', us', hsb', hus', rfl⟩
  · rfl
  · exact absurd hs hs'
  · exact absurd hs' hs
  · rw [hsb] at hsb'
    cases hsb'
    rw [LvlsReads.functional hus hus']

theorem SubstOptReads.functional {R : Rd} {s f f'} (h : R.SubstOptReads s f)
    (h' : R.SubstOptReads s f') : f = f' := by
  rcases h with ⟨hs, rfl⟩ | ⟨hs, sb, us, hsb, hus, rfl⟩ <;>
    rcases h' with ⟨hs', rfl⟩ | ⟨hs', sb', us', hsb', hus', rfl⟩
  · rfl
  · exact absurd hs hs'
  · exact absurd hs' hs
  · rw [hsb] at hsb'
    cases hsb'
    rw [LvlsReads.functional hus hus']

theorem NatAt.functional {R : Rd} {i n n'} (h : R.NatAt i n) (h' : R.NatAt i n') : n = n' := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨b', hb', rfl⟩ := h'
  rw [hb] at hb'
  cases hb'
  rfl

end Rd

/-- Two cell lists agreeing in length, in their absent positions and in their
present values are equal. -/
theorem cells_ext {cells cells' : List (Option CVal)} (hl : cells.length = cells'.length)
    (hn : ∀ i : Nat, i < cells.length → (cells[i]? = some none ↔ cells'[i]? = some none))
    (hv : ∀ (i : Nat) (a b : CVal), cells[i]? = some (some a) → cells'[i]? = some (some b) → a = b) :
    cells = cells' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < cells.length
  · have hi' : i < cells'.length := hl ▸ hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
    rcases hc : cells[i] with _ | a <;> rcases hc' : cells'[i] with _ | b
    · rfl
    · have := (hn i hi).mp (by rw [List.getElem?_eq_getElem hi, hc])
      rw [List.getElem?_eq_getElem hi', hc'] at this
      cases this
    · have := (hn i hi).mpr (by rw [List.getElem?_eq_getElem hi', hc'])
      rw [List.getElem?_eq_getElem hi, hc] at this
      cases this
    · rw [hv i a b (by rw [List.getElem?_eq_getElem hi, hc]) (by rw [List.getElem?_eq_getElem hi', hc'])]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A store handle reads as at most one code. -/
theorem Reads.functional {R : Rd} {k h a b} (ha : Reads R k h a) (hb : Reads R k h b) :
    a = b := by
  induction ha with
  | neutral hv _ _ ihh ihs =>
    cases hb with
    | neutral hv' hh hs =>
      rw [hv] at hv'; cases hv'; rw [ihh hh, ihs hs]
    | _ => simp_all
  | lam hv _ ih =>
    cases hb with
    | lam hv' he => rw [hv] at hv'; cases hv'; rw [ih he]
    | _ => simp_all
  | pi hv _ ih =>
    cases hb with
    | pi hv' he => rw [hv] at hv'; cases hv'; rw [ih he]
    | _ => simp_all
  | lamType hv _ _ ihd ihe =>
    cases hb with
    | lamType hv' hd he => rw [hv] at hv'; cases hv'; rw [ihd hd, ihe he]
    | _ => simp_all
  | sort hv hl =>
    cases hb with
    | sort hv' hl' => rw [hv] at hv'; cases hv'; rw [Rd.LvlReads.functional hl hl']
    | _ => simp_all
  | nat hv hn =>
    cases hb with
    | nat hv' hn' => rw [hv] at hv'; cases hv'; rw [Rd.NatAt.functional hn hn']
    | _ => simp_all
  | str hv =>
    cases hb with
    | str hv' => rw [hv] at hv'; cases hv'; rfl
    | _ => simp_all
  | unused hv =>
    cases hb with
    | unused hv' => rfl
    | _ => simp_all
  | rigid _ ih => cases hb with | rigid h => rw [ih h]
  | loc hi _ ih =>
    cases hb with
    | loc hi' h => rw [hi] at hi'; cases hi'; rw [ih h]
  | const hl => cases hb with | const hl' => rw [Rd.LvlsReads.functional hl hl']
  | proj _ ih => cases hb with | proj h => rw [ih h]
  | stuck _ _ ih => cases hb with | stuck h _ => rw [ih h]
  | letVal _ _ ihv iht => cases hb with | letVal hv ht => rw [ihv hv, iht ht]
  | spine hsp hvlen hlen hargs _ ih =>
    cases hb with
    | spine hsp' hvlen' hlen' hargs' hreads' =>
      rw [hsp] at hsp'; cases hsp'
      apply List.ext_getElem (by omega)
      intro i hi hi'
      have h1 := hargs i (by omega)
      have h2 := hargs' i (by omega)
      rw [h1] at h2
      have hveq := Option.some.inj h2
      exact ih i (by omega) (hveq ▸ hreads' i (by omega))
  | root he hf hl hs =>
    cases hb with
    | root he' _ _ hs' =>
      rw [he] at he'; cases he'; rw [Rd.SubstOptReads.functional hs hs']
    | cons he' _ hl' =>
      rw [he] at he'; cases he'; simp_all
    | dense he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
    | frame he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
    | chain he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
  | cons he hf hl hs _ _ iha ihp =>
    cases hb with
    | root he' _ hl' => rw [he] at he'; cases he'; simp_all
    | cons he' _ hl' hs' ha' hp' =>
      rw [he] at he'; cases he'
      have := ihp hp'
      simp only [CEnv.mk.injEq] at this
      rw [Rd.SubstOptReads.functional hs hs', iha ha', this.2]
    | dense he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
    | frame he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
    | chain he' hf' => rw [he] at he'; cases he'; exact absurd hf hf'
  | dense he hf hd _ hs hvlen hlen hvals _ _ ih =>
    cases hb with
    | root he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | cons he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | dense he' _ _ _ hs' hvlen' hlen' hvals' hreads' =>
      rw [he] at he'; cases he'
      rw [Rd.SubstOptReads.functional hs hs']
      congr 1
      apply congrArg (List.map some)
      apply List.ext_getElem (by omega)
      intro i hi hi'
      have h1 := hvals i (by omega)
      have h2 := hvals' i (by omega)
      rw [h1] at h2
      have hveq := Option.some.inj h2
      exact ih i (by omega) (hveq ▸ hreads' i (by omega))
    | frame he' _ hd' => rw [he] at he'; cases he'; simp_all
    | chain he' _ hd' => rw [he] at he'; cases he'; simp_all
  | frame he hf hd hfr _ hs hl hn hsome _ cap ih =>
    cases hb with
    | root he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | cons he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | dense he' _ hd' => rw [he] at he'; cases he'; simp_all
    | frame he' _ _ hfr' _ hs' hl' hn' _ hv' =>
      rw [he] at he'; cases he'
      rw [hfr] at hfr'; cases hfr'
      rw [Rd.SubstOptReads.functional hs hs']
      congr 1
      apply cells_ext (by rw [hl, hl'])
      · intro i hi
        rw [hn i hi, hn' i (by omega)]
      · intro i a b ha hb
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
        exact ih i a ha v hv (hv' i b hb v hv)
    | chain he' _ _ _ width _ _ positive length total =>
      rw [he] at he'; cases he'
      omega
  | @chain env node fr f g cells tail width he hf hd hfr hw hs hp positive length total hn hsome _ ihp ih =>
    cases hb with
    | root he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | cons he' hf' => rw [he] at he'; cases he'; exact absurd hf' hf
    | dense he' _ hd' => rw [he] at he'; cases he'; simp_all
    | frame he' _ _ _ _ _ _ _ _ _ cap =>
      rw [he] at he'; cases he'
      omega
    | @chain _ _ fr' f' g' cells' tail' width' he' _ _ hfr' hw' hs' hp' positive' length' total' hn' _ hv' =>
      rw [he] at he'; cases he'
      rw [hfr] at hfr'; cases hfr'
      obtain ⟨rfl, rfl⟩ := CEnv.mk.inj (ihp hp')
      have widths : width = width' := by omega
      have sameCells : cells = cells' := by
        apply cells_ext (by omega)
        · intro i hi
          rw [hn i hi, hn' i (by omega)]
        · intro i a b ha hb
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
          exact ih i a ha v hv (hv' i b hb v hv)
      rw [Rd.SubstOptReads.functional hs hs', sameCells]

/-- Append-only growth of the data a reading follows; memo fields may change. -/
structure StoreExtends (R R' : Rd) : Prop where
  levels : ∀ i lv, arenaCell R.s.u.levels i = some lv → arenaCell R'.s.u.levels i = some lv
  vals : ∀ v x, R.slotVal v = some x → R'.slotVal v = some x
  envs : ∀ e x, R.envAt e = some x → R'.envAt e = some x
  spines : ∀ (i : Nat) x, R.s.spines.val[i]? = some x → R'.s.spines.val[i]? = some x
  spine_args : ∀ (i : Nat) x, R.s.spine_args.val[i]? = some x → R'.s.spine_args.val[i]? = some x
  frame_values : ∀ (i : Nat) x, R.s.frame_values.val[i]? = some x →
    R'.s.frame_values.val[i]? = some x
  lists : ∀ (i : Nat) x, R.s.lists.val[i]? = some x → R'.s.lists.val[i]? = some x
  nats : ∀ (i : Nat) x, R.s.nats.val[i]? = some x → R'.s.nats.val[i]? = some x
  substs : ∀ (i : Nat) x, R.s.substs.val[i]? = some x → R'.s.substs.val[i]? = some x
  locals : ∀ (i : Nat) x, R.s.locals.val[i]? = some x → R'.s.locals.val[i]? = some x

theorem StoreExtends.refl (R : Rd) : StoreExtends R R :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
   fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem StoreExtends.trans {R R' R'' : Rd} (h : StoreExtends R R') (h' : StoreExtends R' R'') :
    StoreExtends R R'' :=
  ⟨fun _ _ x => h'.levels _ _ (h.levels _ _ x),
   fun _ _ x => h'.vals _ _ (h.vals _ _ x),
   fun _ _ x => h'.envs _ _ (h.envs _ _ x),
   fun _ _ x => h'.spines _ _ (h.spines _ _ x),
   fun _ _ x => h'.spine_args _ _ (h.spine_args _ _ x),
   fun _ _ x => h'.frame_values _ _ (h.frame_values _ _ x),
   fun _ _ x => h'.lists _ _ (h.lists _ _ x),
   fun _ _ x => h'.nats _ _ (h.nats _ _ x),
   fun _ _ x => h'.substs _ _ (h.substs _ _ x),
   fun _ _ x => h'.locals _ _ (h.locals _ _ x)⟩

theorem StoreExtends.lvl {R R' : Rd} (hx : StoreExtends R R') {l u} (h : R.LvlReads l u) :
    R'.LvlReads l u :=
  LvlEval.mono hx.levels h

theorem StoreExtends.lvls {R R' : Rd} (hx : StoreExtends R R') {l us} (h : R.LvlsReads l us) :
    R'.LvlsReads l us := by
  obtain ⟨ls, hl, hs⟩ := h
  exact ⟨ls, hx.lists _ _ hl, hs.imp fun _ _ h => hx.lvl h⟩

theorem StoreExtends.subst {R R' : Rd} (hx : StoreExtends R R') {s f} (h : R.SubstReads s f) :
    R'.SubstReads s f := by
  rcases h with h | ⟨hs, sb, us, hsb, hus, hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨hs, sb, us, hx.substs _ _ hsb, hx.lvls hus, hf⟩

theorem StoreExtends.substOpt {R R' : Rd} (hx : StoreExtends R R') {s f} (h : R.SubstOptReads s f) :
    R'.SubstOptReads s f := by
  rcases h with h | ⟨hs, sb, us, hsb, hus, hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨hs, sb, us, hx.substs _ _ hsb, hx.lvls hus, hf⟩

theorem StoreExtends.frameValue {R R' : Rd} (hx : StoreExtends R R') {fr i v}
    (h : frameValue R.s fr i = some v) : frameValue R'.s fr i = some v := by
  unfold Layered.Nbe.frameValue at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact hx.frame_values _ _ h

theorem StoreExtends.denseFrameValue {R R' : Rd} (hx : StoreExtends R R') {fs i v}
    (h : denseFrameValue R.s fs i = some v) : denseFrameValue R'.s fs i = some v :=
  hx.frame_values _ _ h

/-- Readings survive append-only growth and memo updates of the store. -/
theorem Reads.mono {R R' : Rd} (hx : StoreExtends R R') {k h a} (ha : Reads R k h a) :
    Reads R' k h a := by
  induction ha with
  | neutral hv _ _ ihh ihs => exact .neutral (hx.vals _ _ hv) ihh ihs
  | lam hv _ ih => exact .lam (hx.vals _ _ hv) ih
  | pi hv _ ih => exact .pi (hx.vals _ _ hv) ih
  | lamType hv _ _ ihd ihe => exact .lamType (hx.vals _ _ hv) ihd ihe
  | sort hv hl => exact .sort (hx.vals _ _ hv) (hx.lvl hl)
  | nat hv hn =>
    obtain ⟨b, hb, hn⟩ := hn
    exact .nat (hx.vals _ _ hv) ⟨b, hx.nats _ _ hb, hn⟩
  | str hv => exact .str (hx.vals _ _ hv)
  | unused hv => exact .unused (hx.vals _ _ hv)
  | rigid _ ih => exact .rigid ih
  | loc hi _ ih => exact .loc (hx.locals _ _ hi) ih
  | const hl => exact .const (hx.lvls hl)
  | proj _ ih => exact .proj ih
  | stuck _ hs ih => exact .stuck ih hs
  | letVal _ _ ihv iht => exact .letVal ihv iht
  | spine hsp hvlen hlen hargs _ ih =>
    exact .spine (hx.spines _ _ hsp) hvlen hlen (fun i hi => hx.spine_args _ _ (hargs i hi)) ih
  | root he hf hl hs => exact .root (hx.envs _ _ he) hf hl (hx.substOpt hs)
  | cons he hf hl hs _ _ iha ihp => exact .cons (hx.envs _ _ he) hf hl (hx.substOpt hs) iha ihp
  | dense he hf hd hm hs hvlen hlen hvals _ fit ih =>
    exact .dense (hx.envs _ _ he) hf hd hm (hx.substOpt hs) hvlen hlen
      (fun i hi => hx.denseFrameValue (hvals i hi)) ih fit
  | frame he hf hd hfr hm hs hl hn hsome _ cap ih =>
    refine .frame (hx.envs _ _ he) hf hd hfr hm (hx.substOpt hs) hl hn ?_ ?_ cap
    · intro i a ha
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
      rw [hx.frameValue hv]; rfl
    · intro i a ha v hv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome i a ha)
      rw [hx.frameValue hw] at hv
      cases hv
      exact ih i a ha _ hw
  | chain he hf hd hfr width hs _ positive length total holes available _ parent ih =>
    refine .chain (hx.envs _ _ he) hf hd hfr width (hx.substOpt hs)
      parent positive length total holes ?_ ?_
    · intro i a ha
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (available i a ha)
      exact Option.isSome_iff_exists.mpr ⟨v, hx.frameValue hv⟩
    · intro i a ha v hv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (available i a ha)
      rw [hx.frameValue hw] at hv
      cases hv
      exact ih i a ha _ hw

/-- An environment reading is its node's: the node's substitution reads as the
environment's `substOpt`, and its length counts the environment's cells. -/
theorem EnvRep.nodeOpt {R : Rd} {env : nbe.EnvId} {σ : CEnv} (h : EnvRep R env σ) :
    ∃ n, R.envAt env = some n ∧ R.SubstOptReads n.subst σ.substOpt ∧ n.len.val = σ.cells.length := by
  cases h with
  | root he _ hl hs => exact ⟨_, he, hs, by simp [hl, CEnv.cells]⟩
  | cons he _ hl hs _ _ => exact ⟨_, he, hs, by simp [hl, CEnv.cells]⟩
  | dense he _ _ _ hs hvlen hlen _ _ => exact ⟨_, he, hs, by simp [CEnv.cells]; omega⟩
  | frame he _ _ _ _ hs hl _ _ _ _ => exact ⟨_, he, hs, by simp [hl, CEnv.cells]⟩
  | chain he _ _ _ _ hs _ _ hcl htot _ _ _ => exact ⟨_, he, hs, by simp [CEnv.cells, hcl, htot]⟩

/-- An environment reading is its node's: the node's substitution reads as the
environment's semantic `subst`, and its length counts the environment's cells. -/
theorem EnvRep.node {R : Rd} {env : nbe.EnvId} {σ : CEnv} (h : EnvRep R env σ) :
    ∃ n, R.envAt env = some n ∧ R.SubstReads n.subst σ.subst ∧ n.len.val = σ.cells.length := by
  obtain ⟨n, he, hs, hl⟩ := h.nodeOpt
  exact ⟨n, he, hs.toSubstReads, hl⟩

theorem EnvRep.denseBound {R : Rd} {env : nbe.EnvId} {σ : CEnv} {node : Rd.EnvCore}
    (h : EnvRep R env σ) (read : R.envAt env = some node)
    (dense : isDenseFrameWord node.frame_start = true) :
    node.frame_start.val - DENSE_FRAME_MASK.val + node.len.val < DENSE_FRAME_MASK.val ∧
    node.len.val < 2 ^ 30 := by
  cases h with
  | root at0 frame _ _ => rw [read] at at0; cases at0; simp [frame, isDenseFrameWord] at dense
  | cons at0 frame _ _ _ _ => rw [read] at at0; cases at0; simp [frame, isDenseFrameWord] at dense
  | dense at0 _ _ _ _ _ _ _ _ bound => rw [read] at at0; cases at0; exact bound
  | frame at0 _ sparse => rw [read] at at0; cases at0; rw [sparse] at dense; cases dense
  | chain at0 _ sparse => rw [read] at at0; cases at0; rw [sparse] at dense; cases dense

end Layered.Nbe
