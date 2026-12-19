import Layered.Check.Declarations

/-!
# The Recursors of a Block (`inductive.rs`: `recursor_declarations`)

In a fresh local context, the block's parameters are opened by `binder_locals`, each family's indices,
major premise and motive by `motive_infos`, each constructor's minor premise by `minor_premises`, and
`Recursors::declarations` binds them into the recursor declarations.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

theorem param_levels_loop_steps :
    ∀ (iter : core.slice.iter.Iter U32) (u : term.Universes) (acc : alloc.vec.Vec U32)
      (res : alloc.vec.Vec U32 × term.Universes),
      term.Universes.param_levels_loop iter u acc = Result.ok res →
      ∀ t : term.Terms, t.u = u → LevelSteps t { t with u := res.2 } := by
  partial_induct term.Universes.param_levels_loop
  intro loop ih iter u acc res h t htu
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    subst htu
    exact .refl
  | some p =>
    simp only at h
    obtain ⟨⟨i, u1⟩, hl, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨acc1, -, h⟩ := bind_eq_ok h
    have hstep : term.Terms.level t (level_ast.Univ.Param p) = Result.ok (i, { t with u := u1 }) := by
      unfold term.Terms.level
      rw [htu, hl]
      simp only [bind_ok]
      rfl
    exact LevelSteps.trans (.step .refl hstep) (ih iter1 u1 acc1 res h { t with u := u1 } rfl)

theorem terms_param_levels_steps {t t' : term.Terms} {ps : Slice U32} {ls : alloc.vec.Vec U32}
    (h : term.Terms.param_levels t ps = Result.ok (ls, t')) : LevelSteps t t' := by
  unfold term.Terms.param_levels at h
  obtain ⟨⟨v, u⟩, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.param_levels at hp
  obtain ⟨iter, hiter, hp⟩ := bind_eq_ok hp
  exact param_levels_loop_steps _ _ _ _ hp t rfl

theorem param_levels_loop_lvl :
    ∀ (iter : core.slice.iter.Iter U32) (u : term.Universes) (acc : alloc.vec.Vec U32)
      (res : alloc.vec.Vec U32 × term.Universes),
      term.Universes.param_levels_loop iter u acc = Result.ok res → LevelArenaWF u.levels →
      ∀ pre, List.Forall₂ (LvlEval (arenaCell u.levels)) acc.val (paramLevels pre) →
        List.Forall₂ (LvlEval (arenaCell res.2.levels)) res.1.val (paramLevels (pre ++ sliceRest iter)) := by
  partial_induct term.Universes.param_levels_loop
  intro loop ih iter u acc res h hw pre hfor
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    simpa using hfor
  | some p =>
    have hcons : sliceRest iter = p :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    simp only at h
    obtain ⟨⟨i, u1⟩, hl, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨acc1, hacc, h⟩ := bind_eq_ok h
    obtain ⟨hw1, hx1, hc1⟩ := universes_level_spec hw hl
    have hfor1 : List.Forall₂ (LvlEval (arenaCell u1.levels)) acc1.val (paramLevels (pre ++ [p])) := by
      rw [Layered.Nbe.vec_push hacc, paramLevels, List.map_append]
      exact forall₂_append' (hfor.imp fun _ _ he => he.mono hx1) (.cons (.param hc1) .nil)
    have := ih iter1 u1 acc1 res h hw1 (pre ++ [p]) hfor1
    rw [hcons]
    simpa using this

theorem terms_param_levels_lvl {t t' : term.Terms} {ps : Slice U32} {ls : alloc.vec.Vec U32}
    (h : term.Terms.param_levels t ps = Result.ok (ls, t')) (hw : LevelArenaWF t.u.levels) :
    List.Forall₂ (LvlEval (arenaCell t'.u.levels)) ls.val (paramLevels ps.val) := by
  unfold term.Terms.param_levels at h
  obtain ⟨⟨v, u⟩, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.param_levels at hp
  obtain ⟨iter, hiter, hp⟩ := bind_eq_ok hp
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using param_levels_loop_lvl _ _ _ _ hp hw ([] : List _) (by simp [alloc.vec.Vec.with_capacity, paramLevels])

theorem param_levels_loop_cells :
    ∀ (iter : core.slice.iter.Iter U32) (u : term.Universes) (acc : alloc.vec.Vec U32)
      (res : alloc.vec.Vec U32 × term.Universes),
      term.Universes.param_levels_loop iter u acc = Result.ok res → LevelArenaWF u.levels →
      ∀ pre, List.Forall₂ (fun l p => arenaCell u.levels l.val = some (.Param p)) acc.val pre →
        List.Forall₂ (fun l p => arenaCell res.2.levels l.val = some (.Param p)) res.1.val
          (pre ++ sliceRest iter) := by
  partial_induct term.Universes.param_levels_loop
  intro loop ih iter u acc res h hw pre hfor
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    simpa using hfor
  | some p =>
    have hcons : sliceRest iter = p :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    simp only at h
    obtain ⟨⟨i, u1⟩, hl, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨acc1, hacc, h⟩ := bind_eq_ok h
    obtain ⟨hw1, hx1, hc1⟩ := universes_level_spec hw hl
    have hfor1 : List.Forall₂ (fun l p => arenaCell u1.levels l.val = some (.Param p)) acc1.val (pre ++ [p]) := by
      rw [Layered.Nbe.vec_push hacc]
      exact forall₂_append' (hfor.imp fun _ _ he => hx1 _ _ he) (.cons hc1 .nil)
    have := ih iter1 u1 acc1 res h hw1 (pre ++ [p]) hfor1
    rw [hcons]
    simpa using this

/-- `Terms::param_levels` (`term.rs`) interns one `Param` level per parameter, in order. -/
theorem terms_param_levels_cells {t t' : term.Terms} {ps : Slice U32} {ls : alloc.vec.Vec U32}
    (h : term.Terms.param_levels t ps = Result.ok (ls, t')) (hw : LevelArenaWF t.u.levels) :
    List.Forall₂ (fun l p => arenaCell t'.u.levels l.val = some (.Param p)) ls.val ps.val := by
  unfold term.Terms.param_levels at h
  obtain ⟨⟨v, u⟩, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Universes.param_levels at hp
  obtain ⟨iter, hiter, hp⟩ := bind_eq_ok hp
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using param_levels_loop_cells _ _ _ _ hp hw ([] : List _) (by simp [alloc.vec.Vec.with_capacity])

/-- `inductive::binder_locals` (`inductive.rs:1459-1470`): the first `n` Π binders of `ty` become fresh
checked locals in order, numbered consecutively along the literal Π prefix. -/
theorem binder_locals_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty : U32} {n : Usize}
    {vs : alloc.vec.Vec U32} (h : inductive.binder_locals ck ty n = Result.ok (.Ok vs, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hty : ty.val < termLen ck.en.t.scope) (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G' qs, QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      OpenedRun ck'.en.t.scope ck'.en.locals vs.val qs ∧
      (∀ q ∈ qs, ck.en.locals.val.length ≤ q.1.val) ∧
      (∃ e', PiPeel (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ck'.gadgets ty qs e' ∧
        ∀ F, (∀ i, F i → i < ck.en.locals.val.length) → LocalsScoped ck.en.t.scope ck.en.locals.val F →
          RawScoped ck.en.t.scope ty F → TeleScoped F qs ∧
            RawScoped ck'.en.t.scope e' (addQs F qs) ∧
            LocalsScoped ck'.en.t.scope ck'.en.locals.val (addQs F qs)) ∧
      qs.length = n.val ∧
      (∀ r, RawTermDenotes (termCell ck.en.t.scope) ty r → LiteralBinderIds r ck.en.locals.val.length qs) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  unfold inductive.binder_locals at h
  obtain ⟨G', qs, hq, hgR, hstR, hrun, hfr, hpeel, hlen, hlit, hrep⟩ :=
    binder_locals_loop_ok _ _ _ _ _ h vs ck' rfl G Δ hinv ho hty hgI ([] : List _) ⟨by simp [alloc.vec.Vec.new], .nil⟩
  exact ⟨G', qs, hq, hgR, hstR, by simpa using hrun, hfr, hpeel, by simpa using hlen, hlit, hrep⟩

/-- `inductive::motive_infos` (`inductive.rs:1520-1531`): each family of the block gets its motive
certificate; all their handles are fresh locals in order. -/
theorem motive_infos_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {elim : U32} {infos : alloc.vec.Vec inductive.Info}
    (h : inductive.motive_infos ck inds params levels elim = Result.ok (.Ok infos, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    {pqs : List (U32 × RawTerm)} (hps : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) params.val pqs)
    (hpl : ∀ q ∈ pqs, q.1.val < ck.en.locals.val.length)
    (hL : LocalsScoped ck.en.t.scope ck.en.locals.val (addQs (fun _ => False) pqs))
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G' qs, QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      List.Forall₂ (fun i info => ∃ n0, ck.en.locals.val.length ≤ n0 ∧
        MotiveCert (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets n0 pqs levels elim i info) inds.val infos.val ∧
      OpenedRun ck'.en.t.scope ck'.en.locals (infos.val.flatMap infoHandles) qs ∧
      (∀ q ∈ qs, ck.en.locals.val.length ≤ q.1.val) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  unfold inductive.motive_infos at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨G', rest, qs', hq, hgR, hstR, hinf, hall, hrun, hfr, hrep⟩ :=
    motive_infos_loop_ok params levels elim _ ck _ _ h infos ck' rfl G Δ hinv ho
      (by simpa [sliceRest] using htys) pqs hps ([] : List _) ⟨by simp [alloc.vec.Vec.new], .nil⟩ hpl hL
      (by simpa [sliceRest] using hcls) hgI
  simp [alloc.vec.Vec.new] at hinf
  refine ⟨G', qs', hq, hgR, hstR, ?_, by simpa using hrun, hfr, hrep⟩
  rw [hinf]
  simpa [sliceRest] using hall

theorem forall₂_append_left_inv {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {qs : List β}, List.Forall₂ R (l1 ++ l2) qs →
      ∃ q1 q2, qs = q1 ++ q2 ∧ List.Forall₂ R l1 q1 ∧ List.Forall₂ R l2 q2
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hr hrest => by
    obtain ⟨q1, q2, rfl, h1, h2⟩ := forall₂_append_left_inv hrest
    exact ⟨_ :: q1, q2, rfl, .cons hr h1, h2⟩

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → (∀ a b, R a b → b ∈ l2 → S a b) → List.Forall₂ S l1 l2
  | _, _, .nil, _ => .nil
  | _, _, .cons hr hrest, h =>
    .cons (h _ _ hr List.mem_cons_self) (forall₂_imp_mem hrest fun a b hab hb => h a b hab (List.mem_cons_of_mem _ hb))

theorem InfoIn.grow {a b : scope_backend.Storage} {L L' : alloc.vec.Vec (U32 × Option U32)}
    {info : inductive.Info} {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)} (h : InfoIn a L info iq)
    (hx : TermArenasExtend a b) (hl : ∃ added, L'.val = L.val ++ added) : InfoIn b L' info iq :=
  ⟨h.1.imp fun _ _ hv => hv.grow hx hl, h.2.1, h.2.2.1.grow hx hl, h.2.2.2.grow hx hl⟩

/-- The handles of a family's motive info in their order: the index locals come before the major
premise, which comes before the motive. -/
def InfoOrd (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : Prop :=
  (∀ q ∈ iq.1, q.1.val < iq.2.1.1.val) ∧ iq.2.1.1.val < iq.2.2.1.val

/-- The handles of the motive infos, split per family. -/
theorem infos_split {N : scope_backend.Storage} {L : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {infos : List inductive.Info} {qs : List (U32 × RawTerm)},
      List.Forall₂ (VarOK N L) (infos.flatMap infoHandles) qs → qs.Pairwise (fun a b => a.1.val < b.1.val) →
      ∃ Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)),
        List.Forall₂ (InfoIn N L) infos Is ∧ (∀ iq ∈ Is, InfoOrd iq ∧ iq.2.2 ∈ qs) ∧
        (Is.map (·.2.2)).Pairwise (fun a b => a.1.val < b.1.val) ∧
        qs = Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2])
  | [], qs, h, _ => by cases h; exact ⟨[], .nil, (fun _ h => by cases h), .nil, rfl⟩
  | info :: rest, qs, h, hpw => by
    simp only [List.flatMap_cons] at h
    obtain ⟨qa, qb, rfl, ha, hb⟩ := forall₂_append_left_inv h
    rw [List.pairwise_append] at hpw
    obtain ⟨hpa, hpb, hab⟩ := hpw
    obtain ⟨Is', hI', hord', hmo', hqs'⟩ := infos_split hb hpb
    unfold infoHandles at ha
    obtain ⟨qi, qmm, rfl, hi, hmm⟩ := forall₂_append_left_inv ha
    have : ∃ qm qmo, qmm = [qm, qmo] ∧ VarOK N L info.major qm ∧ VarOK N L info.motive qmo := by
      cases hmm with
      | cons h1 h2 => cases h2 with
        | cons h3 h4 => cases h4; exact ⟨_, _, rfl, h1, h3⟩
    obtain ⟨qm, qmo, rfl, hm, hmo⟩ := this
    rw [List.pairwise_append] at hpa
    obtain ⟨hpi, hpmm, hcross⟩ := hpa
    have hmlt : qm.1.val < qmo.1.val := by simpa using hpmm
    have hilen : info.indices.val.length < 2 ^ 32 := by
      rw [hi.length_eq]
      have hl := pairwise_lt_length_le (l := qi.map (·.1.val)) (N := qm.1.val) (by rw [List.pairwise_map]; exact hpi)
        (by
          intro n hn
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
          exact hcross q hq qm (by simp))
      simp only [List.length_map] at hl
      have : qm.1.val < 2 ^ 32 := by scalar_tac
      omega
    refine ⟨(qi, qm, qmo) :: Is', .cons ⟨hi, hilen, hm, hmo⟩ hI', fun iq hiq => ?_, ?_, by
      rw [hqs']; simp⟩
    · rcases List.mem_cons.mp hiq with rfl | hiq
      · exact ⟨⟨fun q hq => hcross q hq qm (by simp), hmlt⟩, by simp⟩
      · obtain ⟨h1, h2⟩ := hord' iq hiq
        exact ⟨h1, List.mem_append_right _ h2⟩
    · simp only [List.map_cons]
      refine List.Pairwise.cons (fun m hm' => ?_) hmo'
      obtain ⟨iq, hiq, rfl⟩ := List.mem_map.mp hm'
      exact hab qmo (by simp) iq.2.2 (hord' iq hiq).2

theorem MinorWalk.idx {gs : Option inductive.Gadgets} {np : Nat} {inds : List inductive.Ind} {levels : List U32} {pqs mqs : List (U32 × RawTerm)} :
    ∀ {oqs fqs : List (U32 × RawTerm)} {shs : List (Option (RawTerm × Nat))} {w : List (RecRaw × (U32 × RawTerm))},
      MinorWalk gs np inds levels pqs mqs oqs fqs shs w → ∀ x ∈ w, ∃ ind, inds[x.1.2.1]? = some ind
  | _, _, _, _, .nil => fun _ h => by cases h
  | _, _, _, _, .skip hw => MinorWalk.idx hw
  | _, _, _, _, .recur hr hw => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨-, rbM, rbF, ind, mq, -, -, -, hind, -⟩ := hr
      exact ⟨ind, hind⟩
    · exact MinorWalk.idx hw x hx

/-- A recursive field's raw data decoded for `Recursors::rule`, with the recursor names `names`. -/
def recDec (names : List U32) (r : RecRaw) : RecDec :=
  (names.getD r.2.1 0#u32, .free r.1.1, r.2.2.1, r.2.2.2.map fun q => RawTerm.free q.1, r.2.2.2)

/-- A constructor's `MinorCert` decodes its arguments for `Recursors::rule`. -/
theorem MinorCert.ruleIn {self : inductive.Recursors} {N : scope_backend.Storage}
    {L : alloc.vec.Vec (U32 × Option U32)} {gs : Option inductive.Gadgets} {n0 np : Nat} {inds : List inductive.Ind} {levels : List U32}
    {pqs mqs : List (U32 × RawTerm)} {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} {minor : U32}
    {args : CtorArgsT} {op : List (U32 × RawTerm)} (h : MinorCert N L gs n0 np inds levels pqs mqs cr minor args op)
    (hn0 : 0 < n0)
    (hnames : inds.length ≤ self.names.val.length) : ∃ y, RuleIn self N L (cr.1, args) y := by
  obtain ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, -, -, hrun, hfr, -, -, -, -, -, -, hw, hrec, -, -, -, -, -, -, hfrO, -⟩ := h
  refine ⟨(cr.1, fqs.map (fun q => RawTerm.free q.1), fqs, (w.map Prod.fst).map (recDec self.names.val)), rfl,
    varOK_args hrun.1, hrun.1, ?_, ?_⟩
  · rw [hrun.1.length_eq]
    exact length_lt_of_pairwise_pos hrun.2 (fun q hq => lt_of_lt_of_le hn0 (hfr q hq))
  · rw [List.forall₂_map_right_iff]
    refine forall₂_imp_mem hrec fun e r he hr => ?_
    obtain ⟨hvf, hidx, his, hxs⟩ := he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ind', hind'⟩ := MinorWalk.idx hw x hx
    have hlt : x.1.2.1 < self.names.val.length := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hind').1 hnames
    obtain ⟨-, -, hcf, -, -⟩ := hvf
    refine ⟨by rw [hidx]; simp [recDec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt], .free hcf, his,
      varOK_args hxs.1, hxs.1, ?_⟩
    rw [hxs.1.length_eq]
    refine length_lt_of_pairwise_pos hxs.2 fun q hq => lt_of_lt_of_le hn0 (hfrO q ?_)
    simp only [minorOpened, recOpened, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨x, hx, .inl hq⟩)

theorem zip_chain {α β γ δ ε ρ : Type} {A : α × β → γ → Prop} {B : γ → δ × ε → Prop} {C : α × ε → ρ → Prop}
    (hAB : ∀ x c y, A x c → B c y → ∃ r, C (x.1, y.2) r) :
    ∀ {l1 : List α} {l2 : List β} {cs : List γ} {l3 : List δ} {l4 : List ε}, l1.length = l2.length →
      l3.length = l4.length → List.Forall₂ A (l1.zip l2) cs → List.Forall₂ B cs (l3.zip l4) →
      ∃ rs, List.Forall₂ C (l1.zip l4) rs
  | [], _, _, _, _, _, _, hA, hB => ⟨[], by simp⟩
  | a :: l1, [], _, _, _, h12, _, _, _ => by simp at h12
  | a :: l1, b :: l2, cs, l3, l4, h12, h34, hA, hB => by
    rw [List.zip_cons_cons] at hA
    cases hA with
    | @cons _ c _ cs' hac hA' =>
      cases l3 with
      | nil => cases hB
      | cons d l3 =>
        cases l4 with
        | nil => simp at h34
        | cons e l4 =>
          rw [List.zip_cons_cons] at hB
          cases hB with
          | cons hcy hB' =>
            obtain ⟨r, hr⟩ := hAB _ _ _ hac hcy
            obtain ⟨rs, hrs⟩ := zip_chain hAB (by simpa using h12) (by simpa using h34) hA' hB'
            exact ⟨r :: rs, by rw [List.zip_cons_cons]; exact .cons hr hrs⟩

theorem forall₂_zip_zip_fst {α β γ ρ : Type} {P : α × β → ρ → Prop} :
    ∀ {l1 : List α} {l2 : List β} {l3 : List γ} {rs : List ρ}, l2.length ≤ l3.length →
      List.Forall₂ (fun x r => P (x.1, x.2.1) r) (l1.zip (l2.zip l3)) rs → List.Forall₂ P (l1.zip l2) rs
  | [], _, _, _, _, h => by simpa using h
  | _ :: _, [], _, _, _, h => by simpa using h
  | _ :: _, _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _ :: _, _, hl, h => by
    simp only [List.zip_cons_cons] at h ⊢
    cases h with
    | cons hr ht => exact .cons hr (forall₂_zip_zip_fst (by simpa using hl) ht)


/-- Opened recursor parameter handles are strictly increasing below `limit`, bounding `pqs.length < 2 ^ 32`. -/
theorem recursor_params_small
    {N : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {params : List U32} {pqs : List (U32 × RawTerm)} {limit : U32}
    (ordered : pqs.Pairwise (fun a b => a.1.val < b.1.val))
    (decoded : List.Forall₂ (VarOK N locals) params pqs) (beforeMotive : locals.val.length ≤ limit.val) :
    pqs.length < 2 ^ 32 := by
  have count := pairwise_lt_length_le (l := pqs.map (·.1.val)) (N := locals.val.length)
    (by rw [List.pairwise_map]; exact ordered)
    (by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      obtain ⟨_, found⟩ := forall₂_mem_right decoded hq
      exact found.lt_len)
  rw [List.length_map] at count
  exact (count.trans beforeMotive).trans_lt limit.hBounds

/-- `inductive::recursor_declarations`: in the checker `ck`, the block's
parameters, motive infos and minor premises are opened as fresh locals in order, and each family gets
its recursor declaration (`DeclOut`) over them. The parameter IDs along the literal Π prefix start
at the length of the initial local table. -/
theorem recursor_declarations_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {k : Bool} {elim : U32} {decls : alloc.vec.Vec env.Decl}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim = Result.ok (.Ok decls, ck'))
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (htys : ∀ i ∈ inds.val, i.d.ty.val < termLen ck.en.t.scope)
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))}
    (hcr : List.Forall₂ (CtorRaw ck.en.t.scope) (ctors.val.zip shapes.val) crs)
    (hlen : ctors.val.length = shapes.val.length) (hnames : inds.val.length ≤ recnames.val.length)
    (hcls : ∀ i ∈ inds.val, RawScoped ck.en.t.scope i.d.ty (fun _ => False))
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ (G' : Ghost) (self : inductive.Recursors) (i0 : inductive.Ind) (pqs : List (U32 × RawTerm))
      (infos : List inductive.Info) (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)))
      (qsM : List (U32 × RawTerm)) (n0 : Nat) (ms : List U32) (cas : List CtorArgsT)
      (opens : List (List (U32 × RawTerm))) (Miv : List (U32 × RawTerm))
      (Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)),
      QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      self.names = recnames ∧ self.universes = recps ∧ self.k = k ∧ inds.val[0]? = some i0 ∧
      List.Forall₂ (fun l p => arenaCell ck'.en.t.u.levels l.val = some (.Param p)) self.levels.val recps.val ∧
      pqs.length = i0.params.val ∧ List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) self.params.val pqs ∧
      (∃ e', PiPeel (engineWorld ck'.en) G'.locals Δ (termCell ck'.en.t.scope) ck'.gadgets i0.d.ty pqs e') ∧
      self.motives.val = infos.map (·.motive) ∧
      List.Forall₂ (fun i info => ∃ n, MotiveCert (engineWorld ck'.en) G'.locals Δ ck'.en ck'.gadgets n pqs levels elim i info)
        inds.val infos ∧
      List.Forall₂ (InfoIn ck'.en.t.scope ck'.en.locals) infos Is ∧ (∀ iq ∈ Is, InfoOrd iq) ∧
      qsM = Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ∧
      self.minors.val = ms ∧ List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) ms Miv ∧
      Miv.length = ctors.val.length ∧ Miv.length < 2 ^ 32 ∧ 0 < n0 ∧
      List.Forall₂ (fun cr x => MinorCert ck'.en.t.scope ck'.en.locals ck'.gadgets n0 self.params.val.length inds.val
        levels.val pqs (Is.map (·.2.2)) cr x.1 x.2.1 x.2.2) crs (ms.zip (cas.zip opens)) ∧
      List.Forall₂ (RuleIn self ck'.en.t.scope ck'.en.locals) (ctors.val.zip cas) Rs ∧
      (pqs ++ qsM ++ opens.flatten).Pairwise (fun a b => a.1.val < b.1.val) ∧
      List.Forall₂ (DeclOut self inds.val ck'.en.t.scope pqs (Is.map (·.2.2)) Miv
        (pqs.map fun q => RawTerm.free q.1) ((Is.map (·.2.2)).map fun q => RawTerm.free q.1)
        (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds) k) decls.val (inds.val.zipIdx 0) ∧
      TeleScoped (fun _ => False) pqs ∧
      (∀ r, RawTermDenotes (termCell ck.en.t.scope) i0.d.ty r → LiteralBinderIds r ck.en.locals.val.length pqs) ∧
      NewLocalsReplayed ck.en ck'.en G' Δ := by
  unfold inductive.recursor_declarations at h
  obtain ⟨⟨reclevels, t⟩, hpl, h⟩ := bind_eq_ok h
  obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
  obtain ⟨first, firstRead, h⟩ := bind_eq_ok h
  have firstEq := Result.ok_injective (firstRead.symm.trans hi0)
  subst first
  obtain ⟨⟨r, ck1⟩, hbl, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok params =>
  obtain ⟨⟨r1, ck2⟩, hmi, h⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok infos =>
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨motives, hmots, h⟩ := bind_eq_ok h
  obtain ⟨⟨r2, ck3⟩, hmp, h⟩ := bind_eq_ok h
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val2 =>
  obtain ⟨minors, ctor_args⟩ := val2
  obtain ⟨⟨decls0, ck4⟩, hdecl, h⟩ := bind_eq_ok h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
  obtain ⟨hd, hc4⟩ := h'
  subst hd hc4
  -- the universe levels, the parameters and the motive infos
  obtain ⟨hinvT, hoT, hXT, hsT, hxLT⟩ := hinv.level_step ho (terms_param_levels_steps hpl)
  have hqT : QuotePost rows G Δ ck.en { ck.en with t := t } G :=
    QuotePost.of_terms hinvT hoT (by rw [hsT]; exact TermArenasExtend.refl _) hxLT hXT
  have hi0v : inds.val[0]? = some i0 := by
    have := Layered.Nbe.slice_index_usize_eq hi0
    simpa using this
  have hty0 : i0.d.ty.val < termLen t.scope := by
    rw [hsT]; exact htys i0 (List.mem_of_getElem? hi0v)
  obtain ⟨G1, pqs, hq1, hgI1, hst1, hrunP, hfrP, hpeelP, hlenP, hLitP, hrep1⟩ :=
    binder_locals_ok hbl hinvT hoT hty0 (hgI.mono hqT.xN hqT.xL)
  have hq01 := hqT.trans hq1
  have hclsT : ∀ i ∈ inds.val, RawScoped t.scope i.d.ty (fun _ => False) := fun i hi => by
    rw [hsT]; exact hcls i hi
  obtain ⟨hTP, -, hLP⟩ := hpeelP.choose_spec.2 (fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ h => h.elim)
    (hclsT i0 (List.mem_of_getElem? hi0v))
  have htys1 : ∀ i ∈ inds.val, i.d.ty.val < termLen ck1.en.t.scope := fun i hi =>
    lt_of_lt_of_le (htys i hi) (arenaLen_le_of_extends ho.store.terms.store.packed hq1.outer.store.terms.store.packed hq01.xN.packed)
  have hdp : (alloc.vec.Vec.deref params).val = params.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨G2, qsM, hq2, hgI2, hst2, hcertsM, hrunM, hfrM, hrep2⟩ := motive_infos_ok hmi hq1.inv hq1.outer htys1
    (by rw [hdp]; exact hrunP.1) (fun q hq => by obtain ⟨v, hv⟩ := forall₂_mem_right hrunP.1 hq; exact hv.lt_len)
    hLP (fun i hi => (hclsT i hi).mono hq1.xN fun _ h => h) hgI1
  have hq02 := hq01.trans hq2
  -- the motives
  unfold core.slice.Slice.iter at hi1
  cases Result.ok_injective hi1
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  have hmotv : motives.val = infos.val.map (·.motive) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at hmots
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hmots
    obtain ⟨l, hl, hmots⟩ := bind_eq_ok hmots
    have hl' := iterToList_spec (map_pops (f := inductive.recursor_declarations.closure.Insts.CoreOpsFunctionFnMutTupleShared0InfoU32) slice_pops (g := fun _ (x : inductive.Info) => x.motive)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, rfl⟩)) _ _ _ hl
    split at hmots
    · cases Result.ok_injective hmots
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest, alloc.vec.Vec.deref]
    · simp at hmots
  obtain ⟨Is, hIs, hord, hmopw, hqsM⟩ := infos_split hrunM.1 hrunM.2
  have hIlen : Is.length = inds.val.length := by rw [← hIs.length_eq, hcertsM.length_eq]
  obtain ⟨iq0, hiq0⟩ : ∃ iq0, iq0 ∈ Is := by
    cases Is with
    | nil =>
      have : inds.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hIlen.symm)
      rw [this] at hi0v
      simp at hi0v
    | cons iq _ => exact ⟨iq, List.mem_cons_self⟩
  obtain ⟨info0, hI0⟩ := forall₂_mem_right hIs hiq0
  have hvmo0 : VarOK ck2.en.t.scope ck2.en.locals info0.motive iq0.2.2 := hI0.2.2.2
  have hne2 : ck2.en.locals.val ≠ [] := by
    intro hnil
    have := hvmo0.lt_len
    rw [hnil] at this
    simp at this
  have hdm : (alloc.vec.Vec.deref motives).val = motives.val := by simp [alloc.vec.Vec.deref]
  have hmq : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals) (alloc.vec.Vec.deref motives).val
      (Is.map (·.2.2)) := by
    rw [hdm, hmotv, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hIs.imp fun _ _ h => h.2.2.2
  -- the minor premises
  obtain ⟨G3, hq3, hgI3, hst3, hlMA, opens, hlo, hcertsMin, hopw, hopf, ⟨Mq, hMq, hMqo, hMqf⟩, hrep3⟩ := minor_premises_ok hmp hq2.inv hq2.outer hne2
    (by rw [hdp]; exact (hrunP.grow hq2.xN hq2.locals).1) hmq (hcr.imp fun _ _ hc => hc.mono hq02.xN) hlen hgI2
  have hq03 := hq02.trans hq3
  have hq13 := hq2.trans hq3
  have hn2 : 0 < ck2.en.locals.val.length := List.length_pos_iff.mpr hne2
  -- the recursor declarations
  have hdmi : (alloc.vec.Vec.deref minors).val = minors.val := by simp [alloc.vec.Vec.deref]
  have hPv : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) (alloc.vec.Vec.deref params).val pqs := by
    rw [hdp]; exact (hrunP.grow hq13.xN hq13.locals).1
  have hMv : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) (alloc.vec.Vec.deref motives).val
      (Is.map (·.2.2)) := hmq.imp fun _ _ hv => hv.grow hq3.xN hq3.locals
  have hMiv : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) (alloc.vec.Vec.deref minors).val Mq := by
    rw [hdmi]; exact hMq
  have hsP := recursor_params_small hrunP.2 hrunP.1 (hfrM _ (hord iq0 hiq0).2)
  have hsM : (Is.map (·.2.2)).length < 2 ^ 32 :=
    length_lt_of_pairwise_pos hmopw fun q hq => by
      obtain ⟨iq, hiq, rfl⟩ := List.mem_map.mp hq
      have := (hord iq hiq).1.2
      omega
  have hsMi : Mq.length < 2 ^ 32 := length_lt_of_pairwise_pos hMqo fun q hq => lt_of_lt_of_le hn2 (hMqf q hq)
  generalize hself : (⟨recnames, recps, alloc.vec.Vec.deref reclevels, k, alloc.vec.Vec.deref params,
    alloc.vec.Vec.deref motives, alloc.vec.Vec.deref minors⟩ : inductive.Recursors) = self at hdecl
  obtain ⟨Rs, hR3⟩ := zip_chain
    (C := fun (x : inductive.Ctor × (CtorArgsT × List (U32 × RawTerm))) r =>
      RuleIn self ck3.en.t.scope ck3.en.locals (x.1, x.2.1) r)
    (fun x cr ma hx hma => by
      obtain ⟨y, hy⟩ := MinorCert.ruleIn (self := self) hma hn2 (by rw [← hself]; exact hnames)
      rw [hx.1] at hy
      exact ⟨y, hy⟩) hlen (by simp [hlMA, hlo]) (hcr.imp fun _ _ hc => hc.mono hq02.xN) hcertsMin
  have hR := forall₂_zip_zip_fst (by rw [hlo, hlMA]) hR3
  obtain ⟨hck4, hok4, hx4, hsc4, hdecls⟩ := declarations_ok (self := self) ck3.en.t.scope
    (by rw [← hself]; exact varOK_args hPv) (by rw [← hself]; exact varOK_args hMv)
    (by rw [← hself]; exact varOK_args hMiv) (by rw [← hself]; exact hPv) (by rw [← hself]; exact hMv)
    (by rw [← hself]; exact hMiv)
    (by rw [← hself]; exact ⟨by rw [hPv.length_eq]; exact hsP, by rw [hMv.length_eq]; exact hsM,
      by rw [hMiv.length_eq]; exact hsMi⟩)
    (by simpa [alloc.vec.Vec.deref] using hIs.imp fun _ _ hI => hI.grow hq3.xN hq3.locals)
    (by simpa [alloc.vec.Vec.deref] using hR) hi0v hq3.outer.store (TermArenasExtend.refl _) hdecl
  have hk : self.k = k := by rw [← hself]
  rw [hk] at hdecls
  -- the returned checker
  have hne3 : ck3.en.locals.val ≠ [] := by obtain ⟨ad, had⟩ := hq3.locals; rw [had]; simp [hne2]
  have hq4 := scope_write_post hq3.inv hq3.outer hsc4 hok4 hx4
  have hen : ck4.en = { ck3.en with t := ck4.en.t } := congrArg check.Checker.en hck4
  have hq4' : QuotePost rows G3 Δ ck3.en ck4.en G3 := by rw [hen]; exact hq4
  have hL : ck4.en.locals = ck3.en.locals := by rw [hen]
  have hq' := hq03.trans hq4'
  have hg43 : ck4.gadgets = ck3.gadgets := by rw [hck4]
  have hst34 : ∀ g, ck3.gadgets = some g → ck4.gadgets = some g := fun g hg => by rw [hg43]; exact hg
  have hq3' := hq3.trans hq4'
  have hst24S : GadgetsStep ck2 ck4 := hst3.trans (.inl hg43) hq3.outer.store.terms.store hq4'.outer.store.terms.store hq4'.xN hq4'.xL hq4'.env hq4'.context
  have hst24 : ∀ g, ck2.gadgets = some g → ck4.gadgets = some g := fun _ hg => hst24S.keep hg
  have hst04 : GadgetsStep ck ck4 :=
    ((show GadgetsStep ck ck1 from hst1).trans hst2 hq1.outer.store.terms.store hq2.outer.store.terms.store hq2.xN hq2.xL hq2.env hq2.context).trans
      hst24S hq2.outer.store.terms.store hq4'.outer.store.terms.store hq3'.xN hq3'.xL hq3'.env hq3'.context
  have hq13' := hq2.trans hq3'
  have hqT' := (hq1.trans hq13')
  have hlv := terms_param_levels_cells hpl ho.levels
  -- the order of the opened locals
  have hP1 : ∀ q ∈ pqs, q.1.val < ck1.en.locals.val.length := fun q hq => by
    obtain ⟨v, hv⟩ := forall₂_mem_right hrunP.1 hq; exact hv.lt_len
  have hM2 : ∀ q ∈ qsM, q.1.val < ck2.en.locals.val.length := fun q hq => by
    obtain ⟨v, hv⟩ := forall₂_mem_right hrunM.1 hq; exact hv.lt_len
  have hl12 : ck1.en.locals.val.length ≤ ck2.en.locals.val.length := by
    obtain ⟨ad, had⟩ := hq2.locals; rw [had]; simp
  have hpw : (pqs ++ qsM ++ opens.flatten).Pairwise (fun a b => a.1.val < b.1.val) := by
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hrunP.2, hrunM.2, fun a ha b hb => lt_of_lt_of_le (hP1 a ha) (hfrM b hb)⟩, hopw, fun a ha b hb => ?_⟩
    have := hopf b hb
    rcases List.mem_append.mp ha with ha | ha
    · have := hP1 a ha; omega
    · have := hM2 a ha; omega
  have hlens : Mq.length = ctors.val.length := by
    have h1 := hcertsMin.length_eq
    have h2 := hcr.length_eq
    simp only [List.length_zip] at h1 h2
    rw [← hMq.length_eq]
    omega
  refine ⟨G3, self, i0, pqs, infos.val, Is, qsM, ck2.en.locals.val.length, minors.val, ctor_args.val, opens, Mq, Rs,
    hq', hgI3.of_eq hg43 hq4'.xN hq4'.xL, hst04,
    by rw [← hself], by rw [← hself], hk, hi0v,
    by rw [← hself]; simpa [alloc.vec.Vec.deref] using hlv.imp fun _ _ he => hqT'.xL _ _ he,
    hlenP, by rw [← hself]; simpa [alloc.vec.Vec.deref] using (hrunP.grow hq13'.xN hq13'.locals).1, ?_,
    by rw [← hself]; simpa [alloc.vec.Vec.deref] using hmotv,
    hcertsM.imp fun _ _ hc => by
      obtain ⟨n, -, hc⟩ := hc
      exact ⟨n, hc.mono hq3'.wx hq3'.ghost.locals hq3'.xN hq3'.locals hst24⟩,
    hIs.imp fun _ _ hI => hI.grow hq3'.xN hq3'.locals, fun iq hiq => (hord iq hiq).1, hqsM,
    by rw [← hself]; simp [alloc.vec.Vec.deref], hMq.imp fun _ _ hv => hv.grow hq4'.xN hq4'.locals, hlens, hsMi, hn2,
    by rw [← hself]; simpa [alloc.vec.Vec.deref] using
      hcertsMin.imp fun _ _ hc => hc.mono hq4'.xN hq4'.locals (le_refl _) hst34,
    by rw [hL]; exact hR.imp fun _ _ hr => hr.mono hq4'.xN, hpw, hdecls, hTP,
    (fun r hr => hLitP r (by rw [hsT]; exact hr)),
    (((hrep1.trans hq2 hrep2).trans hq3 hrep3).trans hq4' (.of_same_locals (by rw [hck4])))⟩
  obtain ⟨e', hpe, -⟩ := hpeelP
  exact ⟨e', hpe.mono hq13'.wx hq13'.ghost.locals hq13'.xN fun _ hg => hst24 _ (hst2.keep hg)⟩

end Layered.Check
