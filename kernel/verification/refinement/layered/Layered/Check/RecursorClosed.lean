import Layered.Check.RecursorDeclarations
import SessionTheory.ListLemmas

/-!
# Closed Recursor Rows

The generated recursors' types and rule right-hand sides are closed: every local they mention is bound
by one of their binders. The parameters and each family's indices are scoped telescopes, the
constructor types and the recursive fields' shapes are closed, and the motives, minor premises, fields
and induction hypotheses are built from them by binding the locals they mention.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Terms Layered.Terms Layered.Nbe
open Layered.Nbe.Physical

namespace Layered.Check

/-! ### Free locals of raw terms -/

theorem freeIn_peelRaw {i : U32} {r rbF : RawTerm} {m : Nat} (h : PeelRaw r m rbF) (hi : FreeIn i rbF) :
    FreeIn i r := by
  induction h with
  | zero => exact hi
  | succ _ ih => exact .inr (ih hi)

theorem FieldPeel.body {gs : Option inductive.Gadgets} {i : U32} {r rbF : RawTerm} {pre qs : List (U32 × RawTerm)}
    (h : FieldPeel gs r pre qs rbF)
    (hi : FreeIn i rbF) : FreeIn i r := by
  induction h with
  | nil => exact hi
  | cons _ _ ih => exact .inr (ih hi)

/-- Peeling fields off a term that mentions only allowed locals, after allowed locals, opens a scoped
telescope. -/
theorem FieldPeel.scoped {gs : Option inductive.Gadgets} {r rbF : RawTerm} {pre qs : List (U32 × RawTerm)}
    (h : FieldPeel gs r pre qs rbF) :
    ∀ {F : Nat → Prop}, (∀ i, FreeIn i r → F i.val) → (∀ q ∈ pre, F q.1.val) → TeleScoped F qs := by
  induction h with
  | nil => intro F _ _; trivial
  | @cons ra rb rbF pre _ q hun _ ih =>
    intro F hr hpre
    obtain ⟨g, -, hU⟩ := hun
    refine ⟨fun i hi => ?_, ih (F := fun j => F j ∨ j = q.1.val) (fun i hi => .inl (hr i (.inr hi)))
      (fun p hp => ?_)⟩
    · rcases freeIn_substBlock (freeIn_unannotates hU hi) with h | ⟨a, ha, h⟩
      · exact hr i (.inl h)
      · obtain ⟨p, hp, rfl⟩ := freeIn_frees ha h
        exact hpre p hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact .inl (hpre p hp)
      · simp only [List.mem_singleton] at hp
        subst hp
        exact .inr rfl

theorem TeleScoped.of_all {F : Nat → Prop} : ∀ {qs : List (U32 × RawTerm)},
    (∀ q ∈ qs, ∀ i, FreeIn i q.2 → F i.val) → TeleScoped F qs
  | [], _ => trivial
  | q :: _, h => ⟨h q List.mem_cons_self, TeleScoped.of_all fun p hp i hi =>
      .inl (h p (List.mem_cons_of_mem _ hp) i hi)⟩

theorem bindRaw_append (lam : Bool) (xs ys : List (U32 × RawTerm)) (b : RawTerm) :
    bindRaw lam (xs ++ ys) b = bindRaw lam xs (bindRaw lam ys b) := by
  simp [bindRaw, List.foldr_append]

/-! ### Motives -/

theorem majorRaw_scoped {n : U32} {us : List U32} {pqs qsI : List (U32 × RawTerm)} {i : U32}
    (h : FreeIn i (majorRaw n us pqs qsI)) : addQs (addQs (fun _ => False) pqs) qsI i.val := by
  unfold majorRaw at h
  rcases freeIn_foldl_app h with h | ⟨x, hx, h⟩
  · rcases freeIn_foldl_app h with h | ⟨x, hx, h⟩
    · simp [FreeIn] at h
    · obtain ⟨q, hq, rfl⟩ := freeIn_frees hx h
      exact .inl (.inr ⟨q, hq, rfl⟩)
  · obtain ⟨q, hq, rfl⟩ := freeIn_frees hx h
    exact .inr ⟨q, hq, rfl⟩

/-- A motive's type mentions only the parameters. -/
theorem motiveRaw_scoped {n : U32} {us : List U32} {pqs qsI : List (U32 × RawTerm)} {xM elim : U32}
    (hT : TeleScoped (addQs (fun _ => False) pqs) qsI) {i : U32}
    (h : FreeIn i (motiveRaw qsI xM (majorRaw n us pqs qsI) elim)) : addQs (fun _ => False) pqs i.val := by
  unfold motiveRaw at h
  refine bindRaw_scoped hT (fun j hj => ?_) i h
  refine (bindRaw_scoped (F := addQs (addQs (fun _ => False) pqs) qsI) (qs := [(xM, majorRaw n us pqs qsI)])
    ⟨fun k hk => majorRaw_scoped hk, trivial⟩ (fun k hk => by simp [FreeIn] at hk) j hj)

/-! ### Minor premises -/

/-- A walk over a constructor's fields after allowed opened locals, with closed shapes: each recursive
field is one of the fields, its arguments are a scoped telescope, its indices mention the allowed locals
and its arguments, and its induction hypothesis mentions the allowed locals once the motives are
allowed. -/
theorem MinorWalk.scoped {gs : Option inductive.Gadgets} {np : Nat} {inds : List inductive.Ind} {levels : List U32}
    {pqs mqs : List (U32 × RawTerm)} {A : Nat → Prop} :
    ∀ {oqs fqs : List (U32 × RawTerm)} {shs : List (Option (RawTerm × Nat))} {w : List (RecRaw × (U32 × RawTerm))},
      MinorWalk gs np inds levels pqs mqs oqs fqs shs w →
      (∀ q ∈ oqs, A q.1.val) → (∀ q ∈ fqs, A q.1.val) →
      (∀ rsh n, some (rsh, n) ∈ shs → ∀ i, ¬ FreeIn i rsh) →
      ∀ x ∈ w, x.1.1 ∈ fqs ∧ TeleScoped A x.1.2.2.2 ∧
        (∀ y ∈ x.1.2.2.1, ∀ i, FreeIn i y → addQs A x.1.2.2.2 i.val) ∧
        ((∀ q ∈ mqs, A q.1.val) → ∀ i, FreeIn i x.2.2 → A i.val)
  | _, _, _, _, .nil => fun _ _ _ _ h => by cases h
  | oqs, fq :: _, _, _, .skip hw => fun ho hf hs x hx => by
    obtain ⟨h1, h2⟩ := MinorWalk.scoped hw
      (fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · exact ho q hq
        · simp only [List.mem_singleton] at hq; subst hq; exact hf _ List.mem_cons_self)
      (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (fun rsh n h => hs rsh n (List.mem_cons_of_mem _ h)) x hx
    exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | oqs, fq :: _, _, _, .recur (rsh := rsh) (n := n) (r := r) (ihq := ihq) hr hw => fun ho hf hs x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨h1, rbM, rbF, ind, mq, hpeel, hfp, -, -, hmq, -, -, -, hdrop, hih⟩ := hr
      have hsh : ∀ i, ¬ FreeIn i rsh := hs rsh n List.mem_cons_self
      have hrbM : ∀ i, ¬ FreeIn i rbM := fun i hi => hsh i (freeIn_peelRaw hpeel hi)
      have hT := hfp.scoped (F := A) (fun i hi => (hrbM i hi).elim) ho
      have hfq : A fq.1.val := hf _ List.mem_cons_self
      have hidx : ∀ y ∈ r.2.2.1, ∀ i, FreeIn i y → addQs A r.2.2.2 i.val := fun y hy i hi => by
        rw [← hdrop] at hy
        have hs' := freeIn_spine_arg (List.mem_of_mem_drop hy) hi
        rcases freeIn_substBlock hs' with h | ⟨a, ha, h⟩
        · exact (hrbM i (hfp.body h)).elim
        · obtain ⟨q, hq, rfl⟩ := freeIn_frees ha h
          rcases List.mem_append.mp hq with hq | hq
          · exact .inl (ho q hq)
          · exact .inr ⟨q, hq, rfl⟩
      refine ⟨by rw [h1]; exact List.mem_cons_self, hT, hidx, fun hM i hi => ?_⟩
      rw [hih] at hi
      refine bindRaw_scoped hT (fun j hj => ?_) i hi
      rcases hj with hj | hj
      · rcases freeIn_foldl_app hj with hj | ⟨y, hy, hj⟩
        · exact .inl (by rw [← hj]; exact hM mq (List.mem_of_getElem? hmq))
        · exact hidx y hy j hj
      · rcases freeIn_foldl_app hj with hj | ⟨y, hy, hj⟩
        · exact .inl (by rw [← show fq.1 = j from h1 ▸ hj]; exact hfq)
        · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hj
          exact .inr ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2⟩ := MinorWalk.scoped hw
        (fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact ho q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact hf _ List.mem_cons_self)
        (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (fun rsh n h => hs rsh n (List.mem_cons_of_mem _ h)) x hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- A minor premise of a closed constructor type with closed shapes: its fields are a scoped telescope
after the parameters, its recursive fields' arguments and indices are scoped after the parameters and
fields, and its type mentions only the parameters and motives. -/
theorem MinorCert.scoped {N : scope_backend.Storage} {L : alloc.vec.Vec (U32 × Option U32)}
    {gs : Option inductive.Gadgets} {n0 np : Nat} {inds : List inductive.Ind} {levels : List U32}
    {pqs mqs : List (U32 × RawTerm)}
    {cr : inductive.Ctor × RawTerm × List (Option (RawTerm × Nat))} {minor : U32} {args : CtorArgsT}
    {op : List (U32 × RawTerm)} (h : MinorCert N L gs n0 np inds levels pqs mqs cr minor args op)
    (hcr : ∀ i, ¬ FreeIn i cr.2.1) (hsh : ∀ rsh n, some (rsh, n) ∈ cr.2.2 → ∀ i, ¬ FreeIn i rsh) :
    ∃ (fqs : List (U32 × RawTerm)) (w : List (RecRaw × (U32 × RawTerm))) (zq : U32 × RawTerm),
      OpenedRun N L args.1.val fqs ∧ List.Forall₂ (RecEntry N L) args.2.val (w.map Prod.fst) ∧
      VarOK N L minor zq ∧ TeleScoped (addQs (fun _ => False) pqs) fqs ∧
      (∀ x ∈ w, x.1.1 ∈ fqs ∧ TeleScoped (addQs (addQs (fun _ => False) pqs) fqs) x.1.2.2.2 ∧
        ∀ y ∈ x.1.2.2.1, ∀ i, FreeIn i y → addQs (addQs (addQs (fun _ => False) pqs) fqs) x.1.2.2.2 i.val) ∧
      ∀ i, FreeIn i zq.2 → addQs (addQs (fun _ => False) pqs) mqs i.val := by
  obtain ⟨rbP, fqs, rbF, w, zq, idx, ind, mq, h1, -, h2, -, h4, -, h6, -, -, -, h9, h10, h11, h12, -, -, -, -, -, -⟩ := h
  have hr0 : ∀ i, FreeIn i (rbP.substBlock (pqs.map fun q => RawTerm.free q.1) 0) →
      addQs (fun _ => False) pqs i.val := fun i hi => by
    rcases freeIn_substBlock hi with h | ⟨a, ha, h⟩
    · exact (hcr i (freeIn_peelRaw h1 h)).elim
    · obtain ⟨q, hq, rfl⟩ := freeIn_frees ha h
      exact .inr ⟨q, hq, rfl⟩
  have hTF := h4.scoped hr0 (fun q hq => by cases hq)
  have hpf : ∀ {B : Nat → Prop}, (∀ i, addQs (fun _ => False) pqs i → B i) → ∀ q ∈ pqs, addQs B fqs q.1.val :=
    fun hB q hq => .inl (hB _ (.inr ⟨q, hq, rfl⟩))
  have hW1 := MinorWalk.scoped (A := addQs (addQs (fun _ => False) pqs) fqs) h9 (hpf fun _ h => h)
    (fun q hq => .inr ⟨q, hq, rfl⟩) hsh
  have hW2 := MinorWalk.scoped (A := addQs (addQs (addQs (fun _ => False) pqs) mqs) fqs) h9
    (hpf fun _ h => .inl h) (fun q hq => .inr ⟨q, hq, rfl⟩) hsh
  refine ⟨fqs, w, zq, h2, h10, h11, hTF, fun x hx => (hW1 x hx).imp id fun h => ⟨h.1, h.2.1⟩, fun i hi => ?_⟩
  rw [h12] at hi
  refine bindRaw_scoped (hTF.mono fun _ h => .inl h) (fun j hj => ?_) i hi
  refine bindRaw_scoped (TeleScoped.of_all fun q hq k hk => ?_) (fun k hk => .inl ?_) j hj
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact (hW2 x hx).2.2.2 (fun q hq => .inl (.inr ⟨q, hq, rfl⟩)) k hk
  · rcases hk with hk | hk
    · rcases freeIn_foldl_app hk with hk | ⟨y, hy, hk⟩
      · exact .inl (.inr ⟨mq, List.mem_of_getElem? h6, congrArg UScalar.val (show mq.1 = k from hk)⟩)
      · rcases freeIn_substBlock (freeIn_spine_arg (List.mem_of_mem_drop hy) hk) with h | ⟨a, ha, h⟩
        · exact .inl (.inl (hr0 k (h4.body h)))
        · obtain ⟨q, hq, rfl⟩ := freeIn_frees ha h
          exact .inr ⟨q, hq, rfl⟩
    · rcases freeIn_foldl_app hk with hk | ⟨y, hy, hk⟩
      · rcases freeIn_foldl_app hk with hk | ⟨y, hy, hk⟩
        · simp [FreeIn] at hk
        · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hk
          exact .inl (.inl (.inr ⟨q, hq, rfl⟩))
      · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hk
        exact .inr ⟨q, hq, rfl⟩

/-! ### Motive infos -/

/-- A family's decoded motive info: its indices are a scoped telescope after the parameters, its major
premise's type mentions the parameters and indices, and its motive's type only the parameters. -/
theorem MotiveCert.scoped {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} {gs : Option inductive.Gadgets}
    {n : Nat}
    {pqs : List (U32 × RawTerm)} {levels : Slice U32} {elim : U32} {i : inductive.Ind} {info : inductive.Info}
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    (hc : MotiveCert W T Δ en gs n pqs levels elim i info) (hI : InfoIn en.t.scope en.locals info iq) :
    TeleScoped (addQs (fun _ => False) pqs) iq.1 ∧
      (∀ j, FreeIn j iq.2.1.2 → addQs (addQs (fun _ => False) pqs) iq.1 j.val) ∧
      ∀ j, FreeIn j iq.2.2.2 → addQs (fun _ => False) pqs j.val := by
  obtain ⟨tyI, eI, qsI, xM, xMo, -, -, -, -, h5, -, h7⟩ := hc
  obtain ⟨hIi, -, hIM, hIMo⟩ := hI
  obtain ⟨q1, q2, hq, h1, h2⟩ := forall₂_append_left_inv h5.1
  have hq1 : q1 = iq.1 := forall₂_varOK_functional h1 hIi
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, q2 = [a, b] ∧ VarOK en.t.scope en.locals info.major a ∧
      VarOK en.t.scope en.locals info.motive b := by
    cases h2 with
    | cons ha h2 => cases h2 with
      | cons hb h2 => cases h2; exact ⟨_, _, rfl, ha, hb⟩
  obtain ⟨hqs, hab⟩ := List.append_inj' hq rfl
  simp only [List.cons.injEq, and_true] at hab
  have hMaj : iq.2.1 = (xM, majorRaw i.d.name levels.val pqs qsI) := (VarOK.functional hIM ha).trans hab.1.symm
  have hMo : iq.2.2 = (xMo, motiveRaw qsI xM (majorRaw i.d.name levels.val pqs qsI) elim) :=
    (VarOK.functional hIMo hb).trans hab.2.symm
  have hI1 : iq.1 = qsI := hq1.symm.trans hqs.symm
  refine ⟨by rw [hI1]; exact h7, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hMaj] at hj
    rw [hI1]
    exact majorRaw_scoped hj
  · rw [hMo] at hj
    exact motiveRaw_scoped h7 hj

/-! ### Recursor types and rules -/

/-- A recursor's type is closed: the parameters, motives, minor premises, indices and major premise
are scoped telescopes, and its body applies the motive to the indices and the major premise. -/
theorem recTyRaw_closed {pqs Mv Miv : List (U32 × RawTerm)}
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    (hP : TeleScoped (fun _ => False) pqs) (hM : ∀ q ∈ Mv, ∀ j, FreeIn j q.2 → addQs (fun _ => False) pqs j.val)
    (hMi : ∀ q ∈ Miv, ∀ j, FreeIn j q.2 → addQs (addQs (fun _ => False) pqs) Mv j.val)
    (hI : TeleScoped (addQs (fun _ => False) pqs) iq.1)
    (hmaj : ∀ j, FreeIn j iq.2.1.2 → addQs (addQs (fun _ => False) pqs) iq.1 j.val) (hmo : iq.2.2 ∈ Mv) :
    ∀ j, ¬ FreeIn j (recTyRaw pqs Mv Miv iq) := by
  intro j hj
  unfold recTyRaw at hj
  refine bindRaw_scoped hP (fun j hj => ?_) j hj
  refine bindRaw_scoped (TeleScoped.of_all hM) (fun j hj => ?_) j hj
  refine bindRaw_scoped (TeleScoped.of_all hMi) (fun j hj => ?_) j hj
  refine bindRaw_scoped (hI.mono fun _ h => .inl (.inl h)) (fun j hj => ?_) j hj
  refine bindRaw_scoped (qs := [iq.2.1]) ⟨fun k hk => ?_, trivial⟩ (fun j hj => ?_) j hj
  · rcases hmaj k hk with h | h
    · exact .inl (.inl (.inl h))
    · exact .inr h
  · rcases hj with hj | hj
    · rcases freeIn_foldl_app hj with hj | ⟨y, hy, hj⟩
      · exact .inl (.inl (.inl (.inr ⟨iq.2.2, hmo, congrArg UScalar.val (show iq.2.2.1 = j from hj)⟩)))
      · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hj
        exact .inl (.inr ⟨q, hq, rfl⟩)
    · exact .inr ⟨iq.2.1, List.mem_singleton_self _, congrArg UScalar.val (show iq.2.1.1 = j from hj)⟩

/-- A computation rule's right-hand side is closed: the parameters, motives, minor premises and fields
are scoped telescopes, and its body applies the minor premise to the fields and the induction
hypotheses, each of which binds its recursive field's arguments over the recursor at the parameters,
motives, minor premises and indices, applied to the field at the arguments. -/
theorem ruleRaw_closed {us : List U32} {pqs Mv Miv Fv : List (U32 × RawTerm)} {Fr : List RawTerm} {m : RawTerm}
    {D : List (U32 × RawTerm × List RawTerm × List RawTerm × List (U32 × RawTerm))}
    (hP : TeleScoped (fun _ => False) pqs) (hM : ∀ q ∈ Mv, ∀ j, FreeIn j q.2 → addQs (fun _ => False) pqs j.val)
    (hMi : ∀ q ∈ Miv, ∀ j, FreeIn j q.2 → addQs (addQs (fun _ => False) pqs) Mv j.val)
    (hFv : TeleScoped (addQs (fun _ => False) pqs) Fv) (hm : ∀ j, FreeIn j m → ∃ q ∈ Miv, q.1 = j)
    (hFr : ∀ x ∈ Fr, ∀ j, FreeIn j x → ∃ q ∈ Fv, q.1 = j)
    (hD : ∀ d ∈ D, TeleScoped (addQs (addQs (fun _ => False) pqs) Fv) d.2.2.2.2 ∧
      (∀ y ∈ d.2.2.1, ∀ j, FreeIn j y → addQs (addQs (addQs (fun _ => False) pqs) Fv) d.2.2.2.2 j.val) ∧
      (∀ j, FreeIn j d.2.1 → ∃ q ∈ Fv, q.1 = j) ∧
      ∀ y ∈ d.2.2.2.1, ∀ j, FreeIn j y → ∃ q ∈ d.2.2.2.2, q.1 = j) :
    ∀ j, ¬ FreeIn j (ruleRaw us pqs Mv Miv (pqs.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
      (Miv.map fun q => RawTerm.free q.1) Fv Fr m D) := by
  intro j hj
  unfold ruleRaw at hj
  -- the allowed locals inside the minor premises' binders
  have hF3 : ∀ {k : Nat}, addQs (fun _ => False) pqs k →
      addQs (addQs (addQs (fun _ => False) pqs) Mv) Miv k := fun h => .inl (.inl h)
  refine bindRaw_scoped hP (fun j hj => ?_) j hj
  refine bindRaw_scoped (TeleScoped.of_all hM) (fun j hj => ?_) j hj
  refine bindRaw_scoped (TeleScoped.of_all hMi) (fun j hj => ?_) j hj
  refine bindRaw_scoped (hFv.mono fun _ h => hF3 h) (fun j hj => ?_) j hj
  rcases freeIn_foldl_app hj with hj | ⟨x, hx, hj⟩
  · obtain ⟨q, hq, rfl⟩ := hm j hj
    exact .inl (.inr ⟨q, hq, rfl⟩)
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, hq, rfl⟩ := hFr x hx j hj
    exact .inr ⟨q, hq, rfl⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hdT, hdI, hdF, hdA⟩ := hD d hd
  unfold ihRaw at hj
  have hmono : ∀ k, addQs (addQs (fun _ => False) pqs) Fv k →
      addQs (addQs (addQs (addQs (fun _ => False) pqs) Mv) Miv) Fv k := fun k hk => by
    rcases hk with hk | hk
    · exact .inl (hF3 hk)
    · exact .inr hk
  refine bindRaw_scoped (hdT.mono hmono) (fun k hk => ?_) j hj
  rcases hk with hk | hk
  · rcases freeIn_foldl_app hk with hk | ⟨y, hy, hk⟩
    · simp [FreeIn] at hk
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hk
          exact .inl (.inl (hF3 (.inr ⟨q, hq, rfl⟩)))
        · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hk
          exact .inl (.inl (.inl (.inr ⟨q, hq, rfl⟩)))
      · obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hk
        exact .inl (.inl (.inr ⟨q, hq, rfl⟩))
    · rcases hdI y hy k hk with hk | hk
      · exact .inl (hmono _ hk)
      · exact .inr hk
  · rcases freeIn_foldl_app hk with hk | ⟨y, hy, hk⟩
    · obtain ⟨q, hq, rfl⟩ := hdF k hk
      exact .inl (.inr ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := hdA y hy k hk
      exact .inr ⟨q, hq, rfl⟩

/-! ### The generated rows -/

theorem forall₂_get_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {k : Nat} {b : β}, l2[k]? = some b →
      ∃ a, l1[k]? = some a ∧ R a b
  | _, _, .nil, _, _, hb => by simp at hb
  | _, _, .cons hr _, 0, _, hb => by simp at hb; subst hb; exact ⟨_, rfl, hr⟩
  | _, _, .cons _ hrest, _ + 1, _, hb => by simpa using forall₂_get_right hrest (by simpa using hb)

/-- Two relations from the same list relate each element of the second image to one of the third. -/
theorem forall₂_align {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} :
    ∀ {l1 : List α} {l2 : List β} {l3 : List γ}, List.Forall₂ R l1 l2 → List.Forall₂ S l1 l3 →
      ∀ b ∈ l2, ∃ a c, R a b ∧ S a c ∧ c ∈ l3
  | _, _, _, .nil, .nil, _, hb => by cases hb
  | _, _, _, .cons hr hrest, .cons hs hsrest, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, _, hr, hs, List.mem_cons_self⟩
    · obtain ⟨a, c, h1, h2, hc⟩ := forall₂_align hrest hsrest b hb
      exact ⟨a, c, h1, h2, List.mem_cons_of_mem _ hc⟩

/-- The minor premise certificate of the constructor at a minor premise's position. -/
theorem minor_at {A B C D : Type} {P : A → B → C → D → Prop} {crs : List A} {ms : List B} {cas : List C}
    {opens : List D} (hM : List.Forall₂ (fun cr x => P cr x.1 x.2.1 x.2.2) crs (ms.zip (cas.zip opens)))
    (hlen : crs.length = ms.length) {k : Nat} {m : B} (hm : ms[k]? = some m) :
    ∃ cr a op, crs[k]? = some cr ∧ cas[k]? = some a ∧ P cr m a op := by
  have hz := hM.length_eq
  simp only [List.length_zip] at hz
  have hk := (List.getElem?_eq_some_iff.mp hm).1
  have hk2 : k < cas.length := by omega
  have hk3 : k < opens.length := by omega
  have hx : (ms.zip (cas.zip opens))[k]? = some (m, cas[k], opens[k]) :=
    List.getElem?_zip_eq_some.mpr ⟨hm, List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_eq_getElem hk2, List.getElem?_eq_getElem hk3⟩⟩
  obtain ⟨cr, hcr, hP⟩ := forall₂_get_right hM hx
  exact ⟨cr, cas[k], opens[k], hcr, List.getElem?_eq_getElem hk2, hP⟩

/-- The generated recursors' types and rule right-hand sides are closed, given the certificates
`recursor_declarations` leaves, closed constructor types and closed recursive field shapes. -/
theorem recursor_rows_closed {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine}
    {gs : Option inductive.Gadgets}
    {self : inductive.Recursors} {inds : List inductive.Ind} {ctors : List inductive.Ctor}
    {pqs : List (U32 × RawTerm)} {infos : List inductive.Info}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {n0 np : Nat} {ms : List U32}
    {cas : List CtorArgsT} {opens : List (List (U32 × RawTerm))} {Miv : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))} {levels : Slice U32} {elim : U32}
    {npU nInds : Usize} {kk : Bool} {decls : List env.Decl}
    (hTP : TeleScoped (fun _ => False) pqs)
    (hcertsM : List.Forall₂ (fun i info => ∃ n, MotiveCert W T Δ en gs n pqs levels elim i info) inds infos)
    (hIs : List.Forall₂ (InfoIn en.t.scope en.locals) infos Is)
    (hMiv : List.Forall₂ (VarOK en.t.scope en.locals) ms Miv)
    (hcertsMin : List.Forall₂ (fun cr x => MinorCert en.t.scope en.locals gs n0 np inds levels.val pqs
      (Is.map (·.2.2)) cr x.1 x.2.1 x.2.2) crs (ms.zip (cas.zip opens)))
    (hR : List.Forall₂ (RuleIn self en.t.scope en.locals) (ctors.zip cas) Rs)
    (hlen : crs.length = ms.length) (hctors : ctors.length = ms.length)
    (hcr : ∀ cr ∈ crs, (∀ i, ¬ FreeIn i cr.2.1) ∧ ∀ rsh n, some (rsh, n) ∈ cr.2.2 → ∀ i, ¬ FreeIn i rsh)
    (hdecls : List.Forall₂ (DeclOut self inds en.t.scope pqs (Is.map (·.2.2)) Miv
        (pqs.map fun q => RawTerm.free q.1) ((Is.map (·.2.2)).map fun q => RawTerm.free q.1)
        (Miv.map fun q => RawTerm.free q.1) Rs Is npU nInds kk) decls (inds.zipIdx 0)) :
    ∀ d ∈ decls, TermClosed en.t d.ty ∧ ∀ np ni nm nmin (rules : alloc.vec.Vec env.Rule) k ind,
      d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, TermClosed en.t r.rhs := by
  have hMvS : ∀ q ∈ Is.map (·.2.2), ∀ j, FreeIn j q.2 → addQs (fun _ => False) pqs j.val := by
    intro q hq j hj
    obtain ⟨iq, hiq, rfl⟩ := List.mem_map.mp hq
    obtain ⟨info, hinfo, hI⟩ := List.Forall₂.mem_right hIs _ hiq
    obtain ⟨i, -, n, hc⟩ := List.Forall₂.mem_right hcertsM _ hinfo
    exact (hc.scoped hI).2.2 j hj
  have hMiS : ∀ q ∈ Miv, ∀ j, FreeIn j q.2 → addQs (addQs (fun _ => False) pqs) (Is.map (·.2.2)) j.val := by
    intro q hq j hj
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨m, hm, hv⟩ := forall₂_get_right hMiv hk
    obtain ⟨cr, a, op, hcrk, -, hc⟩ := minor_at hcertsMin hlen hm
    have hcrm := hcr cr (List.mem_of_getElem? hcrk)
    obtain ⟨-, -, zq, -, -, hvz, -, -, hz⟩ := hc.scoped hcrm.1 hcrm.2
    rw [VarOK.functional hv hvz] at hj
    exact hz j hj
  intro d hd
  obtain ⟨ik, hik, hdo⟩ := List.Forall₂.mem_left hdecls hd
  obtain ⟨iq, hiq, -, -, -, -, hty, rules, hkind, hrules⟩ := hdo
  have hiqm : iq ∈ Is := List.mem_of_getElem? hiq
  obtain ⟨info, hinfo, hI⟩ := List.Forall₂.mem_right hIs _ hiqm
  obtain ⟨i, -, n, hc⟩ := List.Forall₂.mem_right hcertsM _ hinfo
  obtain ⟨hIT, hmaj, -⟩ := hc.scoped hI
  refine ⟨⟨_, hty, freeBound_eq_zero_iff.mpr
    (recTyRaw_closed hTP hMvS hMiS hIT hmaj (List.mem_map_of_mem hiqm))⟩, ?_⟩
  intro np' ni nm nmin rules' k' ind' hk' r hr
  rw [hkind] at hk'
  cases hk'
  obtain ⟨yk, hyk, hro⟩ := List.Forall₂.mem_left hrules hr
  obtain ⟨-, -, m, hm, hrhs⟩ := hro
  refine ⟨_, hrhs, freeBound_eq_zero_iff.mpr ?_⟩
  -- the constructor of the rule and its minor premise certificate
  have hy : yk.1 ∈ Rs := by
    obtain ⟨-, -, heq⟩ := List.mem_zipIdx (x := yk.1) (i := yk.2) hyk
    rw [heq]
    exact (List.mem_filter.mp (List.getElem_mem _)).1
  obtain ⟨kr, hkr⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨⟨c, a⟩, hca, hri⟩ := forall₂_get_right hR hkr
  obtain ⟨hc', ha'⟩ := List.getElem?_zip_eq_some.mp hca
  have hkc := (List.getElem?_eq_some_iff.mp hc').1
  obtain ⟨mm, hmm⟩ : ∃ mm, ms[kr]? = some mm := ⟨ms[kr], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨cr, a2, op, hcrk, ha2, hmc⟩ := minor_at hcertsMin hlen hmm
  rw [ha'] at ha2
  cases ha2
  have hcrm := hcr cr (List.mem_of_getElem? hcrk)
  obtain ⟨fqs, w, zq, hrun, hrec, -, hTF, hw, -⟩ := hmc.scoped hcrm.1 hcrm.2
  obtain ⟨-, hFr, hFv, -, hD⟩ := hri
  have hFv' : yk.1.2.2.1 = fqs := forall₂_varOK_functional hFv hrun.1
  have hFr' : yk.1.2.1 = fqs.map fun q => RawTerm.free q.1 := forall₂_rtd_functional hFr (varOK_args hrun.1)
  rw [hFv', hFr']
  refine ruleRaw_closed hTP hMvS hMiS hTF (fun j hj => ?_) (fun x hx j hj => ?_) (fun dd hdd => ?_)
  · obtain ⟨q, hq, rfl⟩ := freeIn_frees (List.mem_of_getElem? hm) hj
    exact ⟨q, hq, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := freeIn_frees hx hj
    exact ⟨q, hq, rfl⟩
  · obtain ⟨e, c', hdec, hent, hc'⟩ := forall₂_align hD hrec dd hdd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hx1, hxT, hxI⟩ := hw x hx
    obtain ⟨⟨ty, val, hcell, -, -⟩, -, hidx, hargs⟩ := hent
    obtain ⟨-, hd1, hd2, hd3, hd4, -⟩ := hdec
    have e1 : dd.2.1 = .free x.1.1.1 := RawTermDenotes.functional hd1 (.free hcell)
    have e2 : dd.2.2.1 = x.1.2.2.1 := forall₂_rtd_functional hd2 hidx
    have e4 : dd.2.2.2.2 = x.1.2.2.2 := forall₂_varOK_functional hd4 hargs.1
    have e3 : dd.2.2.2.1 = x.1.2.2.2.map fun q => RawTerm.free q.1 := forall₂_rtd_functional hd3 (varOK_args hargs.1)
    rw [e1, e2, e3, e4]
    refine ⟨hxT, hxI, fun j hj => ⟨x.1.1, hx1, hj⟩, fun y hy j hj => ?_⟩
    obtain ⟨q, hq, rfl⟩ := freeIn_frees hy hj
    exact ⟨q, hq, rfl⟩


end Layered.Check
