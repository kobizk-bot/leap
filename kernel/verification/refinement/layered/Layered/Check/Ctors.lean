import Layered.Check.TypeFormers
import Layered.Check.RecursiveArgument

/-!
# Constructors of an Inductive Block (`inductive.rs`: `check_ctors`)

`check_ctor_loop` checks a constructor's return type after its telescope: every index argument is
independent of the recursive fields, and the constructor's metadata names its family, its arity and
its position.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

theorem opt_ne_false {o : Option U32} {x : U32}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU32)) o
      (some x) = Result.ok false) : o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using (Result.ok_injective h)
  subst hc'
  cases o <;> simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

theorem core_slice_get_eq {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = Result.ok o) : o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- `inductive::check_ctor`'s index loop: an accepted walk over the index arguments
leaves the checker unchanged; each index is independent of the recursive fields, and the family at
`idx` owns the constructor at its position with the declared number of fields. -/
theorem check_ctor_loop_ok (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (fields : inductive.Fields) (np : Usize)
      (reflexive : Bool) (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice scope_backend.PackedNode)
      (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta) (e : env.Environment) (c1 : synthetic.Context)
      (s3 : Slice scope_backend.PackedNode) (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta)
      (e1 : env.Environment) (c2 : synthetic.Context)
      (out : _root_.Sum ((core.result.Result (Bool × (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic)) × check.Checker) (Bool × check.Checker)),
      inductive.check_ctor_loop inds ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2 = Result.ok out →
      TermStoreOK ck.en.t.u.levels ck.en.t.scope →
      (∀ x ∈ sliceRest iter, x.val < termLen ck.en.t.scope) →
      ∀ b ck', out = .inr (b, ck') →
        ck' = ck ∧ b = reflexive ∧
        (∀ x ∈ sliceRest iter, ∀ raw, RawTermDenotes (termCell ck.en.t.scope) x raw →
          ∀ y ∈ rf.val, ∀ j, termCell ck.en.t.scope y.val = some (.Free j) → ¬ FreeIn j raw) ∧
        ∃ i1, inds.val[idx.val]? = some i1 ∧ i1.d.name = c.induct ∧ np.val ≤ count.val ∧
          count.val - np.val = c.fields.val ∧ i1.ctors.val[c.index.val]? = some c.d.name := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result fields np reflexive rf opened shapes values ty count idx indices iter i s s1 s2 e c1
    s3 s4 s5 e1 c2 out h0 hok hlt b ck' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  obtain ⟨s4, hs4, hB⟩ := bind_eq_ok hA
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    obtain ⟨i1, hi1, hC⟩ := bind_eq_ok hs4
    obtain ⟨s5, hs5, hD⟩ := bind_eq_ok hC
    cases s5 with
    | inl _ =>
      obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
      cases Result.ok_injective hD'
      cases Result.ok_injective hB
      cases hout
    | inr p =>
      cases Result.ok_injective hD
      cases Result.ok_injective hB
      cases hout
      split at hs5
      · cases Result.ok_injective hs5
      · rename_i hname
        obtain ⟨s6, hs6, hE⟩ := bind_eq_ok hs5
        cases s6 with
        | inl _ => cases Result.ok_injective hE
        | inr p' =>
          cases Result.ok_injective hE
          split at hs6
          · cases Result.ok_injective hs6
          · rename_i hcnt
            obtain ⟨i2, hi2, hF⟩ := bind_eq_ok hs6
            obtain ⟨s7, hs7, hG⟩ := bind_eq_ok hF
            cases s7 with
            | inl _ => cases Result.ok_injective hG
            | inr p'' =>
              cases Result.ok_injective hG
              split at hs7
              · cases Result.ok_injective hs7
              · rename_i hfld
                simp only [hi1, bind_ok] at hs7
                obtain ⟨o1, ho1, hH⟩ := bind_eq_ok hs7
                obtain ⟨bb, hbb, hI⟩ := bind_eq_ok hH
                cases bb with
                | true => cases Result.ok_injective hI
                | false =>
                  cases Result.ok_injective hI
                  have hge : np.val ≤ count.val := Nat.le_of_not_lt hcnt
                  have hi2v := usize_sub_val hi2 hge
                  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hname hfld
                  refine ⟨rfl, rfl, fun x hx => (by rw [hnil] at hx; cases hx), i1, ?_, hname, hge, ?_, ?_⟩
                  · rw [← slice_index_usize_eq hi1]
                  · rw [← hi2v, hfld]
                  · rw [← opt_ne_false hbb]
                    rw [core_slice_get_eq ho1]
                    simp [alloc.vec.Vec.deref]
  | some index =>
    have hrest' : sliceRest iter = index :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys => rw [hr] at ho hrest; simp at ho hrest; rw [ho, hrest]
    obtain ⟨r, hr, hC⟩ := bind_eq_ok hs4
    obtain ⟨r1, hr1, hD⟩ := bind_eq_ok hC
    unfold core.result.Result.map_err at hr1
    cases r with
    | Err _ =>
      obtain ⟨_, _, hr1'⟩ := bind_eq_ok hr1
      cases Result.ok_injective hr1'
      obtain ⟨_, _, hD'⟩ := bind_eq_ok hD
      cases Result.ok_injective hD'
      cases Result.ok_injective hB
      cases hout
    | Ok u =>
      cases Result.ok_injective hr1
      cases Result.ok_injective hD
      have hlt0 : index.val < termLen ck.en.t.scope := hlt index (by rw [hrest']; exact List.mem_cons_self)
      obtain ⟨rawi, hrawi⟩ := hok.decodes index hlt0
      have hind := independent_sound hok hrawi hr
      obtain ⟨rfl, rfl, hall, hmeta⟩ := ih ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter1 i s s1 s2 e c1 s3 s4 s5 e1 c2 out hB hok
        (fun x hx => hlt x (by rw [hrest']; exact List.mem_cons_of_mem _ hx)) b ck' hout
      refine ⟨rfl, rfl, fun x hx raw hraw => ?_, hmeta⟩
      rw [hrest'] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := RawTermDenotes.functional hraw hrawi
        subst this
        simpa [alloc.vec.Vec.deref] using hind
      · exact hall x hx raw hraw
/-! ### The telescope step -/

/-- Field domains avoid the block's names, literal occurrences included. -/
def PosAvoid (ev : env.Environment) (nm : alloc.vec.Vec U32) (a : RawTerm) : Prop :=
  ¬ Occ (alloc.vec.Vec.deref nm).val
    (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref nm) = Result.ok true)
    (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref nm) = Result.ok true) a

/-- A term independent of the locals of the earlier fields. -/
def PosIndep (nodes : scope_backend.Storage) (earlier : Slice U32) (a : RawTerm) : Prop :=
  ∀ x ∈ earlier.val, ∀ i, termCell nodes x.val = some (.Free i) → ¬ FreeIn i a

/-- A constructor field's domain `d` is a type whose sort lies below the block's level `ul`, or the
block is a proposition. -/
def FieldCert (W : World) (T : LocalTable) (Δ : Ctx) (d : U32) (ul : Lvl) : Prop :=
  ∃ τ u, Replays W T Δ (.infer .full CEnv.empty d τ) ∧ Replays W T Δ (.whnf τ (.sort u)) ∧
    (ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ)

theorem subst_many_nil {t t' : term.Terms} {e r : U32} {values : Slice U32} (hvs : values.val = [])
    (h : term.Terms.subst_many t e values = Result.ok (r, t')) : t' = t := by
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · rename_i hone
    have hlen : values.val.length = 1 := by simpa [Slice.len] using congrArg UScalar.val hone
    rw [hvs] at hlen
    cases hlen
  · obtain ⟨v, hvv, h⟩ := bind_eq_ok h
    have hvval : v.val = values.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 values (fun _ _ => rfl)
      rw [hvv, WP.spec_ok] at hsp
      rw [hsp]; rfl
    obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.many at hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hs
    · cases Result.ok_injective hs
      rfl
    · rename_i hne
      simp [hvval, hvs] at hne

/-- `Terms::subst_many` on the engine's terms as a checker step: with no values the store is unchanged,
so the checker needs locals only when there are values. -/
theorem subst_many_post {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {e r : U32} {values : Slice U32}
    {t' : term.Terms} {te : RawTerm} {args : List RawTerm} (hinv : Inv (engineWorld en) G Δ en)
    (ho : OuterOK rows en) (_hloc : values.val ≠ [] → en.locals.val ≠ [])
    (he : RawTermDenotes (termCell en.t.scope) e te)
    (hv : List.Forall₂ (RawTermDenotes (termCell en.t.scope)) values.val args)
    (h : term.Terms.subst_many en.t e values = Result.ok (r, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧
      RawTermDenotes (termCell t'.scope) r (te.substBlock args 0) := by
  obtain ⟨hsc, hok', hx, hr⟩ := terms_subst_many_ok ho.store he hv h
  have hu : t'.u = en.t.u := ScopeOnly.u hsc
  have hl : ArenaExtends en.t.u.levels t'.u.levels := by rw [hu]; exact .refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step ho
    (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok'
    (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx hl
  exact ⟨QuotePost.of_terms hinv' ho' hx hl hX, hr⟩

/-- `Checker::bind` as a checker step, while the checker has locals. -/
theorem checker_bind_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {vars : Slice U32} {body r : U32}
    {lambda : Bool} {xs : List (U32 × RawTerm)} {rb : RawTerm}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (_hloc : ck.en.locals.val ≠ [])
    (hfor : List.Forall₂ (VarOK ck.en.t.scope ck.en.locals) vars.val xs) (hsmall : vars.val.length < 2 ^ 32)
    (hrb : RawTermDenotes (termCell ck.en.t.scope) body rb)
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) :
    QuotePost rows G Δ ck.en ck'.en G ∧ RawTermDenotes (termCell ck'.en.t.scope) r (bindRaw lambda xs rb) := by
  obtain ⟨tb, hck, hsc⟩ := checker_bind_scope h
  obtain ⟨t', rfl, hok', hx, hu, hr⟩ := checker_bind_ok ho.store hfor hsmall hrb h
  have htb : tb = t' := (congrArg (fun c : check.Checker => c.en.t) hck).symm
  subst tb
  have hl : ArenaExtends ck.en.t.u.levels t'.u.levels := by rw [hu]; exact .refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_step ho
    (lv := ck.en.locals) (lb := ck.en.local_binders) (xs := []) (by simp) hok'
    (by rw [hu]; exact ho.levels) (ho.inst.scope_grow hsc hx) hx hl
  exact ⟨QuotePost.of_terms hinv' ho' hx hl hX, hr⟩

theorem checker_bind_gadgets {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : ck'.gadgets = ck.gadgets := by
  obtain ⟨_, hck, -⟩ := checker_bind_scope h
  rw [hck]

/-- The binder list of a recursive field in `inductive::check_ctor`: the opened handles, then the
handles the field's positivity walk peeled. -/
theorem ctor_binders_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (binders out : alloc.vec.Vec U32),
      inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut_loop iter binders = Result.ok out → out.val = binders.val ++ sliceRest iter := by
  partial_induct inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut_loop
  intro loop ih iter binders out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hr : sliceRest iter with
    | nil => simp
    | cons _ _ => rw [hr] at ho; simp at ho
  | some y =>
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    rw [ih _ _ _ h, Layered.Nbe.vec_push hb1, hrest]
    cases hr : sliceRest iter with
    | nil => rw [hr] at ho; simp at ho
    | cons z zs => rw [hr] at ho; simp at ho; subst ho; simp

/-- The backward functions of `check_ctor`'s telescope step each replace one field of the closure
state. -/
def StepBacks (np : Usize) (ps : Slice U32) (ctor : inductive.Ctor) (opened : alloc.vec.Vec U32) (rl : U32)
    (f : inductive.Fields) (inds : Slice inductive.Ind) (lvls : Slice U32) (rf : alloc.vec.Vec U32)
    (names : Slice U32) (refl : Bool) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
    (k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure) : Prop :=
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k0 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, a3, rl, f, inds, lvls, rf, names, refl, shapes)) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k1 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, opened, rl, f, inds, lvls, a8, names, refl, shapes)) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k2 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, a10, shapes)) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11,
    k3 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) =
      (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, a11))

/-- A positivity walk's outcome names its residual and peeled locals. -/
theorem RecOutcome.of_pos {c ck' : check.Checker} {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {e : U32} {raw : RawTerm} {xs : alloc.vec.Vec U32}
    {o : Option (U32 × alloc.vec.Vec U32)} (h : PosOutcome c ck' rows Avoid Indep inds params levels e raw xs o) :
    RecOutcome c ck' xs o := by
  obtain ⟨raw', ps, -, hfresh, -, hsome, -⟩ := h
  refine ⟨ps, ?_, fun p hp => ?_, fun e' xs' hs => ?_⟩
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [List.getElem_map]
    rw [hfresh i (by simpa using hi), hfresh j (by simpa using hj)]
    omega
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [hfresh k hk]
    omega
  · obtain ⟨hd, -, ht, hf, -⟩ := hsome e' xs' hs
    exact ⟨⟨raw', hd⟩, ht, hf⟩

/-- A positivity walk's residual stays in scope: its steps contract closed definitions and peel locals. -/
theorem ShapeScope.of_pos {c ck' : check.Checker} {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {e : U32} {raw : RawTerm}
    {qs : List (U32 × RawTerm)} {o : Option (U32 × alloc.vec.Vec U32)} (hst : PosState c ck' rows)
    (h : PosOutcome c ck' rows Avoid Indep inds params levels e raw (alloc.vec.Vec.new U32) o) :
    ShapeScope ck' qs raw o := fun _ hra fam xs' hpo => by
  obtain ⟨raw', ps, hsteps, -, -, hsome, -⟩ := h
  obtain ⟨hfam, -, -, hxs, -⟩ := hsome fam xs' hpo
  have hE := hst.2.2.2.1
  have hrows : ∀ n d value hints V, rows n = some d → d.kind = .Definition value hints →
      RawTermDenotes (termCell ck'.en.t.scope) value V → ∀ i, ¬ FreeIn i V := by
    intro n d value hints V hd hk hV i hi
    obtain ⟨raw0, hr, h0, -⟩ := hE.valueClosed n d value hints hd hk
    rw [RawTermDenotes.functional hV hr] at hi
    exact freeBound_eq_zero_iff.mp h0 i hi
  obtain ⟨hT, hR⟩ := hsteps.scoped hrows hra
  exact ⟨ps, raw', by simpa using hxs, hfam, hT, hR⟩

/-- A step that keeps the checker invariant keeps the state `positive` keeps. -/
theorem PosState.of_quotePost {G G' : Ghost} {Δ : Ctx} {c ck' : check.Checker} {rows : U32 → Option env.Decl}
    (hq : QuotePost rows G Δ c.en ck'.en G')
    (hg : GadgetsInv c.en.t rows c.gadgets → GadgetsInv ck'.en.t rows ck'.gadgets) (cache : GadgetsStep c ck') : PosState c ck' rows :=
  ⟨hq.outer.store, hq.outer.levels, hq.outer.inst, hq.outer.env, hq.xN, hq.xL, hq.env, hq.context, hq.known, hg,
    cache, hq.locals⟩

/-- Value-freeness of opened locals survives appending locals. -/
theorem ValueFree.grow' {nodes : scope_backend.Storage} {L L' : alloc.vec.Vec (U32 × Option U32)}
    {vs : List U32} {qs : List (U32 × RawTerm)} (h : ValueFree L qs) (hopen : OpenedRun nodes L vs qs)
    (hl : ∃ added, L'.val = L.val ++ added) : ValueFree L' qs :=
  h.grow hl fun q hq => by
    obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hopen.1 _ hq
    exact hv.lt_len

macro "ctor_err " h:ident hro:ident : tactic => `(tactic| (
  have hbad := (Prod.mk.inj (Result.ok_injective $h:ident)).1
  cases hbad.trans $hro:ident))

/-- What `check_ctor`'s telescope step certifies when it binds `x` for the domain `a` (denoting `ra`) at
position `count`, run on the checker `ck` and read in the later checker `ck'`, world `W` and locals table
`T`: the conclusion of `ctor_step_ok`. A positive field's positivity walk (`PosOutcome`) holds when the checker
is safe (`Δ.unsafe_ = false`); its shape's scope (`ShapeScope`) holds for either safety. The positional readers of
the positive clause: `ctorCert_to_ctorTele_and_pos` (`InductiveEndToEnd`) supplies the safety and reads the walk;
`ctorTele_shapes` (`GenerateInnerOk`) reads the scope; `CtorFieldsWF` (two sites), `CtorTargets` and
`ctor_tele_loop_ok` read only the shape outcome. -/
abbrev CtorArg (rows : U32 → Option env.Decl) (W : World) (T : LocalTable) (Δ : Ctx) (ck ck' : check.Checker)
    (np : Usize) (ps : Slice U32) (ul : Lvl) (f : inductive.Fields) (inds : Slice inductive.Ind) (lvls : Slice U32)
    (count : Nat) (ra : RawTerm) (a x : U32) (q : U32 × RawTerm) (qs : List (U32 × RawTerm))
    (rf rf' : alloc.vec.Vec U32) (shapes shapes' : alloc.vec.Vec (Option (U32 × Usize))) : Prop :=
  (count < np.val → ps.val[count]? = some x ∧ rf' = rf ∧ shapes' = shapes ∧ ParamCert W T Δ ck'.en a x) ∧
  (np.val ≤ count → FieldCert W T Δ a ul ∧
    ck.en.locals.val.length ≤ q.1.val ∧ (∃ a1, ck'.en.locals.val[q.1.val]? = some (a1, none)) ∧
    (∃ g, ck'.gadgets = some g ∧ GadgetsOK ck'.en.t rows g ∧ Unannotates g.unary.val g.binary.val ra q.2) ∧
    (f = .Restored → shapes'.val = shapes.val ++ [none] ∧ rf' = rf) ∧
    (f = .Positive → ∃ (cA cB : check.Checker) (nm : alloc.vec.Vec U32)
        (po : Option (U32 × alloc.vec.Vec U32)),
      nm.val = inds.val.map (·.d.name) ∧ PosState cA cB rows ∧ GadgetsInv cA.en.t rows cA.gadgets ∧
      RawTermDenotes (termCell cA.en.t.scope) a ra ∧
      cA.en.env = ck.en.env ∧ cA.en.context = ck.en.context ∧
      TermArenasExtend ck.en.t.scope cA.en.t.scope ∧ q.1.val = cB.en.locals.val.length ∧
      (∃ added, cA.en.locals.val = ck.en.locals.val ++ added) ∧
      TermArenasExtend cB.en.t.scope ck'.en.t.scope ∧
      ArenaExtends cB.en.t.u.levels ck'.en.t.u.levels ∧
      (∃ added, ck'.en.locals.val = cB.en.locals.val ++ added) ∧
      (∀ g, cB.gadgets = some g → ck'.gadgets = some g) ∧
      ((Δ.unsafe_ = false → PosOutcome cA cB rows (PosAvoid cA.en.env nm)
        (PosIndep cA.en.t.scope (alloc.vec.Vec.deref rf)) inds ps lvls a ra (alloc.vec.Vec.new U32) po) ∧
        ShapeScope cB qs ra po) ∧
      ((po = none ∧ shapes'.val = shapes.val ++ [none] ∧ rf' = rf) ∨
        ∃ fam xs i3 pps rfam, po = some (fam, xs) ∧
          shapes'.val = shapes.val ++ [some (i3, alloc.vec.Vec.len xs)] ∧ rf'.val = rf.val ++ [x] ∧
          List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) xs.val pps ∧
          RawTermDenotes (termCell ck'.en.t.scope) fam rfam ∧
          RawTermDenotes (termCell ck'.en.t.scope) i3 (bindRaw false (qs ++ pps) rfam))))

#decompose inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut CtorStep.split
  afterLets (branch 0 full) => CtorStep.parameter
  afterLets (branch 1 full) => CtorStep.field

#decompose CtorStep.field CtorStep.fieldSplit
  afterLets (branch 0 (afterLets (branch 0 (letAt 0 (full))))) => CtorStep.fieldShape

private abbrev CtorStepPost (rows : U32 → Option env.Decl)
    (ck ck' : check.Checker) (G : Ghost) (Δ : Ctx) (np : Usize) (ps : Slice U32)
    (ctor : inductive.Ctor) (opened : alloc.vec.Vec U32) (rl : U32) (ul : Lvl)
    (f : inductive.Fields) (inds : Slice inductive.Ind) (lvls : Slice U32)
    (rf : alloc.vec.Vec U32) (names : Slice U32) (refl : Bool)
    (shapes : alloc.vec.Vec (Option (U32 × Usize))) (count : Usize) (a : U32)
    (ra : RawTerm) (qs : List (U32 × RawTerm)) (o : Option U32) (c' : inductive.check_ctor.closure)
    (k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure) : Prop :=
  ∃ x G' q, o = some x ∧ QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
    OpenedRun ck'.en.t.scope ck'.en.locals (opened.val ++ [x]) (qs ++ [q]) ∧
    ∃ opened' rf' refl' shapes', c' = (np, ps, ctor, opened', rl, f, inds, lvls, rf', names, refl', shapes') ∧
      opened'.val = opened.val ++ [x] ∧
      CtorArg rows (engineWorld ck'.en) G'.locals Δ ck ck' np ps ul f inds lvls count.val ra a x q qs
        rf rf' shapes shapes' ∧ StepBacks np ps ctor opened rl f inds lvls rf names refl shapes k0 k1 k2 k3

private theorem ctor_parameter_step_ok
    {np : Usize} {ps : Slice U32} {ctor : inductive.Ctor} {opened : alloc.vec.Vec U32} {rl : U32}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {rf : alloc.vec.Vec U32}
    {names : Slice U32} {refl : Bool} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {ck ck' : check.Checker} {count : Usize} {a : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)} {c' : inductive.check_ctor.closure}
    {k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    (hlt : count < np)
    (h : CtorStep.parameter (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, shapes) np ps ctor opened rl f inds lvls rf names refl shapes ck count a =
      .ok (r, ck', c', k0, k1, k2, k3))
    {o : Option U32} (hro : r = .Ok o)
    {G : Ghost} {Δ : Ctx} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    {ra : RawTerm} {ul : Lvl} {qs : List (U32 × RawTerm)}
    (hopen : OpenedRun ck.en.t.scope ck.en.locals opened.val qs)
    (hpar : count.val < np.val → ∀ p, ps.val[count.val]? = some p →
      ∃ q, VarOK ck.en.t.scope ck.en.locals p q ∧ ∀ t ∈ qs, t.1.val < q.1.val)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    CtorStepPost rows ck ck' G Δ np ps ctor opened rl ul f inds lvls rf names refl shapes count a ra qs o c'
      k0 k1 k2 k3 := by
  unfold CtorStep.parameter at h
  have hlt' : count.val < np.val := hlt
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨pt, hpt, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  cases s4 with
  | inr t =>
    split at hs4
    · obtain ⟨⟨r0, ck1⟩, hi, hs4⟩ := bind_eq_ok hs4
      cases r0 with
      | Ok _ => cases Result.ok_injective hs4
      | Err _ =>
        cases Result.ok_injective hs4
        ctor_err h hro
    · cases Result.ok_injective hs4
  | inl ckA =>
    have hA : ∃ GA, QuotePost rows G Δ ck.en ckA.en GA ∧ ckA.gadgets = ck.gadgets := by
      split at hs4
      · obtain ⟨⟨r0, ck1⟩, hi, hs4⟩ := bind_eq_ok hs4
        cases r0 with
        | Ok l =>
          cases Result.ok_injective hs4
          obtain ⟨G1, hq, hck1, -⟩ := infer_sort_post hinv ho hi
          exact ⟨G1, hq, (congrArg check.Checker.gadgets hck1).trans rfl⟩
        | Err _ => cases Result.ok_injective hs4
      · cases Result.ok_injective hs4
        exact ⟨G, QuotePost.refl hinv ho, rfl⟩
    obtain ⟨GA, hqA, hgA⟩ := hA
    obtain ⟨⟨rd, ckB⟩, hd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases rd with
    | Err _ => ctor_err h hro
    | Ok val =>
      cases val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        unwind h
        ctor_err h hro
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
        have h' := Result.ok_injective h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
        cases hro
        obtain ⟨G2, va, vb, hpB, hckB, hRa, hRb, hconv⟩ :=
          checker_defeq_true (engineWorld ckA.en) hqA.inv hd
        have hgB : ckB.gadgets = ck.gadgets := ((congrArg check.Checker.gadgets hckB).trans rfl).trans hgA
        have hqAB := QuotePost.of_engine hqA.outer hpB
        have hqB := hqA.trans hqAB
        have hpv := slice_index_usize_eq hp
        obtain ⟨i, o', hcellp, hlocp⟩ := annotation_ok ho.store.terms.store.packed hpt
        obtain ⟨q, hvq, hgt⟩ := hpar hlt' p hpv
        obtain ⟨added, hadd⟩ := hqB.locals
        refine ⟨p, G2, q, rfl, hqB, hgI.of_eq hgB hqB.xN hqB.xL, .inl hgB,
          (hopen.push hvq hgt).grow hqB.xN hqB.locals, _, rf, refl, shapes, rfl, Layered.Nbe.vec_push hv3,
          ⟨fun _ => ⟨hpv, rfl, rfl, i, pt, o', va, vb, hqB.xN.cells _ _ hcellp, ?_,
            hRa.mono hqAB.wx (fun _ _ _ h => h), hRb.mono hqAB.wx (fun _ _ _ h => h),
            hconv.mono hqAB.wx (fun _ _ _ h => h)⟩,
          fun hge => absurd hge (Nat.not_le.mpr hlt')⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
        rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlocp).1]
        exact hlocp

private theorem ctor_field_shape_ok
    {np : Usize} {ps : Slice U32} {ctor c3 : inductive.Ctor} {opened : alloc.vec.Vec U32} {rl : U32}
    {f f1 : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {rf : alloc.vec.Vec U32}
    {names : Slice U32} {refl : Bool} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {ck ckA ckB : check.Checker} {count : Usize} {a : U32} {shape : Option (U32 × alloc.vec.Vec U32)}
    (hs5 : CtorStep.fieldShape (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, shapes) np ps ctor opened rl f inds lvls rf names refl shapes count a ckA =
      .ok (.inl (c3, f1, ckB, shape)))
    {G GA : Ghost} {Δ : Ctx} (hflag : ctor.d.unsafe_ = Δ.unsafe_)
    (hqA : QuotePost rows G Δ ck.en ckA.en GA) {ra : RawTerm}
    (ha : RawTermDenotes (termCell ck.en.t.scope) a ra) {qs : List (U32 × RawTerm)}
    (hopen : OpenedRun ck.en.t.scope ck.en.locals opened.val qs) (hvf : ValueFree ck.en.locals qs) :
  c3 = ctor ∧ f1 = f ∧
        ∃ GB, QuotePost rows GA Δ ckA.en ckB.en GB ∧
          (GadgetsInv ckA.en.t rows ckA.gadgets → GadgetsInv ckB.en.t rows ckB.gadgets) ∧ GadgetsStep ckA ckB ∧
          (f = .Restored → shape = none) ∧
        (f = .Positive → ∃ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) ∧
          (Δ.unsafe_ = false → PosOutcome ckA ckB rows (PosAvoid ckA.en.env nm)
            (PosIndep ckA.en.t.scope (alloc.vec.Vec.deref rf)) inds ps lvls a ra (alloc.vec.Vec.new U32)
            shape) ∧
          RecOutcome ckA ckB (alloc.vec.Vec.new U32) shape ∧ ShapeScope ckB qs ra shape ∧
          PosState ckA ckB rows) := by
  unfold CtorStep.fieldShape at hs5
  cases f with
  | Positive =>
    cases hcu : ctor.d.unsafe_ with
    | false =>
      simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hs5
      obtain ⟨⟨r1, ckB'⟩, hpos, hs5⟩ := bind_eq_ok hs5
      cases r1 with
      | Err _ => cases Result.ok_injective hs5
      | Ok po =>
        cases Result.ok_injective hs5
        obtain ⟨⟨GB, hqB⟩, hst, nm, hnm, hout⟩ := positive_ok hpos rfl hqA.outer.store
          hqA.outer.levels hqA.outer.inst hqA.outer.env hqA.inv hqA.outer (ha.mono hqA.xN.cells)
        exact ⟨rfl, rfl, GB, hqB, hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1, fun hf => (by cases hf),
          fun _ => ⟨nm, hnm, fun _ => hout, RecOutcome.of_pos hout, ShapeScope.of_pos hst hout, hst⟩⟩
    | true =>
      simp only [hcu, ↓reduceIte] at hs5
      obtain ⟨⟨r1, ckB'⟩, hrec, hs5⟩ := bind_eq_ok hs5
      cases r1 with
      | Err _ => cases Result.ok_injective hs5
      | Ok po =>
        cases Result.ok_injective hs5
        have hla : a.val < termLen ckA.en.t.scope := by
          obtain ⟨_, hc⟩ := rawTermDenotes_cell (ha.mono hqA.xN.cells)
          exact termCell_some_lt hqA.outer.store.terms.store.packed hc
        obtain ⟨⟨GB, hqB⟩, hgB, cache, hout⟩ := recursive_argument_ok hrec rfl hqA.inv hqA.outer hla
        exact ⟨rfl, rfl, GB, hqB, hgB, cache, fun hf => (by cases hf),
          fun _ => ⟨alloc.vec.Vec.from (inds.val.map (·.d.name)) (by simp), by simp [alloc.vec.Vec.from_val],
            fun hΔ => absurd (hcu.symm.trans (hflag.trans hΔ)) (by decide), hout,
            recursive_argument_scope hrec rfl hqA.inv hqA.outer hla (ha.mono hqA.xN.cells)
              (hopen.grow hqA.xN hqA.locals) (hvf.grow' hopen hqA.locals), PosState.of_quotePost hqB hgB cache⟩⟩
  | Restored =>
    cases Result.ok_injective hs5
    exact ⟨rfl, rfl, GA, QuotePost.refl hqA.inv hqA.outer, fun hg => hg, .inl rfl, fun _ => rfl,
      fun hf => by cases hf⟩

private theorem ctor_field_step_ok
    {np : Usize} {ps : Slice U32} {ctor : inductive.Ctor} {opened : alloc.vec.Vec U32} {rl : U32}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {rf : alloc.vec.Vec U32}
    {names : Slice U32} {refl : Bool} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)} {c' : inductive.check_ctor.closure}
    {k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    (hlt : ¬ count < np)
    (h : CtorStep.field (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, shapes) np ps ctor opened rl f inds lvls rf names refl shapes ck count a binder =
      .ok (r, ck', c', k0, k1, k2, k3))
    {o : Option U32} (hro : r = .Ok o)
    {G : Ghost} {Δ : Ctx} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    {ra : RawTerm} {ul : Lvl} {qs : List (U32 × RawTerm)}
    (hopen : OpenedRun ck.en.t.scope ck.en.locals opened.val qs)
    (hflag : ctor.d.unsafe_ = Δ.unsafe_) (ha : RawTermDenotes (termCell ck.en.t.scope) a ra)
    (hrl : LvlEval (arenaCell ck.en.t.u.levels) rl ul) (hvf : ValueFree ck.en.locals qs)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    CtorStepPost rows ck ck' G Δ np ps ctor opened rl ul f inds lvls rf names refl shapes count a ra qs o c'
      k0 k1 k2 k3 := by
  erw [CtorStep.fieldSplit] at h
  have hge : np.val ≤ count.val := Nat.le_of_not_lt hlt
  obtain ⟨⟨r0, ckA⟩, hi, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r0 with
  | Err _ => ctor_err h hro
  | Ok val =>
    obtain ⟨GA, hqA, hckA, τ, u, hlu, hRinf, hRwh, -⟩ := infer_sort_post hinv ho hi
    have hgIA : GadgetsInv ckA.en.t rows ckA.gadgets :=
      hgI.of_eq ((congrArg check.Checker.gadgets hckA).trans rfl) hqA.xN hqA.xL
    have hulA := hqA.lvl hrl
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
    cases s4 with
    | inr t =>
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hs4
        cases Result.ok_injective hs4
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs4
        obtain ⟨b2, hb2, hs4⟩ := bind_eq_ok hs4
        cases b2 with
        | true =>
          simp only [↓reduceIte] at hs4
          cases Result.ok_injective hs4
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          unwind hs4
          cases Result.ok_injective hs4
          ctor_err h hro
    | inl _ =>
      have hL : ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ := by
        cases b1 with
        | true =>
          left
          unfold universe.Terms.level_eq term.Universes.level_eq at hb1
          exact verified_universe_equivalent_sound_lvlEval hulA
            (LvlEval.zero (l := 0#u32) (by simpa using hqA.outer.levels.zeroAt0)) hb1
        | false =>
          right
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          obtain ⟨b2, hb2, hs4⟩ := bind_eq_ok hs4
          cases b2 with
          | true =>
            unfold universe.Terms.level_le term.Universes.level_le at hb2
            exact verified_universe_less_or_equal_sound_lvlEval hlu hulA hb2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs4
            unwind hs4
            cases Result.ok_injective hs4
      obtain ⟨s5, hs5, h⟩ := bind_eq_ok h
      have hS5e : ∀ t, s5 = .inr t → ∃ e, t.1 = .Err e := by
        intro t hs
        subst hs
        unfold CtorStep.fieldShape at hs5
        cases f with
        | Positive =>
          cases hcu : ctor.d.unsafe_ <;> simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hs5 <;>
          · obtain ⟨⟨r1, ckB'⟩, -, hs5⟩ := bind_eq_ok hs5
            cases r1 with
            | Err e =>
              cases Result.ok_injective hs5
              exact ⟨e, rfl⟩
            | Ok _ => cases Result.ok_injective hs5
        | Restored => cases Result.ok_injective hs5
      cases s5 with
      | inr t =>
        obtain ⟨e, he⟩ := hS5e t rfl
        have ht := Result.ok_injective h
        subst ht
        rw [show r = .Err e from he] at hro
        cases hro
      | inl p5 =>
        obtain ⟨c3, f1, ckB, shape⟩ := p5
        obtain ⟨hc3, hf1, GB, hqAB, hgAB, cacheAB, hRes, hPosC⟩ := ctor_field_shape_ok hs5 hflag hqA ha hopen hvf
        subst c3 f1
        have hqB := hqA.trans hqAB
        obtain ⟨s6, hs6, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
        obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
        obtain ⟨⟨a1, ckC⟩, hun, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨g, rfl, hsomeg, hnoneg, hunr⟩ := unannotated_ok hqB.outer.store.terms.store hun
        have hgg : GadgetsInv ckB.en.t rows (some g) := gadgets_after hqB.outer.store.terms.store hqB.outer.env.table
          (hgAB hgIA) hsomeg hnoneg
        obtain ⟨⟨x, ckD⟩, hloc, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨ra1, hra1, hUn⟩ := hunr ra (ha.mono hqB.xN.cells)
        obtain ⟨xi, hxi, hlocD, hcellx, hgadD, hqD⟩ :=
          checker_local_post (ck := { ckB with gadgets := some g }) hqB.inv hqB.outer hloc
        have hxi' : xi.val = ckB.en.locals.val.length := hxi
        have hlocD' : ckD.en.locals.val = ckB.en.locals.val ++ [(a1, none)] := hlocD
        have hqBD : QuotePost rows GB Δ ckB.en ckD.en GB := hqD
        have cacheB : GadgetsStep ck ckB :=
          GadgetsStep.trans (.inl ((congrArg check.Checker.gadgets hckA).trans rfl)) cacheAB
            hqA.outer.store.terms.store hqB.outer.store.terms.store hqAB.xN hqAB.xL hqAB.env hqAB.context
        have cacheBD : GadgetsStep ckB ckD :=
          .of_call hsomeg hnoneg hgadD hqB.outer.store.terms.store hqD.outer.store.terms.store hqBD.xN hqBD.xL hqBD.env hqBD.context
        have cacheD := cacheB.trans cacheBD hqB.outer.store.terms.store hqD.outer.store.terms.store hqBD.xN hqBD.xL hqBD.env hqBD.context
        have hqAD := hqAB.trans hqBD
        have hqCD := hqA.trans hqAD
        have hlA : ck.en.locals.val.length ≤ ckA.en.locals.val.length := by
          obtain ⟨ad, had⟩ := hqA.locals
          rw [had]; simp
        have hlB : ckA.en.locals.val.length ≤ ckB.en.locals.val.length := by
          obtain ⟨ad, had⟩ := hqAB.locals
          rw [had]; simp
        have hqs_lt : ∀ p ∈ qs, p.1.val < ck.en.locals.val.length := fun p hp => by
          obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hopen.1 _ hp
          exact hv.lt_len
        have hlocx : ckD.en.locals.val[xi.val]? = some (a1, none) := by rw [hlocD', hxi']; simp
        have hvx : VarOK ckD.en.t.scope ckD.en.locals x (xi, ra1) :=
          ⟨a1, none, hcellx, hlocx, hra1.mono hqBD.xN.cells⟩
        have hrunD : OpenedRun ckD.en.t.scope ckD.en.locals (opened.val ++ [x]) (qs ++ [(xi, ra1)]) :=
          (hopen.grow hqCD.xN hqCD.locals).push hvx (fun p hp => by have := hqs_lt p hp; simp only; omega)
        have hlenx : ck.en.locals.val.length ≤ xi.val := by omega
        have hFC : ∀ {en' : nbe.Engine} {G' : Ghost}, QuotePost rows GB Δ ckD.en en' G' →
            FieldCert (engineWorld en') G'.locals Δ a ul := fun hq =>
          ⟨τ, u, hRinf.mono (hqAD.trans hq).wx (hqAD.trans hq).ghost.locals,
            hRwh.mono (hqAD.trans hq).wx (hqAD.trans hq).ghost.locals, hL⟩
        have hT := h
        clear h
        cases shape with
        | none =>
          obtain ⟨v3, hv3, hT⟩ := bind_eq_ok hT
          obtain ⟨v4, hv4, hT⟩ := bind_eq_ok hT
          have h' := Result.ok_injective hT
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
          cases hro
          refine ⟨x, GB, (xi, ra1), rfl, hqCD, hgg.of_eq hgadD hqBD.xN hqBD.xL, cacheD, hrunD, v4, rf, b3, v3, rfl,
            Layered.Nbe.vec_push hv4, ⟨fun hlt' => absurd hge (Nat.not_le.mpr hlt'),
            fun _ => ⟨hFC (QuotePost.refl hqD.inv hqD.outer), hlenx, ⟨a1, hlocx⟩,
              ⟨g, hgadD, (hgg g rfl).mono hqBD.xN hqBD.xL, hUn⟩,
              fun _ => ⟨Layered.Nbe.vec_push hv3, rfl⟩, fun hP => ?_⟩⟩,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
          obtain ⟨nm, hnm, hpos, -, hscope, hst⟩ := hPosC hP
          exact ⟨ckA, ckB, nm, none, hnm, hst, hgIA, ha.mono hqA.xN.cells, hqA.env, hqA.context, hqA.xN, hxi', hqA.locals, hqBD.xN, hqBD.xL, hqBD.locals, fun _ h => cacheBD.keep h, ⟨hpos, hscope⟩,
            .inl ⟨rfl, Layered.Nbe.vec_push hv3, rfl⟩⟩
        | some pr =>
          obtain ⟨fam, xs⟩ := pr
          cases f with
          | Restored => cases hRes rfl
          | Positive =>
          obtain ⟨nm, hnm, hpos, hrecO, hscope, hst⟩ := hPosC rfl
          obtain ⟨pps, hpwR, hgeR, hsome⟩ := hrecO
          obtain ⟨⟨rfam, hfam⟩, -, hfor⟩ := hsome fam xs rfl
          have hfor' : List.Forall₂ (VarOK ckB.en.t.scope ckB.en.locals) xs.val pps := by
            simpa using hfor
          obtain ⟨binders, hbin, hT⟩ := bind_eq_ok hT
          rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hbin
          cases Result.ok_injective hbin
          obtain ⟨iter, hiter, hT⟩ := bind_eq_ok hT
          unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
            core.slice.Slice.iter at hiter
          cases Result.ok_injective hiter
          obtain ⟨binders1, hb1, hT⟩ := bind_eq_ok hT
          have hb1v : (alloc.vec.Vec.deref binders1).val = opened.val ++ xs.val := by
            have := ctor_binders_loop_ok _ _ _ hb1
            simp only [sliceRest, List.drop_zero] at this
            have hsl : xs.slice.val = xs.val := rfl
            rw [← hsl, ← this]
            simp [alloc.vec.Vec.deref]
          obtain ⟨⟨i3, ckE⟩, hbind, hT⟩ := bind_eq_ok hT
          simp only [Aeneas.Std.uncurry_apply_pair] at hT
          obtain ⟨v3, hv3, hT⟩ := bind_eq_ok hT
          obtain ⟨v4, hv4, hT⟩ := bind_eq_ok hT
          obtain ⟨v5, hv5, hT⟩ := bind_eq_ok hT
          have hvars : List.Forall₂ (VarOK ckD.en.t.scope ckD.en.locals)
              (alloc.vec.Vec.deref binders1).val (qs ++ pps) := by
            rw [hb1v]
            exact forall₂_append' (hopen.1.imp (fun _ _ hv => hv.grow hqCD.xN hqCD.locals))
              (hfor'.imp (fun _ _ hv => hv.grow hqBD.xN hqBD.locals))
          have hpw : ((qs ++ pps).map (fun p : U32 × RawTerm => p.1.val)).Pairwise (· < ·) := by
            rw [List.pairwise_map, List.pairwise_append]
            refine ⟨hopen.2, List.pairwise_map.mp hpwR, fun p hp p' hp' => ?_⟩
            have h1 := hqs_lt p hp
            have h2 := hgeR p' hp'
            have h3 : ck.en.locals.val.length ≤ ckA.en.locals.val.length := by
              obtain ⟨added, hadded⟩ := hqA.locals
              rw [hadded]; simp
            omega
          have hbd : ∀ n ∈ (qs ++ pps).map (fun p : U32 × RawTerm => p.1.val), n < ckB.en.locals.val.length := by
            intro n hn
            simp only [List.map_append, List.mem_append, List.mem_map] at hn
            rcases hn with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
            · have := hqs_lt p hp
              omega
            · obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hfor' _ hp
              exact hv.lt_len
          have hlen := pairwise_lt_length_le hpw hbd
          simp only [List.length_map] at hlen
          have hxb : xi.val < 2 ^ 32 := xi.hBounds
          have hsmall : (alloc.vec.Vec.deref binders1).val.length < 2 ^ 32 := by
            rw [hvars.length_eq]
            omega
          obtain ⟨hqE, hri3⟩ := checker_bind_post hqD.inv hqD.outer (by rw [hlocD']; simp)
            hvars hsmall (hfam.mono hqBD.xN.cells) hbind
          have hgadE := (checker_bind_gadgets hbind).trans hgadD
          have cacheDE : GadgetsStep ckD ckE := .inl (checker_bind_gadgets hbind)
          have hqDE := hqCD.trans hqE
          obtain ⟨adE, hadE⟩ := hqE.locals
          have h' := Result.ok_injective hT
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
          cases hro
          refine ⟨x, GB, (xi, ra1), rfl, hqDE, hgg.of_eq hgadE (hqBD.xN.trans hqE.xN) (hqBD.xL.trans hqE.xL),
            cacheD.trans cacheDE hqD.outer.store.terms.store hqE.outer.store.terms.store hqE.xN hqE.xL hqE.env hqE.context, hrunD.grow hqE.xN hqE.locals, v5, v4, b3, v3, rfl,
            Layered.Nbe.vec_push hv5, ⟨fun hlt' => absurd hge (Nat.not_le.mpr hlt'),
            fun _ => ⟨hFC hqE, hlenx, ⟨a1, by rw [hadE, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlocx).1]; exact hlocx⟩,
              ⟨g, hgadE, (hgg g rfl).mono (hqBD.xN.trans hqE.xN) (hqBD.xL.trans hqE.xL), hUn⟩, fun hf => (by cases hf),
              fun _ => ⟨ckA, ckB, nm, some (fam, xs), hnm, hst, hgIA,
                ha.mono hqA.xN.cells, hqA.env, hqA.context, hqA.xN, hxi', hqA.locals, hqBD.xN.trans hqE.xN, hqBD.xL.trans hqE.xL,
                (hqBD.trans hqE).locals, fun _ h => cacheDE.keep (cacheBD.keep h), ⟨hpos, hscope⟩, .inr ⟨fam, xs, i3, pps, rfam, rfl, Layered.Nbe.vec_push hv3,
                  Layered.Nbe.vec_push hv4, hfor'.imp (fun _ _ hv => hv.grow (hqBD.xN.trans hqE.xN)
                    (hqBD.trans hqE).locals), hfam.mono (hqBD.xN.trans hqE.xN).cells, hri3⟩⟩⟩⟩,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- `inductive::check_ctor`'s `Checker::telescope` callback: at a
parameter position it binds the block's parameter, whose type converts with the domain; at a field
position it checks that the domain is a type whose sort lies below the block's level (or the block is a
proposition), walks a `Positive` field positively (an unsafe constructor's only for its recursive argument), opens a
fresh local for the field and, for a recursive field, records its shape. -/
theorem ctor_step_ok
    {np : Usize} {ps : Slice U32} {ctor : inductive.Ctor} {opened : alloc.vec.Vec U32} {rl : U32}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {rf : alloc.vec.Vec U32}
    {names : Slice U32} {refl : Bool} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)} {c' : inductive.check_ctor.closure}
    {k0 k1 k2 k3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    (h : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, shapes) (ck, count, a, binder) =
      Result.ok (r, ck', c', k0, k1, k2, k3))
    {o : Option U32} (hro : r = .Ok o)
    {G : Ghost} {Δ : Ctx} (hflag : ctor.d.unsafe_ = Δ.unsafe_) (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) {ra : RawTerm} (ha : RawTermDenotes (termCell ck.en.t.scope) a ra)
    {ul : Lvl} (hrl : LvlEval (arenaCell ck.en.t.u.levels) rl ul) {qs : List (U32 × RawTerm)}
    (hopen : OpenedRun ck.en.t.scope ck.en.locals opened.val qs) (hvf : ValueFree ck.en.locals qs)
    (hpar : count.val < np.val → ∀ p, ps.val[count.val]? = some p →
      ∃ q, VarOK ck.en.t.scope ck.en.locals p q ∧ ∀ t ∈ qs, t.1.val < q.1.val)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ x G' q, o = some x ∧ QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧
      OpenedRun ck'.en.t.scope ck'.en.locals (opened.val ++ [x]) (qs ++ [q]) ∧
      ∃ opened' rf' refl' shapes', c' = (np, ps, ctor, opened', rl, f, inds, lvls, rf', names, refl', shapes') ∧
        opened'.val = opened.val ++ [x] ∧
        (count.val < np.val → ps.val[count.val]? = some x ∧ rf' = rf ∧ shapes' = shapes ∧
          ParamCert (engineWorld ck'.en) G'.locals Δ ck'.en a x) ∧
        (np.val ≤ count.val → FieldCert (engineWorld ck'.en) G'.locals Δ a ul ∧
          ck.en.locals.val.length ≤ q.1.val ∧ (∃ a1, ck'.en.locals.val[q.1.val]? = some (a1, none)) ∧
          (∃ g, ck'.gadgets = some g ∧ GadgetsOK ck'.en.t rows g ∧ Unannotates g.unary.val g.binary.val ra q.2) ∧
          (f = .Restored → shapes'.val = shapes.val ++ [none] ∧ rf' = rf) ∧
          (f = .Positive → ∃ (cA cB : check.Checker) (nm : alloc.vec.Vec U32)
              (po : Option (U32 × alloc.vec.Vec U32)),
            nm.val = inds.val.map (·.d.name) ∧ PosState cA cB rows ∧ GadgetsInv cA.en.t rows cA.gadgets ∧
            RawTermDenotes (termCell cA.en.t.scope) a ra ∧
            cA.en.env = ck.en.env ∧ cA.en.context = ck.en.context ∧
            TermArenasExtend ck.en.t.scope cA.en.t.scope ∧ q.1.val = cB.en.locals.val.length ∧
            (∃ added, cA.en.locals.val = ck.en.locals.val ++ added) ∧
            TermArenasExtend cB.en.t.scope ck'.en.t.scope ∧
            ArenaExtends cB.en.t.u.levels ck'.en.t.u.levels ∧
            (∃ added, ck'.en.locals.val = cB.en.locals.val ++ added) ∧
            (∀ g, cB.gadgets = some g → ck'.gadgets = some g) ∧
            ((Δ.unsafe_ = false → PosOutcome cA cB rows (PosAvoid cA.en.env nm)
              (PosIndep cA.en.t.scope (alloc.vec.Vec.deref rf)) inds ps lvls a ra (alloc.vec.Vec.new U32) po) ∧
              ShapeScope cB qs ra po) ∧
            ((po = none ∧ shapes'.val = shapes.val ++ [none] ∧ rf' = rf) ∨
              ∃ fam xs i3 pps rfam, po = some (fam, xs) ∧
                shapes'.val = shapes.val ++ [some (i3, alloc.vec.Vec.len xs)] ∧ rf'.val = rf.val ++ [x] ∧
                List.Forall₂ (VarOK ck'.en.t.scope ck'.en.locals) xs.val pps ∧
                RawTermDenotes (termCell ck'.en.t.scope) fam rfam ∧
                RawTermDenotes (termCell ck'.en.t.scope) i3 (bindRaw false (qs ++ pps) rfam)))) ∧
        StepBacks np ps ctor opened rl f inds lvls rf names refl shapes k0 k1 k2 k3 := by
  erw [CtorStep.split] at h
  change (if count < np then _ else _) = _ at h
  split at h
  · rename_i hlt
    simpa only [CtorStepPost, CtorArg, and_assoc] using ctor_parameter_step_ok hlt h hro hinv ho (ra := ra) (ul := ul) hopen hpar hgI
  · rename_i hlt
    simpa only [CtorStepPost, CtorArg, and_assoc] using ctor_field_step_ok hlt h hro hinv ho hopen hflag ha hrl hvf hgI

/-! ### The telescope walk -/

theorem varOK_args {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {vs : List U32} {qs : List (U32 × RawTerm)}, List.Forall₂ (VarOK nodes locals) vs qs →
      List.Forall₂ (RawTermDenotes (termCell nodes)) vs (qs.map fun q => RawTerm.free q.1)
  | _, _, .nil => .nil
  | _, _, .cons ⟨_, _, hc, _, _⟩ t => .cons (.free hc) (varOK_args t)

theorem forall₂_last {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : List.Forall₂ R (l1 ++ [a]) (l2 ++ [b])) : R a b := by
  have hl := h.length_eq
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
  have := h.get (i := l1.length) (by simp) (by simp [hl])
  simpa [hl] using this

theorem CtorArg.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {ck ck' ck'' : check.Checker}
    {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {count : Nat} {ra : RawTerm} {a x : U32} {q : U32 × RawTerm} {qs : List (U32 × RawTerm)}
    {rf rf' : alloc.vec.Vec U32} {shapes shapes' : alloc.vec.Vec (Option (U32 × Usize))}
    (h : CtorArg rows W T Δ ck ck' np ps ul f inds lvls count ra a x q qs rf rf' shapes shapes')
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend ck'.en.t.scope ck''.en.t.scope)
    (hl : ArenaExtends ck'.en.t.u.levels ck''.en.t.u.levels)
    (hloc : ∃ added, ck''.en.locals.val = ck'.en.locals.val ++ added)
    (keep : ∀ g, ck'.gadgets = some g → ck''.gadgets = some g) :
    CtorArg rows W' T' Δ ck ck'' np ps ul f inds lvls count ra a x q qs rf rf' shapes shapes' := by
  obtain ⟨added, hadd⟩ := hloc
  have hlk : ∀ {i : Nat} {y : U32 × Option U32}, ck'.en.locals.val[i]? = some y →
      ck''.en.locals.val[i]? = some y := fun hy => by
    rw [hadd, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]
    exact hy
  obtain ⟨hP, hFd⟩ := h
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨h1, h2, h3, i, pt, o, va, vb, hc, hl', hRa, hRb, hcv⟩ := hP hlt
    exact ⟨h1, h2, h3, i, pt, o, va, vb, hn.cells _ _ hc, hlk hl', hRa.mono hX hg, hRb.mono hX hg, hcv.mono hX hg⟩
  · obtain ⟨⟨τ, u, hR1, hR2, hL⟩, hlen, ⟨a1, ha1⟩, hun, hres, hpos⟩ := hFd hge
    refine ⟨⟨τ, u, hR1.mono hX hg, hR2.mono hX hg, hL⟩, hlen, ⟨a1, hlk ha1⟩,
      hun.imp fun _ ⟨heq, hgo, hu⟩ => ⟨keep _ heq, hgo.mono hn hl, hu⟩, hres, fun hf => ?_⟩
    obtain ⟨cA, cB, nm, po, hnm, hst, hgA, hra, hE0, hC0, hX0, hq0, hlA, hxN, hxL, ⟨ad2, had2⟩, keepB, hout, hsh⟩ := hpos hf
    refine ⟨cA, cB, nm, po, hnm, hst, hgA, hra, hE0, hC0, hX0, hq0, hlA, hxN.trans hn, hxL.trans hl,
      ⟨ad2 ++ added, by rw [hadd, had2, List.append_assoc]⟩, fun _ h => keep _ (keepB _ h), hout, ?_⟩
    rcases hsh with h0 | ⟨fam, xs, i3, pps, rfam, h1, h2, h3, hfor, hfam, hi3⟩
    · exact .inl h0
    · exact .inr ⟨fam, xs, i3, pps, rfam, h1, h2, h3, hfor.imp (fun _ _ hv => hv.grow hn ⟨added, hadd⟩),
        hfam.mono hn.cells, hi3.mono hn.cells⟩

/-- A telescope step keeps the recursive fields or appends its own handle. -/
theorem CtorArg.rf_sub {W : World} {T : LocalTable} {Δ : Ctx} {ck ck' : check.Checker}
    {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {count : Nat} {ra : RawTerm} {a x : U32} {q : U32 × RawTerm} {qs : List (U32 × RawTerm)}
    {rf rf' : alloc.vec.Vec U32} {shapes shapes' : alloc.vec.Vec (Option (U32 × Usize))}
    (h : CtorArg rows W T Δ ck ck' np ps ul f inds lvls count ra a x q qs rf rf' shapes shapes') :
    ∀ y ∈ rf'.val, y ∈ rf.val ∨ y = x := by
  obtain ⟨hP, hFd⟩ := h
  intro y hy
  by_cases hlt : count < np.val
  · obtain ⟨-, hrf, -, -⟩ := hP hlt
    rw [hrf] at hy
    exact .inl hy
  · obtain ⟨-, -, -, -, hres, hpos⟩ := hFd (Nat.le_of_not_lt hlt)
    cases f with
    | Restored =>
      obtain ⟨-, hrf⟩ := hres rfl
      rw [hrf] at hy
      exact .inl hy
    | Positive =>
      obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := hpos rfl
      rcases hsh with ⟨-, -, hrf⟩ | ⟨_, _, _, _, _, -, -, hrf, -⟩
      · rw [hrf] at hy
        exact .inl hy
      · rw [hrf] at hy
        rcases List.mem_append.mp hy with h1 | h1
        · exact .inl h1
        · exact .inr (List.mem_singleton.mp h1)

/-- A telescope walk in the term store `nodes`: each step reads a Π node at the current body and binds
`x` for its domain, moving the walk state along the step relation `P`; the walk stops at a body that is
not a Π node. -/
inductive CtorTele {σ : Type} (nodes : Nat → Option expr_ast.Node) (P : σ → U32 → U32 → σ → Prop) :
    σ → U32 → List U32 → σ → U32 → Prop
  | stop {s : σ} {e : U32} {n : expr_ast.Node} : nodes e.val = some n → (∀ a b, n ≠ .Pi a b) →
      CtorTele nodes P s e ([] : List _) s e
  | pi {s s' s'' : σ} {e a b x ef : U32} {xs : List U32} : nodes e.val = some (.Pi a b) → P s a x s' →
      CtorTele nodes P s' b xs s'' ef → CtorTele nodes P s e (x :: xs) s'' ef

/-- `check_ctor`'s telescope step in the walk state (the handles' locals and raw types, the recursive
fields, the shapes): `x` is bound for the domain `a` instantiated at the handles so far by a step run
on the checker `ck0`, which shares `ckF`'s environment and context and holds the handles' locals and
the recursive fields' `Free` nodes; the certificate is read in the checker `ckF`. -/
def CtorStep (rows : U32 → Option env.Decl) (W : World) (T : LocalTable) (Δ : Ctx) (ckF : check.Checker)
    (np : Usize) (ps : Slice U32) (ul : Lvl) (f : inductive.Fields) (inds : Slice inductive.Ind) (lvls : Slice U32)
    (s : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))) (a x : U32)
    (s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))) : Prop :=
  ∃ (ck0 : check.Checker) (q : U32 × RawTerm) (ra : RawTerm) (d : U32), s'.1 = s.1 ++ [q] ∧
    (∀ y ∈ s.2.1.val, ∃ j, termCell ck0.en.t.scope y.val = some (.Free j)) ∧
    ck0.en.env = ckF.en.env ∧ ck0.en.context = ckF.en.context ∧
    (∀ p ∈ s.1, p.1.val < ck0.en.locals.val.length) ∧
    RawTermDenotes (termCell ckF.en.t.scope) a ra ∧
    RawTermDenotes (termCell ckF.en.t.scope) d (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0) ∧
    CtorArg rows W T Δ ck0 ckF np ps ul f inds lvls s.1.length (ra.substBlock (s.1.map fun q => RawTerm.free q.1) 0)
      d x q s.1 s.2.1 s'.2.1 s.2.2 s'.2.2

/-- The backward functions of `check_ctor`'s telescope project the fields they write back. -/
def ProjBacks (k0 k1 : inductive.check_ctor.closure → alloc.vec.Vec U32) (k2 : inductive.check_ctor.closure → Bool)
    (k3 : inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))) : Prop :=
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, k0 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) = a3) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, k1 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) = a8) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, k2 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) = a10) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, k3 (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) = a11)

private theorem ctor_param_at {nodes : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {ps : List U32} {pqs qs : List (U32 × RawTerm)} {k np : Nat}
    (hps : OpenedRun nodes locals ps pqs) (hpre : k ≤ np → qs = pqs.take k)
    (hlt : k < np) (p : U32) (hp : ps[k]? = some p) :
    ∃ q, VarOK nodes locals p q ∧ ∀ t ∈ qs, t.1.val < q.1.val := by
  obtain ⟨hlt', hpv⟩ := List.getElem?_eq_some_iff.mp hp
  have hlp : k < pqs.length := by rw [← hps.1.length_eq]; exact hlt'
  refine ⟨pqs[k], ?_, fun t ht => ?_⟩
  · have := hps.1.get (i := k) hlt' hlp
    simp only [List.get_eq_getElem] at this
    rwa [hpv] at this
  · rw [hpre hlt.le] at ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [List.getElem_take]
    rw [List.length_take] at hj
    exact List.pairwise_iff_getElem.mp hps.2 j k (by omega) hlp (by omega)

/-- `Checker::telescope` for `inductive::check_ctor`: an accepted walk
peels the Π binders of the constructor type, instantiating each domain at the handles bound so far and
binding the next handle by the telescope step, and ends with the instantiated residual. -/
theorem ctor_tele_loop_ok :
    ∀ (back back1 : inductive.check_ctor.closure → alloc.vec.Vec U32) (back2 : inductive.check_ctor.closure → Bool)
      (back3 : inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))) (self : check.Checker)
      (next : inductive.check_ctor.closure) (values : alloc.vec.Vec U32) (body : U32)
      (out : (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)) × check.Checker ×
        inductive.check_ctor.closure × (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
        (inductive.check_ctor.closure → alloc.vec.Vec U32) × (inductive.check_ctor.closure → Bool) ×
        (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize)))),
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 self next values body = Result.ok out →
      ∀ (np : Usize) (ps : Slice U32) (ctor : inductive.Ctor) (opened : alloc.vec.Vec U32) (rl : U32)
        (f : inductive.Fields) (inds : Slice inductive.Ind) (lvls : Slice U32) (rf : alloc.vec.Vec U32)
        (names : Slice U32) (refl : Bool) (shapes : alloc.vec.Vec (Option (U32 × Usize))),
      next = (np, ps, ctor, opened, rl, f, inds, lvls, rf, names, refl, shapes) → opened.val = values.val →
      ProjBacks back back1 back2 back3 →
      ∀ (G : Ghost) (Δ : Ctx), ctor.d.unsafe_ = Δ.unsafe_ → Inv (engineWorld self.en) G Δ self.en →
        OuterOK rows self.en →
        ∀ rb, RawTermDenotes (termCell self.en.t.scope) body rb →
      ∀ ul, LvlEval (arenaCell self.en.t.u.levels) rl ul →
      ∀ qs pqs, OpenedRun self.en.t.scope self.en.locals values.val qs →
        OpenedRun self.en.t.scope self.en.locals ps.val pqs →
        ValueFree self.en.locals qs → ValueFree self.en.locals pqs →
        (values.val.length ≤ np.val → qs = pqs.take values.val.length) →
        (∀ y ∈ rf.val, y ∈ values.val) → GadgetsInv self.en.t rows self.gadgets →
      ∀ vs rest ckF nextF k0 k1 k2 k3, out = (.Ok (vs, rest), ckF, nextF, k0, k1, k2, k3) →
        ∃ GF xs qsF rfF reflF shF bodyF rbF, QuotePost rows G Δ self.en ckF.en GF ∧
          GadgetsInv ckF.en.t rows ckF.gadgets ∧ GadgetsStep self ckF ∧ nextF = (np, ps, ctor, vs, rl, f, inds, lvls, rfF, names, reflF, shF) ∧ vs.val = values.val ++ xs ∧
          OpenedRun ckF.en.t.scope ckF.en.locals vs.val qsF ∧
          CtorTele (termCell ckF.en.t.scope)
            (CtorStep rows (engineWorld ckF.en) GF.locals Δ ckF np ps ul f inds lvls)
            (qs, rf, shapes) body xs (qsF, rfF, shF) bodyF ∧
          RawTermDenotes (termCell ckF.en.t.scope) bodyF rbF ∧
          RawTermDenotes (termCell ckF.en.t.scope) rest
            (rbF.substBlock (qsF.map fun q => RawTerm.free q.1) 0) ∧
          ProjBacks k0 k1 k2 k3 := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro loop ih back back1 back2 back3 self next values body out h np ps ctor opened rl f inds lvls rf names refl
    shapes hnext hov hB G Δ hsafe hinv ho rb hrb ul hrl qs pqs hopen hps hvf hvfp hpre hrfv hgI vs rest ckF nextF k0 k1
    k2 k3 hout
  subst hnext hout
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at h
  obtain ⟨nv, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hcell⟩ := rawTermDenotes_cell hrb
  have hnv := view_node_cell ho.store.terms.store.packed ho.store.terms.store.extra hview hcell
  have hdv : (alloc.vec.Vec.deref values).val = values.val := by simp [alloc.vec.Vec.deref]
  have hvargs : List.Forall₂ (RawTermDenotes (termCell self.en.t.scope)) (alloc.vec.Vec.deref values).val
      (qs.map fun q => RawTerm.free q.1) := by
    rw [hdv]; exact varOK_args hopen.1
  have hloc : (alloc.vec.Vec.deref values).val ≠ [] → self.en.locals.val ≠ [] := by
    intro hne hnil
    rw [hdv] at hne
    have hl : 0 < qs.length := by
      rw [← hopen.1.length_eq]
      exact Nat.pos_of_ne_zero (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hopen.1 _ (List.getElem_mem hl)
    have := hv.lt_len
    rw [hnil] at this
    simp at this
  cases nv with
  | Pi a b1 =>
    subst n
    obtain ⟨ra, rb1, rfl, hra, hrb1⟩ := raw_inv hcell hrb
    obtain ⟨⟨d, t⟩, hsm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hqS, hrd⟩ := subst_many_post hinv ho hloc hra hvargs hsm
    obtain ⟨⟨r, self1, next1, cm0, cm1, cm2, cm3⟩, hcm, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hlenv : (alloc.vec.Vec.len values).val = values.val.length := by simp [alloc.vec.Vec.len]
    have hcq : values.val.length = qs.length := hopen.1.length_eq
    have hpq : ps.val.length = pqs.length := hps.1.length_eq
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨x, G1, q, rfl, hq1, hgI1, cache1, hrun1, opened', rf', refl', shapes', rfl, hop', hpar1, hfld1, hbk⟩ :=
        ctor_step_ok hcm rfl hsafe hqS.inv hqS.outer hrd (hqS.lvl hrl)
          (by rw [hov]; exact hopen.grow hqS.xN hqS.locals) (hvf.grow' hopen hqS.locals)
          (by rw [hlenv]; exact ctor_param_at (hps.grow hqS.xN hqS.locals) hpre)
          (hgI.of_eq rfl hqS.xN hqS.xL)
      rw [hlenv, hcq] at hpar1 hfld1
      obtain ⟨values1, hv1, h⟩ := bind_eq_ok h
      have hv1v := Layered.Nbe.vec_push hv1
      have paramEq (hlt : qs.length < np.val) : ∃ hlp : qs.length < pqs.length, q = pqs[qs.length] := by
        obtain ⟨hpx, -, -, -⟩ := hpar1 hlt
        obtain ⟨hlt', hpv⟩ := List.getElem?_eq_some_iff.mp hpx
        have hlp : qs.length < pqs.length := by rw [← hpq]; exact hlt'
        have h1 : VarOK self1.en.t.scope self1.en.locals x pqs[qs.length] := by
          have := hps.1.get (i := qs.length) hlt' hlp
          simp only [List.get_eq_getElem] at this
          rw [hpv] at this
          exact this.grow (hqS.xN.trans hq1.xN) (hqS.trans hq1).locals
        exact ⟨hlp, VarOK.functional (forall₂_last hrun1.1) h1⟩
      have hpre1 : values1.val.length ≤ np.val → qs ++ [q] = pqs.take values1.val.length := by
        intro hle
        rw [hv1v, List.length_append, List.length_singleton] at hle ⊢
        have hlt : qs.length < np.val := by omega
        obtain ⟨hlp, h2⟩ := paramEq hlt
        have hqe := hpre (by omega)
        rw [hcq] at hqe
        rw [h2, List.take_add_one, hcq, List.getElem?_eq_getElem hlp, ← hqe]
        simp
      have hvf1 : ValueFree self1.en.locals (qs ++ [q]) := by
        intro q' hq' ty val hk
        rcases List.mem_append.mp hq' with hq' | hq'
        · exact hvf.grow' hopen (hqS.trans hq1).locals q' hq' ty val hk
        · rw [List.mem_singleton] at hq'
          subst hq'
          by_cases hlt : qs.length < np.val
          · obtain ⟨hlp, h2⟩ := paramEq hlt
            rw [h2] at hk
            exact hvfp.grow' hps (hqS.trans hq1).locals _ (List.getElem_mem hlp) ty val hk
          · obtain ⟨-, -, ⟨a1, hloc1⟩, -⟩ := hfld1 (Nat.le_of_not_lt hlt)
            rw [hloc1] at hk
            cases hk
            rfl
      obtain ⟨GF, xs, qsF, rfF, reflF, shF, bodyF, rbF, hqR, hgIF, cacheR, hnF, hvsF, hrunF, htele, hbF, hrestF, hbkF⟩ :=
        ih _ _ _ _ self1 _ values1 b1 _ h np ps ctor opened' rl f inds lvls rf' names refl' shapes' rfl
          (by rw [hop', hov, hv1v])
          (by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 <;>
              simp only [hbk.1, hbk.2.1, hbk.2.2.1, hbk.2.2.2]
            · exact hB.1 _ _ _ _ _ _ _ _ _ _ _ _
            · exact hB.2.1 _ _ _ _ _ _ _ _ _ _ _ _
            · exact hB.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _
            · exact hB.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _)
          G1 Δ hsafe hq1.inv hq1.outer rb1 (hrb1.mono (hqS.xN.trans hq1.xN).cells) ul (hq1.lvl (hqS.lvl hrl))
          (qs ++ [q]) pqs (by rw [hv1v, ← hov]; exact hrun1)
          (hps.grow (hqS.xN.trans hq1.xN) (hqS.trans hq1).locals) hvf1
          (hvfp.grow' hps (hqS.trans hq1).locals) hpre1
          (fun y hy => by
            rw [hv1v]
            rcases CtorArg.rf_sub (rows := rows) (W := engineWorld self1.en) (T := G1.locals) (Δ := Δ)
                ⟨hpar1, hfld1⟩ y hy with h1 | rfl
            · exact List.mem_append_left _ (hov ▸ hrfv y h1)
            · exact List.mem_append_right _ (List.mem_singleton_self _))
          hgI1 vs rest ckF nextF k0 k1 k2 k3 rfl
      have hxF : TermArenasExtend self.en.t.scope ckF.en.t.scope := hqS.xN.trans (hq1.xN.trans hqR.xN)
      have hstep : CtorStep rows (engineWorld ckF.en) GF.locals Δ ckF np ps ul f inds lvls (qs, rf, shapes) a x
          (qs ++ [q], rf', shapes') :=
        ⟨{ self with en := { self.en with t := t } }, q, ra, d, rfl,
          (fun y hy => by
            obtain ⟨qy, _, hqy⟩ := List.Forall₂.mem_left hopen.1 (hrfv y hy)
            obtain ⟨_, _, hcy, _, _⟩ := hqy
            exact ⟨_, hqS.xN.cells _ _ hcy⟩),
          ((hqS.trans hq1).trans hqR).env.symm, ((hqS.trans hq1).trans hqR).context.symm,
          (fun p hp => by
            obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hopen.1 _ hp
            exact hv.lt_len),
          hra.mono hxF.cells, hrd.mono (hq1.xN.trans hqR.xN).cells,
          CtorArg.mono (ck' := self1) ⟨hpar1, hfld1⟩ hqR.wx hqR.ghost.locals hqR.xN hqR.xL hqR.locals (fun _ h => cacheR.keep h)⟩
      refine ⟨GF, x :: xs, qsF, rfF, reflF, shF, bodyF, rbF, (hqS.trans hq1).trans hqR, hgIF,
        cache1.trans cacheR hq1.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context, hnF, ?_, hrunF,
        .pi (hxF.cells _ _ hcell) hstep htele, hbF, hrestF, hbkF⟩
      rw [hvsF, hv1v]
      simp
  | _ =>
    obtain rfl : opened = values := alloc.vec.Vec.ext _ _ hov
    obtain ⟨⟨rest0, t⟩, hsm, h⟩ := bind_eq_ok h
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
    obtain ⟨hqS, hrS⟩ := subst_many_post hinv ho hloc hrb hvargs hsm
    exact ⟨G, [], qs, rf, refl, shapes, body, rb, hqS, hgI.of_eq rfl hqS.xN hqS.xL, .inl rfl,
      rfl, by simp,
      hopen.grow hqS.xN hqS.locals, .stop (hqS.xN.cells _ _ hcell) (fun a b hp => by
        rw [hp] at hnv
        simp only [reduceCtorEq, and_false, false_and, exists_false] at hnv), hrb.mono hqS.xN.cells,
      hrS,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => hB.1 _ _ _ _ _ _ _ _ _ _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => hB.2.1 _ _ _ _ _ _ _ _ _ _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => hB.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => hB.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _⟩

theorem CtorTele.mono {σ : Type} {nodes nodes' : Nat → Option expr_ast.Node} {P P' : σ → U32 → U32 → σ → Prop}
    (hn : ∀ i n, nodes i = some n → nodes' i = some n) (hP : ∀ s a x s', P s a x s' → P' s a x s')
    {s s'' : σ} {e ef : U32} {xs : List U32} (h : CtorTele nodes P s e xs s'' ef) :
    CtorTele nodes' P' s e xs s'' ef := by
  induction h with
  | stop hc hnp => exact .stop (hn _ _ hc) hnp
  | pi hc hp _ ih => exact .pi (hn _ _ hc) (hP _ _ _ _ hp) ih

theorem CtorStep.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {ckF ckF' : check.Checker}
    {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields} {inds : Slice inductive.Ind}
    {lvls : Slice U32} {s s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))}
    {a x : U32} (h : CtorStep rows W T Δ ckF np ps ul f inds lvls s a x s')
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend ckF.en.t.scope ckF'.en.t.scope)
    (hl : ArenaExtends ckF.en.t.u.levels ckF'.en.t.u.levels)
    (hloc : ∃ added, ckF'.en.locals.val = ckF.en.locals.val ++ added)
    (he : ckF'.en.env = ckF.en.env) (hc : ckF'.en.context = ckF.en.context)
    (keep : ∀ g, ckF.gadgets = some g → ckF'.gadgets = some g) :
    CtorStep rows W' T' Δ ckF' np ps ul f inds lvls s a x s' := by
  obtain ⟨ck0, q, ra, d, h1, hrfc, he0, hc0, hql, h2, h3, h4⟩ := h
  exact ⟨ck0, q, ra, d, h1, hrfc, he0.trans he.symm, hc0.trans hc.symm, hql, h2.mono hn.cells, h3.mono hn.cells,
    h4.mono hX hg hn hl hloc keep⟩

/-- The recursive fields of a telescope walk are earlier recursive fields or handles it bound. -/
theorem CtorTele.rf_sub {nodes : Nat → Option expr_ast.Node} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    ∀ y ∈ s''.2.1.val, y ∈ s.2.1.val ∨ y ∈ xs := by
  induction h with
  | stop => exact fun y hy => .inl hy
  | pi hc hp _ ih =>
    intro y hy
    rcases ih y hy with h1 | h1
    · obtain ⟨ck0, q, ra, d, -, -, -, -, -, -, -, h4⟩ := hp
      rcases CtorArg.rf_sub h4 y h1 with h2 | rfl
      · exact .inl h2
      · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h1)

/-- What `check_ctor` certifies about the constructor `c` run on the checker `ck0`, read in the later
checker `ck'`, world `W` and locals table `T`: the conclusion of `check_ctor_ok`. -/
abbrev CtorCert (rows : U32 → Option env.Decl) (W : World) (T : LocalTable) (Δ : Ctx) (ck0 ck' : check.Checker)
    (c : inductive.Ctor) (inds : Slice inductive.Ind) (params levels : Slice U32) (ul : Lvl)
    (fields : inductive.Fields) (shapes : alloc.vec.Vec (Option (U32 × Usize))) : Prop :=
  ∃ (i0 : inductive.Ind) (xs : List U32) (qsF : List (U32 × RawTerm)) (rfF : alloc.vec.Vec U32)
    (bodyF : U32) (rbF : RawTerm), inds.val[0]? = some i0 ∧
    (∃ τ u, Replays W T Δ (.infer .full CEnv.empty c.d.ty τ) ∧ Replays W T Δ (.whnf τ (.sort u))) ∧
    OpenedRun ck'.en.t.scope ck'.en.locals xs qsF ∧ (∀ y ∈ rfF.val, y ∈ xs) ∧
    CtorTele (termCell ck'.en.t.scope)
      (CtorStep rows W T Δ ck' i0.params params ul fields inds levels)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) c.d.ty xs (qsF, rfF, shapes) bodyF ∧
    RawTermDenotes (termCell ck'.en.t.scope) bodyF rbF ∧
    ∃ (idx : Usize) (indices : alloc.vec.Vec U32) (ind : inductive.Ind) (rr : RawTerm),
      rr = rbF.substBlock (qsF.map fun q => RawTerm.free q.1) 0 ∧
      inds.val[idx.val]? = some ind ∧ ind.d.name = c.induct ∧
      (RawTerm.spine rr).1 = .const ind.d.name levels.val ∧
      (RawTerm.spine rr).2.length = params.val.length + ind.indices.val ∧
      List.Forall₂ (RawTermDenotes (termCell ck'.en.t.scope)) params.val
        ((RawTerm.spine rr).2.take params.val.length) ∧
      List.Forall₂ (RawTermDenotes (termCell ck'.en.t.scope)) indices.val
        ((RawTerm.spine rr).2.drop params.val.length) ∧
      (∃ ns : Slice U32, ns.val = inds.val.map (·.d.name) ∧
        ∀ r ∈ (RawTerm.spine rr).2.drop params.val.length,
          ¬ Occ ns.val
            (inductive.literal_has_occ ck0.en.env (Array.to_slice term.NAT_LITERAL_NAMES) ns = Result.ok true)
            (inductive.literal_has_occ ck0.en.env (Array.to_slice term.STRING_LITERAL_NAMES) ns
              = Result.ok true) r) ∧
      (∀ x ∈ indices.val, ∀ raw, RawTermDenotes (termCell ck'.en.t.scope) x raw →
        ∀ y ∈ rfF.val, ∀ j, termCell ck'.en.t.scope y.val = some (.Free j) → ¬ FreeIn j raw) ∧
      i0.params.val ≤ xs.length ∧ xs.length - i0.params.val = c.fields.val ∧
      ind.ctors.val[c.index.val]? = some c.d.name

theorem CtorCert.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {ck0 ck' ck'' : check.Checker}
    {c : inductive.Ctor} {inds : Slice inductive.Ind} {params levels : Slice U32} {ul : Lvl}
    {fields : inductive.Fields} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    (h : CtorCert rows W T Δ ck0 ck' c inds params levels ul fields shapes)
    (hX : WorldExtends W W') (hg : LocalTable.Grows T T')
    (hn : TermArenasExtend ck'.en.t.scope ck''.en.t.scope)
    (hl : ArenaExtends ck'.en.t.u.levels ck''.en.t.u.levels)
    (hloc : ∃ added, ck''.en.locals.val = ck'.en.locals.val ++ added)
    (he : ck''.en.env = ck'.en.env) (hc : ck''.en.context = ck'.en.context)
    (keep : ∀ g, ck'.gadgets = some g → ck''.gadgets = some g) :
    CtorCert rows W' T' Δ ck0 ck'' c inds params levels ul fields shapes := by
  obtain ⟨i0, xs, qsF, rfF, bodyF, rbF, hi0, ⟨τ, u, hR1, hR2⟩, hrun, hsub, htele, hbF, idx, indices, ind, rr,
    hrr, hind, hname, hhead, hlen, hpar, hidx, havoid, hindep, hge, hcnt, hctor⟩ := h
  refine ⟨i0, xs, qsF, rfF, bodyF, rbF, hi0, ⟨τ, u, hR1.mono hX hg, hR2.mono hX hg⟩, hrun.grow hn hloc, hsub,
    htele.mono hn.cells (fun _ _ _ _ hp => hp.mono hX hg hn hl hloc he hc keep), hbF.mono hn.cells, idx, indices, ind, rr, hrr, hind,
    hname, hhead, hlen, hpar.imp (fun _ _ h => h.mono hn.cells), hidx.imp (fun _ _ h => h.mono hn.cells), havoid, ?_, hge,
    hcnt, hctor⟩
  intro x hx raw hraw y hy j hj
  obtain ⟨r0, _, hr0⟩ := List.Forall₂.mem_left hidx hx
  obtain rfl := RawTermDenotes.functional hraw (hr0.mono hn.cells)
  obtain ⟨q, _, hq⟩ := List.Forall₂.mem_left hrun.1 (hsub y hy)
  obtain ⟨_, _, hcy, _, _⟩ := hq
  have hj' := hn.cells _ _ hcy
  rw [hj] at hj'
  cases hj'
  exact hindep x hx raw hr0 y hy _ hcy

/-! ### The constructor -/

/-- `inductive::check_ctor`'s index walk stops early only with an error. -/
theorem check_ctor_loop_err (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (fields : inductive.Fields) (np : Usize)
      (reflexive : Bool) (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice scope_backend.PackedNode)
      (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta) (e : env.Environment) (c1 : synthetic.Context)
      (s3 : Slice scope_backend.PackedNode) (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta)
      (e1 : env.Environment) (c2 : synthetic.Context)
      (out : _root_.Sum ((core.result.Result (Bool × (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic)) × check.Checker) (Bool × check.Checker)),
      inductive.check_ctor_loop inds ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2 = Result.ok out →
      ∀ r ck', out = .inl (r, ck') → ∃ err, r = .Err err := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result fields np reflexive rf opened shapes values ty count idx indices iter i s s1 s2 e c1
    s3 s4 s5 e1 c2 out h0 r ck' hout
  obtain ⟨⟨o, iter1⟩, hnext, hA⟩ := bind_eq_ok h0
  obtain ⟨m4, hm4, hB⟩ := bind_eq_ok hA
  cases m4 with
  | inl r0 =>
    cases Result.ok_injective hB
    cases hout
    unwind hm4
    all_goals cases Result.ok_injective hm4
    all_goals exact ⟨_, rfl⟩
  | inr m5 =>
    cases m5 with
    | inl t =>
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB r ck' hout
    | inr p =>
      cases Result.ok_injective hB
      cases hout

/-- `inductive::check_ctor`: its type is a type; the
telescope walks its binders, binding the block's parameters and then fresh locals for the fields; the
residual applies a member of the block to the parameters and to indices that avoid the block and are
independent of the recursive fields; and the member owns the constructor at its position with the
declared number of fields. -/
theorem check_ctor_ok {ck ck' : check.Checker} {c : inductive.Ctor}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {b : Bool} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    (h : inductive.check_ctor ck c inds params levels result names fields = Result.ok (.Ok (b, shapes), ck'))
    {G : Ghost} {Δ : Ctx} (hsafe : c.d.unsafe_ = Δ.unsafe_) (hinv : Inv (engineWorld ck.en) G Δ ck.en)
    (ho : OuterOK rows ck.en) (hty : c.d.ty.val < termLen ck.en.t.scope)
    {ul : Lvl} (hrl : LvlEval (arenaCell ck.en.t.u.levels) result ul) {pqs : List (U32 × RawTerm)}
    (hps : OpenedRun ck.en.t.scope ck.en.locals params.val pqs) (hvfp : ValueFree ck.en.locals pqs)
    (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧ CtorCert rows (engineWorld ck'.en) G'.locals Δ ck ck' c inds params levels ul fields shapes := by
  unfold inductive.check_ctor at h
  obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
  obtain ⟨⟨r0, ck1⟩, hinf, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok l =>
    obtain ⟨G1, hq1, hck1, τ, u, -, hR1, hR2, -⟩ := infer_sort_post hinv ho hinf
    have hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets :=
      hgI.of_eq ((congrArg check.Checker.gadgets hck1).trans rfl) hq1.xN hq1.xL
    obtain ⟨rty, hrty⟩ := ho.decodes hty
    obtain ⟨⟨r1, ck2, c1, c2, c3, c4⟩, htel, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r1 with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val =>
      obtain ⟨vs, rest⟩ := val
      erw [check.Checker.telescope01check_ctorclosure.eq_def] at htel
      simp only [Aeneas.Std.uncurry_apply_pair] at htel
      obtain ⟨⟨r2, ckT, nT, k0, k1, k2, k3⟩, hloop, htel⟩ := bind_eq_ok htel
      simp only [Aeneas.Std.uncurry_apply_pair] at htel
      have hT := Result.ok_injective htel
      simp only [Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hT
      obtain ⟨GF, xs, qsF, rfF, reflF, shF, bodyF, rbF, hqR, hgIF, cacheR, hnF, hvsF, hrunF, htele, hbF, hrestF, hbkF⟩ :=
        ctor_tele_loop_ok _ _ _ _ ck1 _ (alloc.vec.Vec.new U32) c.d.ty _ hloop i0.params params c
          (alloc.vec.Vec.new U32) result fields inds levels (alloc.vec.Vec.new U32) names false
          (alloc.vec.Vec.new (Option (U32 × Usize))) rfl rfl
          ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
          G1 Δ hsafe hq1.inv hq1.outer rty (hrty.mono hq1.xN.cells) ul (hq1.lvl hrl) ([] : List _) pqs ⟨.nil, .nil⟩
          (hps.grow hq1.xN hq1.locals) (fun _ hq => by simp at hq) (hvfp.grow' hps hq1.locals) (fun _ => by simp)
          (fun y hy => by simp at hy) hgI1 vs rest ckT nT k0 k1 k2
          k3 rfl
      subst hnF
      have hv0 : k0 (i0.params, params, c, vs, result, fields, inds, levels, rfF, names, reflF, shF) = vs :=
        hbkF.1 _ _ _ _ _ _ _ _ _ _ _ _
      have hv1 : k1 (i0.params, params, c, vs, result, fields, inds, levels, rfF, names, reflF, shF) = rfF :=
        hbkF.2.1 _ _ _ _ _ _ _ _ _ _ _ _
      have hv2 : k2 (i0.params, params, c, vs, result, fields, inds, levels, rfF, names, reflF, shF) = reflF :=
        hbkF.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _
      have hv3 : k3 (i0.params, params, c, vs, result, fields, inds, levels, rfF, names, reflF, shF) = shF :=
        hbkF.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _
      simp only [hv0, hv1, hv2, hv3] at h
      have hxs : vs.val = xs := by simpa using hvsF
      obtain ⟨⟨o, ck3⟩, hia, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases o with
      | none =>
        unwind h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | some p =>
        obtain ⟨idx, indices⟩ := p
        obtain ⟨rfl, ind, hind, hhead, hlen, hpar, hidxs, ns, hns, havoid⟩ :=
          ind_app_some hqR.outer.store.terms.store hrestF hia
        obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
        unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
          core.slice.Slice.iter at hiter
        cases Result.ok_injective hiter
        obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
        have hrest : sliceRest ({ slice := indices.slice, i := 0 } : core.slice.iter.Iter U32) =
            indices.val := by
          simp only [sliceRest, List.drop_zero]
          rfl
        cases sl with
        | inl p1 =>
          obtain ⟨r5, ck5⟩ := p1
          obtain ⟨err, rfl⟩ := check_ctor_loop_err inds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsl _ _
            rfl
          cases (Prod.mk.inj (Result.ok_injective h)).1
        | inr p1 =>
          obtain ⟨b5, ck5⟩ := p1
          have hfin := Result.ok_injective h
          simp only [Prod.mk.injEq] at hfin
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfin
          obtain ⟨rfl, -, hindep, i1, hi1, hname, hge, hcnt, hctor⟩ :=
            check_ctor_loop_ok inds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsl
              hqR.outer.store.terms (fun x hx => by
                rw [hrest] at hx
                obtain ⟨r, _, hr⟩ := List.Forall₂.mem_left hidxs hx
                obtain ⟨n, hc⟩ := rtd_cell hr
                exact termCell_some_lt hqR.outer.store.terms.store.packed hc) _ _ rfl
          rw [hind] at hi1
          cases hi1
          rw [hrest] at hindep
          have hlenv : (alloc.vec.Vec.len vs).val = xs.length := by simp [alloc.vec.Vec.len, hxs]
          rw [hlenv] at hge hcnt
          refine ⟨GF, hq1.trans hqR, hgIF,
            GadgetsStep.trans (.inl ((congrArg check.Checker.gadgets hck1).trans rfl)) cacheR
              hq1.outer.store.terms.store hqR.outer.store.terms.store hqR.xN hqR.xL hqR.env hqR.context, i0, xs, qsF, rfF, bodyF, rbF, slice_index_usize_eq hi0,
            ⟨τ, u, hR1.mono hqR.wx hqR.ghost.locals, hR2.mono hqR.wx hqR.ghost.locals⟩, by rw [← hxs]; exact hrunF,
            fun y hy => (CtorTele.rf_sub htele y hy).resolve_left (by simp), htele, hbF, idx, indices, ind, _, rfl, hind, hname, hhead, hlen, hpar, hidxs, ⟨ns, hns, ?_⟩, hindep, hge,
            hcnt, hctor⟩
          rw [hqR.env, hq1.env] at havoid
          exact havoid

/-! ### The constructors of a block -/

/-- `inductive::check_ctors` loop: each constructor is
checked in turn on the checker its predecessor left, and its shapes are appended. -/
theorem check_ctors_loop_ok (inds : Slice inductive.Ind)
    (params levels names : Slice U32) (result : U32) (fields : inductive.Fields) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (c : check.Checker) (reflexive : Bool) (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (out : (core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic)) × check.Checker),
      inductive.check_ctors_loop inds params levels names iter c result fields reflexive shapes = Result.ok out →
      ∀ refl' shapes' ck', out = (.Ok (refl', shapes'), ck') →
      ∀ (G : Ghost) (Δ : Ctx),
      (∀ x ∈ sliceRest iter, x.d.unsafe_ = Δ.unsafe_ ∧ ∃ r, RawTermDenotes (termCell c.en.t.scope) x.d.ty r) →
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → ∀ ul, LvlEval (arenaCell c.en.t.u.levels) result ul →
      ∀ pqs, OpenedRun c.en.t.scope c.en.locals params.val pqs → ValueFree c.en.locals pqs →
      GadgetsInv c.en.t rows c.gadgets →
      ∃ G' shs, QuotePost rows G Δ c.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep c ck' ∧
        shapes'.val = shapes.val ++ shs ∧
        List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = c.en.env ∧ ck0.en.context = c.en.context ∧
          CtorCert rows (engineWorld ck'.en) G'.locals Δ ck0 ck' x inds params levels ul fields sh)
          (sliceRest iter) shs := by
  partial_induct inductive.check_ctors_loop
  intro loop ih iter c reflexive shapes out h refl' shapes' ck' hout G Δ hall hinv ho ul hrl pqs hps hvfp hgI
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    have h' := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    exact ⟨G, [], QuotePost.refl hinv ho, hgI, .inl rfl, by simp, by rw [hnil]; exact .nil⟩
  | some c1 =>
    have hcons : sliceRest iter = c1 :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons y ys => rw [hr] at ho1 hrest; simp at ho1 hrest; rw [ho1, hrest]
    obtain ⟨⟨r, ck⟩, hcc, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r with
    | Err e =>
      obtain ⟨e2, -, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok checked =>
      obtain ⟨r1, sh⟩ := checked
      obtain ⟨rx, hrx, h⟩ := bind_eq_ok h
      obtain ⟨sh1, hsh1, h⟩ := bind_eq_ok h
      obtain ⟨hs1, rty, hrty⟩ := hall c1 (by rw [hcons]; exact List.mem_cons_self)
      obtain ⟨n, hc⟩ := rtd_cell hrty
      obtain ⟨G1, hq1, hgI1, cache1, hcert⟩ := check_ctor_ok hcc hs1 hinv ho
        (termCell_some_lt ho.store.terms.store.packed hc) hrl hps hvfp hgI
      obtain ⟨G', shs, hq, hgIF, cache, hshv, hfor⟩ := ih _ _ _ _ _ h _ _ _ rfl G1 Δ
        (fun x hx => by
          obtain ⟨hs, r, hr⟩ := hall x (by rw [hcons]; exact List.mem_cons_of_mem _ hx)
          exact ⟨hs, r, hr.mono hq1.xN.cells⟩)
        hq1.inv hq1.outer ul (hq1.lvl hrl) pqs (hps.grow hq1.xN hq1.locals) (hvfp.grow' hps hq1.locals) hgI1
      refine ⟨G', sh :: shs, hq1.trans hq, hgIF, cache1.trans cache hq1.outer.store.terms.store hq.outer.store.terms.store hq.xN hq.xL hq.env hq.context, by rw [hshv, Layered.Nbe.vec_push hsh1]; simp, ?_⟩
      rw [hcons]
      exact .cons ⟨c, rfl, rfl, hcert.mono hq.wx hq.ghost.locals hq.xN hq.xL hq.locals hq.env hq.context (fun _ h => cache.keep h)⟩
        (hfor.imp fun _ _ ⟨ck0, he, hc, hct⟩ => ⟨ck0, he.trans hq1.env, hc.trans hq1.context, hct⟩)

/-- `inductive::check_ctors`: every constructor of the
block passes `check_ctor`, and the shapes of their recursive fields are collected in order. -/
theorem check_ctors_ok {ck ck' : check.Checker} {ctors : Slice inductive.Ctor}
    {inds : Slice inductive.Ind} {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {refl : Bool} {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    (h : inductive.check_ctors ck ctors inds params levels result names fields = Result.ok (.Ok (refl, shapes), ck'))
    {G : Ghost} {Δ : Ctx}
    (hall : ∀ x ∈ ctors.val, x.d.unsafe_ = Δ.unsafe_ ∧ ∃ r, RawTermDenotes (termCell ck.en.t.scope) x.d.ty r)
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) {ul : Lvl} (hrl : LvlEval (arenaCell ck.en.t.u.levels) result ul)
    {pqs : List (U32 × RawTerm)} (hps : OpenedRun ck.en.t.scope ck.en.locals params.val pqs)
    (hvfp : ValueFree ck.en.locals pqs) (hgI : GadgetsInv ck.en.t rows ck.gadgets) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ GadgetsInv ck'.en.t rows ck'.gadgets ∧ GadgetsStep ck ck' ∧ List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck.en.env ∧ ck0.en.context = ck.en.context ∧
        CtorCert rows (engineWorld ck'.en) G'.locals Δ ck0 ck' x inds params levels ul fields sh)
        ctors.val shapes.val := by
  unfold inductive.check_ctors at h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨G', shs, hq, hgIF, cache, hshv, hfor⟩ := check_ctors_loop_ok inds params levels names result fields
    _ _ _ _ _ h _ _ _ rfl G Δ (by simpa [sliceRest] using hall) hinv ho ul hrl pqs hps hvfp hgI
  refine ⟨G', hq, hgIF, cache, ?_⟩
  have hs : shapes.val = shs := by simpa using hshv
  rw [hs]
  simpa [sliceRest] using hfor

end Layered.Check
