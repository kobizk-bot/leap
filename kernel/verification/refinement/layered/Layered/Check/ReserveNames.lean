import Layered.Check.Iter
import Layered.Check.MapSpec
import Layered.Check.EnvInsert

/-!
# Reserving a Block's Names

`inductive::reserve_names` (`inductive.rs:726-748`) walks the names of a block's types,
constructors and supplied recursors, refusing any that the environment has taken or that occurs
twice (lab/ideas/kernel-soundness/inductive-admission.md §1). An accepted walk returns the set of exactly those names,
each fresh and none repeated.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Check

/-- The names of a block's types, constructors and supplied recursors, in order. -/
def blockNames (inds : List inductive.Ind) (ctors : List inductive.Ctor) (recs : List inductive.Rec) :
    List U32 :=
  inds.map (·.d.name) ++ ctors.map (·.d.name) ++ recs.map (·.d.name)

/-- A name the environment has not taken has no row. -/
theorem taken_false_rows {ev : env.Environment} {rows : U32 → Option env.Decl} {n : U32}
    (hr : EnvRows ev rows) (h : env.Environment.taken ev n = Result.ok false) : rows n = none := by
  unfold env.Environment.taken at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hm := hr.map n
  unfold lookupDeclInMap at hm
  unfold storage.Map.contains_key at hb
  obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
  rw [hm] at ho
  cases Result.ok_injective ho
  cases b with
  | true => simp at h
  | false =>
    cases hrn : rows n with
    | none => rfl
    | some _ => rw [hrn] at hb; cases Result.ok_injective hb

/-- The names the iterator of `reserve_names` still yields. -/
def reserveRest (c : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
    (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
    (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
    (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2)) :
    List U32 :=
  (c.first.map (fun c1 => (c1.first.map (fun m => (sliceRest m.iter).map (·.d.name))).getD ([] : List _) ++
    (sliceRest c1.second.iter).map (·.d.name))).getD ([] : List _) ++ (sliceRest c.second.iter).map (·.d.name)

private theorem reserve_names_pops :
    NextPops (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
          inductive.reserve_names.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32)
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter inductive.Ctor)
          inductive.reserve_names.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0CtorU32))
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter inductive.Rec)
        inductive.reserve_names.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0RecU32))
      reserveRest :=
  chain_pops (chain_pops
    (map_pops (f := inductive.reserve_names.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (i : inductive.Ind) => i.d.name) fun _ _ _ _ hc =>
        ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)
    (map_pops (f := inductive.reserve_names.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0CtorU32) slice_pops
      (g := fun _ (i : inductive.Ctor) => i.d.name) fun _ _ _ _ hc =>
        ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩))
    (map_pops (f := inductive.reserve_names.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0RecU32) slice_pops
      (g := fun _ (i : inductive.Rec) => i.d.name) fun _ _ _ _ hc =>
        ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm, (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)

private theorem reserve_names_loop_ok :
    ∀ (iter : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2))
      (input : parse.Input)
      (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) res,
      inductive.reserve_names_loop iter input used = Result.ok res → ∀ used', res = Sum.inl used' →
      (reserveRest iter).Nodup ∧
        (∀ n ∈ reserveRest iter, ¬ SetMem used n ∧ env.Environment.taken input.env n = Result.ok false) ∧
        ∀ q, SetMem used' q ↔ q ∈ reserveRest iter ∨ SetMem used q := by
  partial_induct inductive.reserve_names_loop
  intro loop ih iter input used res h used' hres
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := reserve_names_pops _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  generalize hR : reserveRest iter = R at ho hrest ⊢
  cases o with
  | none =>
    cases Result.ok_injective h
    cases hres
    have hnil : R = [] := by cases R with | nil => rfl | cons _ _ => cases ho
    rw [hnil]
    simp
  | some n =>
    obtain ⟨tail, hRt, htail⟩ : ∃ tail, R = n :: tail ∧ tail = R.tail := by
      cases R with
      | nil => cases ho
      | cons y ys => simp at ho; subst ho; exact ⟨ys, rfl, rfl⟩
    rw [hRt]
    dsimp only at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨sk, hsk, h⟩ := bind_eq_ok h
    split at hsk
    · cases Result.ok_injective hsk
      cases Result.ok_injective h
      cases hres
    rename_i hbf
    obtain ⟨⟨b1, used1⟩, hins, hsk⟩ := bind_eq_ok hsk
    simp only [Aeneas.Std.uncurry_apply_pair] at hsk
    obtain ⟨hb1t, -, hmem⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 hins
    split at hsk
    · rename_i hb1
      cases Result.ok_injective hsk
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨hnd, hfresh, hset⟩ := ih _ _ _ _ h used' hres
      rw [hrest, ← htail] at hnd hfresh hset
      have hbf' : b = false := by simpa using hbf
      subst hbf'
      refine ⟨List.nodup_cons.mpr ⟨fun hn => (hfresh n hn).1 ((hmem n).mpr (.inl rfl)), hnd⟩,
        fun m hm => ?_, fun q => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hb1t hb1, hb⟩
        · exact ⟨fun hu => (hfresh m hm).1 ((hmem m).mpr (.inr hu)), (hfresh m hm).2⟩
      · rw [hset q, hmem q]
        simp only [List.mem_cons]
        tauto
    · cases Result.ok_injective hsk
      cases Result.ok_injective h
      cases hres

/-- `inductive::reserve_names` (`inductive.rs:726-748`): the names of an accepted block's types,
constructors and supplied recursors are pairwise distinct and untaken, and the returned set holds
exactly them. -/
theorem reserve_names_sound {inp : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recs : Slice inductive.Rec}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.reserve_names inp inds ctors recs = Result.ok (.Ok used)) :
    (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val recs.val, env.Environment.taken inp.env n = Result.ok false) ∧
      ∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val recs.val := by
  unfold inductive.reserve_names at h
  obtain ⟨used0, hu0, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem used0 k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hu0
    unwind hu0
    cases Result.ok_injective hu0; simp [SetMem, KernelModel.FiniteMap.empty]
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.chain,
    core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.chain',
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    bind_ok] at h
  obtain ⟨sres, hloop, h⟩ := bind_eq_ok h
  split at h
  · rename_i used1
    cases Result.ok_injective h
    obtain ⟨hnd, hfresh, hset⟩ := reserve_names_loop_ok _ _ _ _ hloop _ rfl
    have hrest : reserveRest ⟨some ⟨some ⟨⟨inds, 0⟩, ()⟩, ⟨⟨ctors, 0⟩, ()⟩⟩, ⟨⟨recs, 0⟩, ()⟩⟩ =
        blockNames inds.val ctors.val recs.val := by
      simp [reserveRest, sliceRest, blockNames]
    rw [hrest] at hnd hfresh hset
    exact ⟨hnd, fun n hn => (hfresh n hn).2, fun q => by rw [hset q]; simp [hnone q]⟩
  · unwind h
    all_goals (cases Result.ok_injective h)

/-- `inductive::check_recursor_names` (`inductive.rs:803-818`): every reserved recursor name of an
accepted block is untaken, not one of the block's types, and not a constructor's name. -/
theorem check_recursor_names_sound {inp : parse.Input} {recnames names : Slice U32}
    {ctors : Slice inductive.Ctor}
    (h : inductive.check_recursor_names inp recnames names ctors = Result.ok (.Ok ())) :
    ∀ rn ∈ recnames.val, env.Environment.taken inp.env rn = Result.ok false ∧ rn ∉ names.val ∧
      ∀ c ∈ ctors.val, c.d.name ≠ rn := by
  have loop : ∀ (iter : core.slice.iter.Iter U32) r,
      inductive.check_recursor_names_loop names ctors iter inp = Result.ok r → r = .Ok () →
      ∀ rn ∈ sliceRest iter, env.Environment.taken inp.env rn = Result.ok false ∧ rn ∉ names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn := by
    intro iter
    induction hlen : (sliceRest iter).length generalizing iter with
    | zero =>
      intro r _ _ rn hrn
      rw [List.length_eq_zero_iff.mp hlen] at hrn
      cases hrn
    | succ k ih =>
      intro r h hr rn hrn
      unfold inductive.check_recursor_names_loop at h
      obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
      obtain ⟨ho, hrest⟩ := slice_next_rest hn
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases hR : sliceRest iter with
      | nil => rw [hR] at hlen; cases hlen
      | cons y ys =>
        rw [hR] at ho hrest hrn
        simp only [List.head?_cons] at ho
        subst ho
        simp only [List.tail_cons] at hrest
        dsimp only at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; cases hr
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at h
        by_cases hy : y ∈ names.val
        · simp only [hy, decide_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; cases hr
        simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        simp only [core.slice.Slice.iter, bind_ok] at h
        obtain ⟨⟨b2, it2⟩, hany, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; cases hr
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hctor : ∀ c ∈ ctors.val, c.d.name ≠ y := by
          intro c hc heq
          have := any_false (Q := fun c : inductive.Ctor => c.d.name ≠ y) (p0 := y) slice_pops
            (fun x b p' hx => by
              simp only [inductive.check_recursor_names.closure.Insts.CoreOpsFunctionFnMutTupleShared0CtorBool.call_mut]
                at hx
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
              exact ⟨rfl, fun hb => of_decide_eq_false hb⟩) _ _ _ hany rfl c (by simpa [sliceRest] using hc)
          exact this heq
        rcases List.mem_cons.mp hrn with rfl | hrn
        · exact ⟨hb, hy, hctor⟩
        · exact ih iter1 (by rw [hrest]; simp [hR] at hlen; omega) r h hr rn (by rw [hrest]; exact hrn)
  unfold inductive.check_recursor_names
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  simp only [bind_ok] at h
  intro rn hrn
  exact loop _ _ h rfl rn (by simpa [sliceRest] using hrn)

/-- `inductive::check_ind_metadata` (`inductive.rs:749-759`): every type of an accepted block has the
block's safety, parameter count, universe parameters and member list. -/
theorem check_ind_metadata_sound {inds : Slice inductive.Ind} {np : Usize} {ps names : Slice U32}
    {unsafe_ : Bool} (h : inductive.check_ind_metadata inds np ps names unsafe_ = Result.ok (.Ok ())) :
    ∀ i ∈ inds.val, i.d.unsafe_ = unsafe_ ∧ i.params = np ∧ i.d.params.val = ps.val ∧ i.all.val = names.val := by
  have loop : ∀ (iter : core.slice.iter.Iter inductive.Ind) r,
      inductive.check_ind_metadata_loop ps names iter np unsafe_ = Result.ok r → r = .Ok () →
      ∀ i ∈ sliceRest iter, i.d.unsafe_ = unsafe_ ∧ i.params = np ∧ i.d.params.val = ps.val ∧
        i.all.val = names.val := by
    intro iter
    induction hlen : (sliceRest iter).length generalizing iter with
    | zero =>
      intro r _ _ i hi
      rw [List.length_eq_zero_iff.mp hlen] at hi
      cases hi
    | succ k ih =>
      intro r h hr i hi
      unfold inductive.check_ind_metadata_loop at h
      obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
      obtain ⟨ho, hrest⟩ := slice_next_rest hn
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases hR : sliceRest iter with
      | nil => rw [hR] at hlen; cases hlen
      | cons y ys =>
        rw [hR] at ho hrest hi
        simp only [List.head?_cons] at ho
        subst ho
        simp only [List.tail_cons] at hrest
        dsimp only at h
        split at h
        · unwind h
          cases Result.ok_injective h; cases hr
        rename_i hun
        split at h
        · unwind h
          cases Result.ok_injective h; cases hr
        rename_i hnp
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        split at h
        · unwind h
          cases Result.ok_injective h; cases hr
        rename_i hbf
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
        split at h
        · unwind h
          cases Result.ok_injective h; cases hr
        rename_i hb1f
        rcases List.mem_cons.mp hi with rfl | hi
        · refine ⟨by simpa using hun, UScalar.eq_of_val_eq (by simpa using hnp), ?_, ?_⟩
          · by_contra hne; exact hbf ((vec_ne_u32 hb).mpr hne)
          · by_contra hne; exact hb1f ((vec_ne_u32 hb1).mpr hne)
        · exact ih iter1 (by rw [hrest]; simp [hR] at hlen; omega) r h hr i (by rw [hrest]; exact hi)
  unfold inductive.check_ind_metadata
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  simp only [bind_ok] at h
  intro i hi
  exact loop _ _ h rfl i (by simpa [sliceRest] using hi)


end Layered.Check
