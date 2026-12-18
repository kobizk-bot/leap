import Layered.Check.EnvOKSteps
import Layered.Check.Iter

/-!
# Closed Inductive Blocks

`check_block_closed` (`inductive.rs:597-639`) accepts a block only when the types of its inductives
and constructors, and of exported recursors with their rule right-hand sides, are closed terms of
the term store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The inductive and constructor iterators `check_block_closed` chains. -/
abbrev IndRows := core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind)
  inductive.check_block_closed.closure
abbrev CtorRows := core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
  inductive.check_block_closed.closure_1

/-- The declarations a chain of the block's inductives and constructors still yields. -/
def chainRows (c : core.iter.adapters.chain.Chain IndRows CtorRows) : List env.Decl :=
  (match c.first with | some m => (sliceRest m.iter).map inductive.Ind.d | none => []) ++
    (sliceRest c.second.iter).map inductive.Ctor.d

theorem map_next_rows {T F : Type} {inst : core.ops.function.FnMut F T env.Decl} {g : T → env.Decl}
    (hg : ∀ (c : F) x, ∃ c', inst.call_mut c x = Result.ok (g x, c'))
    {m m' : core.iter.adapters.map.Map (core.slice.iter.Iter T) F} {o : Option env.Decl}
    (h : core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.traits.iterator.IteratorSliceIter T) inst m = Result.ok (o, m')) :
    o = ((sliceRest m.iter).map g).head? ∧ (sliceRest m'.iter).map g = ((sliceRest m.iter).map g).tail := by
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.mapIterator, StdModel.mapNext] at h
  obtain ⟨⟨item, it1⟩, hit, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hit
  rcases hs : sliceRest m.iter with _ | ⟨x, xs⟩
  · rw [hs] at ho hrest; subst ho
    cases Result.ok_injective h
    simp [hrest]
  · rw [hs] at ho hrest; subst ho
    obtain ⟨⟨y, f1⟩, hy, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨c', hc'⟩ := hg m.f x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hy.symm.trans hc'))
    simp [hrest]

theorem chain_next_rows {c c' : core.iter.adapters.chain.Chain IndRows CtorRows} {o : Option env.Decl}
    (h : core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
        inductive.check_block_closed.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndShared1Decl)
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter inductive.Ctor)
        inductive.check_block_closed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0CtorShared1Decl) c =
      Result.ok (o, c')) :
    o = (chainRows c).head? ∧ chainRows c' = (chainRows c).tail := by
  have hi : ∀ (cl : inductive.check_block_closed.closure) (x : inductive.Ind), ∃ c',
      inductive.check_block_closed.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndShared1Decl.call_mut cl x =
        Result.ok (x.d, c') := fun _ _ => ⟨(), rfl⟩
  have hc : ∀ (cl : inductive.check_block_closed.closure_1) (x : inductive.Ctor), ∃ c',
      inductive.check_block_closed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0CtorShared1Decl.call_mut cl x =
        Result.ok (x.d, c') := fun _ _ => ⟨(), rfl⟩
  unfold core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next at h
  simp only [StdModel.chainIterator, StdModel.chainNext] at h
  unfold chainRows
  cases hf : c.first with
  | some m =>
    rw [hf] at h
    obtain ⟨⟨item, first⟩, hfi, h⟩ := bind_eq_ok h
    obtain ⟨ho1, hr1⟩ := map_next_rows hi hfi
    cases item with
    | none =>
      obtain ⟨⟨item2, second⟩, hse, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨ho2, hr2⟩ := map_next_rows hc hse
      have hnil : (sliceRest m.iter).map inductive.Ind.d = [] := by
        cases hm : (sliceRest m.iter).map inductive.Ind.d with
        | nil => rfl
        | cons _ _ => rw [hm] at ho1; cases ho1
      simp only [hnil, List.nil_append]
      exact ⟨ho2, hr2⟩
    | some x =>
      cases Result.ok_injective h
      cases hm : (sliceRest m.iter).map inductive.Ind.d with
      | nil => rw [hm] at ho1; cases ho1
      | cons y ys =>
        rw [hm] at ho1 hr1
        simp only [List.head?_cons, Option.some.injEq] at ho1
        simp only [List.tail_cons] at hr1
        subst ho1
        simp only [hm, hr1, List.cons_append, List.head?_cons, List.tail_cons]
        constructor <;> trivial
  | none =>
    rw [hf] at h
    obtain ⟨⟨item2, second⟩, hse, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ho2, hr2⟩ := map_next_rows hc hse
    simp only [List.nil_append]
    exact ⟨ho2, hr2⟩

theorem check_block_closed_loop0_ok (input : parse.Input) :
    ∀ (c : core.iter.adapters.chain.Chain IndRows CtorRows) (r : _root_.Sum Unit
      (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      inductive.check_block_closed_loop0 c input = Result.ok r → r = .inl () →
      ∀ d ∈ chainRows c, parse.Input.check_closed input d.name d.ty = Result.ok (.Ok ()) := by
  partial_induct inductive.check_block_closed_loop0
  intro loop ih c r h hr d hd
  obtain ⟨⟨o, c1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := chain_next_rows hnext
  cases hrows : chainRows c with
  | nil => rw [hrows] at hd; cases hd
  | cons x xs =>
    rw [hrows] at ho hrest hd
    simp only [List.head?_cons] at ho
    subst ho
    obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
    cases rc with
    | Err e => cases Result.ok_injective h; cases hr
    | Ok _ =>
      cases hd with
      | head => exact hrc
      | tail _ hd =>
        simp only [List.tail_cons] at hrest
        exact ih c1 r h hr d (by rw [hrest]; exact hd)

theorem check_block_closed_rules_ok (input : parse.Input) (recs : alloc.vec.Vec inductive.Rec) (i : U32)
    (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 i4 i5 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool)
    (i6 : U32) (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) (v1 : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ (it : core.slice.iter.Iter env.Rule) (r : _root_.Sum Unit
      (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      inductive.check_block_closed_loop1_loop0 it input recs i v i1 i2 i3 i4 i5 rules b i6 b1 b2 o v1 iter1 =
        Result.ok r → r = .inl () →
      ∀ rule ∈ sliceRest it, parse.Input.check_closed input i rule.rhs = Result.ok (.Ok ()) := by
  partial_induct inductive.check_block_closed_loop1_loop0
  intro loop ih it r h hr rule hrule
  obtain ⟨⟨o1, it2⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases hs : sliceRest it with
  | nil => rw [hs] at hrule; cases hrule
  | cons x xs =>
    rw [hs] at ho hrest hrule
    simp only [List.head?_cons] at ho
    subst ho
    obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
    cases rc with
    | Err e => cases Result.ok_injective h; cases hr
    | Ok _ =>
      cases hrule with
      | head => exact hrc
      | tail _ hrule =>
        simp only [List.tail_cons] at hrest
        exact ih it2 r h hr rule (by rw [hrest]; exact hrule)

theorem check_block_closed_recs_ok (input : parse.Input) (recs : alloc.vec.Vec inductive.Rec) :
    ∀ (it : core.slice.iter.Iter inductive.Rec) (r : _root_.Sum Unit
      (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      inductive.check_block_closed_loop1 it input recs = Result.ok r → r = .inl () →
      ∀ rc ∈ sliceRest it, parse.Input.check_closed input rc.d.name rc.d.ty = Result.ok (.Ok ()) ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, parse.Input.check_closed input rc.d.name rule.rhs = Result.ok (.Ok ()) := by
  partial_induct inductive.check_block_closed_loop1
  intro loop ih it r h hr rc hrc
  obtain ⟨⟨o1, it2⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases hs : sliceRest it with
  | nil => rw [hs] at hrc; cases hrc
  | cons x xs =>
    rw [hs] at ho hrest hrc
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      cases Result.ok_injective hsv
      cases Result.ok_injective h; cases hr
    | Ok _ =>
      have hx : ∀ np ni nm nmin rules k ind, x.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, parse.Input.check_closed input x.d.name rule.rhs = Result.ok (.Ok ()) ∧
            sv = .inr (input, recs, it2) := by
        intro np ni nm nmin rules k ind hk rule hrule
        simp only [hk] at hsv
        obtain ⟨it3, hit3, hsv⟩ := bind_eq_ok hsv
        obtain ⟨s1, hs1, hsv⟩ := bind_eq_ok hsv
        cases s1 with
        | inr r2 => cases Result.ok_injective hsv; cases Result.ok_injective h; cases hr
        | inl _ =>
          cases Result.ok_injective hsv
          unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
            core.slice.Slice.iter at hit3
          cases Result.ok_injective hit3
          refine ⟨check_block_closed_rules_ok input recs _ _ _ _ _ _ _ rules _ _ _ _ _ _ it2 _ _ hs1 rfl rule
            (by simp only [sliceRest, List.drop_zero]; exact hrule), rfl⟩
      have hsv' : sv = .inr (input, recs, it2) := by
        generalize hkd : x.d.kind = kd at hsv hx
        cases kd with
        | Recursor np ni nm nmin rules k ind =>
          cases hrl : rules.val with
          | nil =>
            simp only at hsv
            obtain ⟨it3, hit3, hsv⟩ := bind_eq_ok hsv
            obtain ⟨s1, hs1, hsv⟩ := bind_eq_ok hsv
            cases s1 with
            | inr r2 => cases Result.ok_injective hsv; cases Result.ok_injective h; cases hr
            | inl _ => cases Result.ok_injective hsv; rfl
          | cons rule _ => exact (hx np ni nm nmin rules k ind rfl rule (by rw [hrl]; exact .head _)).2
        | _ => cases Result.ok_injective hsv; rfl
      subst hsv'
      cases hrc with
      | head =>
        exact ⟨hr1, fun np ni nm nmin rules k ind hk rule hrule => (hx np ni nm nmin rules k ind hk rule hrule).1⟩
      | tail _ hrc => exact ih it2 r h hr rc (by rw [hrest]; exact hrc)

theorem check_block_closed_loop0_err (input : parse.Input) :
    ∀ (c : core.iter.adapters.chain.Chain IndRows CtorRows) (r : _root_.Sum Unit
      (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      inductive.check_block_closed_loop0 c input = Result.ok r → r ≠ .inr (.Ok ()) := by
  partial_induct inductive.check_block_closed_loop0
  intro loop ih c r h hr
  subst hr
  obtain ⟨⟨o, c1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some d =>
    obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
    cases rc with
    | Err e => cases Result.ok_injective h
    | Ok _ => exact ih c1 _ h rfl

theorem check_block_closed_rules_err (input : parse.Input) (recs : alloc.vec.Vec inductive.Rec) (i : U32)
    (v : alloc.vec.Vec U32) (i1 : U32) (i2 i3 i4 i5 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool)
    (i6 : U32) (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) (v1 : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ (it : core.slice.iter.Iter env.Rule) (r : _root_.Sum Unit
      (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      inductive.check_block_closed_loop1_loop0 it input recs i v i1 i2 i3 i4 i5 rules b i6 b1 b2 o v1 iter1 =
        Result.ok r → r ≠ .inr (.Ok ()) := by
  partial_induct inductive.check_block_closed_loop1_loop0
  intro loop ih it r h hr
  subst hr
  obtain ⟨⟨o1, it2⟩, _, h⟩ := bind_eq_ok h
  cases o1 with
  | none => cases Result.ok_injective h
  | some rule =>
    obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
    cases rc with
    | Err e => cases Result.ok_injective h
    | Ok _ => exact ih it2 _ h rfl

theorem check_block_closed_recs_err (input : parse.Input) (recs : alloc.vec.Vec inductive.Rec) :
    ∀ (it : core.slice.iter.Iter inductive.Rec) (r : _root_.Sum Unit
      (core.result.Result Unit (error_ast.Error error.Diagnostic))),
      inductive.check_block_closed_loop1 it input recs = Result.ok r → r ≠ .inr (.Ok ()) := by
  partial_induct inductive.check_block_closed_loop1
  intro loop ih it r h hr
  subst hr
  obtain ⟨⟨o1, it2⟩, _, h⟩ := bind_eq_ok h
  cases o1 with
  | none => cases Result.ok_injective h
  | some x =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e => cases Result.ok_injective hsv; cases Result.ok_injective h
    | Ok _ =>
      generalize hkd : x.d.kind = kd at hsv
      cases kd with
      | Recursor np ni nm nmin rules k ind =>
        obtain ⟨it3, _, hsv⟩ := bind_eq_ok hsv
        obtain ⟨s1, hs1, hsv⟩ := bind_eq_ok hsv
        cases s1 with
        | inr r2 =>
          cases Result.ok_injective hsv
          cases Result.ok_injective h
          exact check_block_closed_rules_err input recs _ _ _ _ _ _ _ rules _ _ _ _ _ _ it2 _ _ hs1 rfl
        | inl _ => cases Result.ok_injective hsv; exact ih it2 _ h rfl
      | _ => cases Result.ok_injective hsv; exact ih it2 _ h rfl

/-- An accepted `check_block_closed` (`inductive.rs:597-639`): the types of the block's inductives and
constructors, and of exported recursors with their rule right-hand sides, are closed. -/
theorem check_block_closed_ok {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    (hok : StoreOK input.t.u.levels input.t.scope)
    (h : inductive.check_block_closed input inds ctors recs = Result.ok (.Ok ())) :
    (∀ ind ∈ inds.val, ValueClosed input.t ind.d.ty) ∧ (∀ c ∈ ctors.val, ValueClosed input.t c.d.ty) ∧
      ∀ rs, recs = .Export rs → ∀ rc ∈ rs.val, ValueClosed input.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, ValueClosed input.t rule.rhs := by
  unfold inductive.check_block_closed at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.chain, bind_ok] at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
  cases sv with
  | inr r =>
    cases Result.ok_injective h
    exact absurd rfl (check_block_closed_loop0_err input _ _ hsv)
  | inl _ =>
  have hrows := check_block_closed_loop0_ok input _ _ hsv rfl
  refine ⟨fun ind hi => check_closed_ok hok (hrows ind.d (by simp [chainRows, sliceRest]; exact .inl ⟨ind, hi, rfl⟩)),
    fun c hc => check_closed_ok hok (hrows c.d (by simp [chainRows, sliceRest]; exact .inr ⟨c, hc, rfl⟩)), ?_⟩
  intro rs hrs rc hrc
  subst hrs
  dsimp only at h
  obtain ⟨it1, hit1, h⟩ := bind_eq_ok h
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hit1
  cases Result.ok_injective hit1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr r =>
    cases Result.ok_injective h
    exact absurd rfl (check_block_closed_recs_err input rs _ _ hs1)
  | inl _ =>
    obtain ⟨hty, hrules⟩ := check_block_closed_recs_ok input rs _ _ hs1 rfl rc
      (by simp only [sliceRest, List.drop_zero]; exact hrc)
    exact ⟨check_closed_ok hok hty, fun np ni nm nmin rules k ind hk rule hrule =>
      check_closed_ok hok (hrules np ni nm nmin rules k ind hk rule hrule)⟩

end Layered.Check
