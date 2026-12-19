import Layered.Nbe.Physical.KeyEnvFrames
import Layered.Nbe.Physical.Contracts
import SessionTheory.ListLemmas

/-!
# Batch A2 Part 2: `union_vars`, `exact_vars`, `complete_env`, `prune_sparse`, `sparse_key`, `fast_key_env`

Discharges `FastKeyEnvSpec W` unconditionally by proving:
- `union_vars_spec`: strictly sorted union with binder-depth shift `bound`,
- `exact_vars_spec`: DFS computation of exact bound-variable sets preserving `ExactVarsOK` and `Inv`,
- `complete_env_spec`: marks complete environment chains in `s.complete_envs`, preserving `Inv`,
- `sparse_frame_spec` & `prune_sparse_spec`: constructs chained sparse frames matching `σ.sparseWindow`,
- `sparse_key_spec`: handles `sparse_keys`, `short_bound ≤ 64`, complete fast-path, and `sparse_envs`,
- `fast_key_env_spec : FastKeyEnvSpec W`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Models

namespace Layered.Nbe.Physical

/-! ### 1. Collection, Arithmetic, and `EqSpec`/`BorrowSpec` Helpers -/

private theorem vec_index_usize_eq_ke {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

private theorem slice_index_usize_eq_ke {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

theorem vec_push_val_ke {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem usize_succ_val_ke {a c : Usize} {len : Nat}
    (h : lift (Usize.wrapping_add a 1#usize) = ok c) (hlt : a.val < len) (fit : len ≤ Usize.max) :
    c.val = a.val + 1 := by
  rw [← Result.ok_injective h]
  exact usize_wrapping_succ_val a hlt fit

private theorem usize_pred_val_ke {a c : Usize} (h : lift (Usize.wrapping_sub a 1#usize) = ok c)
    (hpos : 0 < a.val) : c.val = a.val - 1 := by
  rw [← Result.ok_injective h]
  exact uscalar_wrapping_sub_val a 1#usize hpos

private theorem u32_add_val_ke {a b c : U32} (h : lift (U32.wrapping_add a b) = ok c)
    (fit : a.val + b.val < 2 ^ 32) : c.val = a.val + b.val := by
  rw [← Result.ok_injective h]
  exact u32_wrapping_add_val a b fit

private theorem u32_sub_val_ke {a b c : U32} (h : lift (U32.wrapping_sub a b) = ok c)
    (hle : b.val ≤ a.val) : c.val = a.val - b.val := by
  rw [← Result.ok_injective h]
  exact uscalar_wrapping_sub_val a b hle

private theorem u64_shiftLeft_one_val {i : U32} {p : U64}
    (h : lift (U64.wrapping_shl 1#u64 i) = ok p) (hlt : i.val < 64) : p.val = 2 ^ i.val := by
  rw [← Result.ok_injective h]
  exact u64_shift_one_val hlt

private theorem u32_and_not_63 (x : U32) :
    let b := x &&& ~~~63#u32
    b.val % 64 = 0 ∧ b.val ≤ x.val ∧ x.val < b.val + 64 := by
  intro b
  have hnot : (~~~63#u32).val = (2 ^ 26 - 1) <<< 6 := by
    have : (~~~63#u32) = 4294967232#u32 := by decide
    rw [this]; decide
  have hbit : ∀ k, (b.val).testBit k = if k < 6 then false else x.val.testBit k := by
    intro k
    change (x.val &&& (~~~63#u32).val).testBit k = _
    rw [Nat.testBit_and]
    by_cases hk : k < 6
    · have hf : (~~~63#u32).val.testBit k = false := by
        rw [hnot, Nat.testBit_shiftLeft]
        simp [Nat.not_le_of_lt hk]
      simp only [hk, ↓reduceIte, hf, Bool.and_false]
    · by_cases hk32 : k < 32
      · have ht : (~~~63#u32).val.testBit k = true := by
          have hge : 6 ≤ k := by omega
          have hlt26 : k - 6 < 26 := by omega
          have h67 : (2 ^ 26 - 1 : Nat).testBit (k - 6) = true := by
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt26
          rw [hnot, Nat.testBit_shiftLeft, decide_eq_true hge, Bool.true_and, h67]
        simp only [hk, ↓reduceIte, ht, Bool.and_true]
      · have hxLt : x.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using x.hBounds
        have hx : x.val.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxLt
            (Nat.pow_le_pow_right (by omega) (show 32 ≤ k by omega)))
        simp only [hk, ↓reduceIte, hx, Bool.false_and]
  have hdiv : b.val = (x.val / 64) * 64 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [hbit k]
    by_cases hk : k < 6
    · simp only [hk, ↓reduceIte]
      have hmul : (x.val / 64) * 64 = (x.val / 64) <<< 6 := by rw [Nat.shiftLeft_eq]
      rw [hmul, Nat.testBit_shiftLeft]
      simp [Nat.not_le_of_lt hk]
    · simp only [hk, ↓reduceIte]
      have hmul : (x.val / 64) * 64 = (x.val / 64) <<< 6 := by rw [Nat.shiftLeft_eq]
      rw [hmul, Nat.testBit_shiftLeft]
      have hge : 6 ≤ k := by omega
      simp only [hge, decide_true, Bool.true_and]
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        show 6 + (k - 6) = k by omega]
  omega

private theorem option_expect_eq {α : Type} {o : Option α} {msg : Str} {x : α}
    (h : core.option.Option.expect o msg = ok x) : o = some x := by
  unfold core.option.Option.expect at h
  cases o with
  | none => simp at h
  | some a => cases Result.ok_injective h; rfl

private theorem slice_last_spec {α : Type} {s : Slice α} {x : α}
    (h : core.slice.Slice.last s = ok (some x)) :
    0 < s.val.length ∧ s.val[s.val.length - 1]? = some x := by
  unfold core.slice.Slice.last at h
  cases hval : s.val with
  | nil => simp [hval] at h
  | cons a tl =>
    have hlast : s.val.getLast? = some x := by
      rw [hval] at h
      simpa [hval] using Result.ok_injective h
    rw [List.getLast?_eq_getElem?, hval] at hlast
    exact ⟨by simp, hlast⟩

private theorem vec_clone_u32_val {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v') :
    v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, Aeneas.Std.WP.spec_ok] at hsp
  exact congrArg Slice.val hsp.symm

private theorem eq_spec_pair_u32_v :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩
  change (do
    let b ← core.cmp.EqU32.partialEqInst.eq a1 b1
    if b = true then nbe.V.Insts.CoreCmpPartialEqV.eq a2 b2 else ok false) =
      ok (@decide ((a1, a2) = (b1, b2)) (Classical.propDecidable _))
  rw [Leap.Refinement.Models.eqSpec_u32 a1 b1, bind_ok]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
    simp [nbe.V.Insts.CoreCmpPartialEqV.eq, h1, h2]

private theorem vec_deref_val_ke {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem eq_spec_vec_pair_u32_v :
    KernelModel.EqSpec (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)) := by
  intro v1 v2
  dsimp only [alloc.vec.Vec.Insts.CoreCmpEq, core.cmp.PartialEqVec]
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  have hall : ∀ (xs ys : List (U32 × nbe.V)), xs.length = ys.length →
      List.allM (fun x => match x with
        | (x0, x1) => Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32 nbe.V.Insts.CoreCmpPartialEqV x0 x1)
        (xs.zip ys) = ok (@decide (xs = ys) (Classical.propDecidable _)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen
      cases ys with
      | nil => simp [Pure.pure]
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro ys hlen
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have hpair : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32
            nbe.V.Insts.CoreCmpPartialEqV x y = ok (@decide (x = y) (Classical.propDecidable _)) :=
          eq_spec_pair_u32_v x y
        rw [hpair]
        by_cases hxy : x = y
        · subst hxy
          have hdt : (@decide (x = x) (Classical.propDecidable _)) = true :=
            @decide_eq_true (x = x) (Classical.propDecidable _) rfl
          rw [hdt, ih ys (by simpa using hlen)]
          simp only [List.cons.injEq, true_and]
          change Std.bind (ok true) _ = _
          rw [bind_ok]; simp only [↓reduceIte]; congr 1; simp
        · have hdf : (@decide (x = y) (Classical.propDecidable _)) = false :=
            @decide_eq_false (x = y) (Classical.propDecidable _) hxy
          rw [hdf]
          simp only [List.cons.injEq, hxy, false_and, decide_false]
          change Std.bind (ok false) _ = _
          rw [bind_ok]; rfl
  by_cases hlen : v1.length = v2.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)]
    have hlen' : v1.val.length = v2.val.length := by simpa [alloc.vec.Vec.length] using hlen
    rw [hall v1.val v2.val hlen']
    have hveq : (v1.val = v2.val) ↔ (v1 = v2) :=
      ⟨fun h => by cases v1; cases v2; congr 1; exact Slice.ext _ _ h,
       congrArg alloc.vec.Vec.val⟩
    congr 1; simp [hveq]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlen)]
    have hne : v1 ≠ v2 := fun h => hlen (congrArg alloc.vec.Vec.length h)
    simp [hne]

private theorem eq_spec_sparse_env_key :
    KernelModel.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32
      (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
        (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq))) := by
  intro ⟨s1, v1⟩ ⟨s2, v2⟩
  change (do
    let b ← core.cmp.EqU32.partialEqInst.eq s1 s2
    if b = true then (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
        (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)).partialEqInst.eq v1 v2
    else ok false) = ok (@decide ((s1, v1) = (s2, v2)) (Classical.propDecidable _))
  rw [Leap.Refinement.Models.eqSpec_u32 s1 s2, bind_ok]
  by_cases hs : s1 = s2
  · subst hs
    have ht : (@decide (s1 = s1) (Classical.propDecidable _)) = true :=
      @decide_eq_true (s1 = s1) (Classical.propDecidable _) rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true ht), eq_spec_vec_pair_u32_v v1 v2]
    congr 1; simp
  · simp [hs]

private theorem borrow_spec_sparse_env_key :
    KernelModel.BorrowSpec
      (core.borrow.Borrow.Blanket (U32 × alloc.vec.Vec (U32 × nbe.V)))
      (Pair.Insts.CoreCmpEq core.cmp.EqU32
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global
          (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)))
      id :=
  ⟨fun _ => rfl, eq_spec_sparse_env_key⟩

private theorem pairwise_lt_get {α : Type} {f : α → Nat} {l : List α}
    (hp : l.Pairwise (fun a b => f a < f b)) {i j : Nat} (hij : i < j)
    (hi : i < l.length) (hj : j < l.length) :
    f (l[i]'hi) < f (l[j]'hj) :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

private theorem pairwise_append_singleton {α : Type} {r : α → α → Prop} {l : List α} {x : α}
    (hp : l.Pairwise r) (hall : ∀ y ∈ l, r y x) : (l ++ [x]).Pairwise r :=
  List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun y hy z hz => by
    rw [List.mem_singleton.mp hz]; exact hall y hy⟩

private theorem mem_iff_exists_getElem_ge {α : Type} {l : List α} {k : Nat} {x : α} :
    x ∈ l.drop k ↔ ∃ i, k ≤ i ∧ ∃ hi : i < l.length, l[i]'hi = x := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    have hk : k + j < l.length := by simp at hj; omega
    exact ⟨k + j, by omega, hk, by rw [List.getElem_drop]⟩
  · rintro ⟨i, hik, hi, rfl⟩
    have hj : i - k < (l.drop k).length := by simp; omega
    have heq : (l.drop k)[i - k]'hj = l[i]'hi := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]; exact List.getElem_mem hj

/-! ### 2. `union_vars_spec` -/

private theorem union_vars_loop0_spec {body : Slice U32} {vars merged : alloc.vec.Vec U32}
    {bound : U32} (hbody : body.val.Pairwise (fun a b => a.val < b.val)) :
    ∀ (j j' : Usize),
      j.val ≤ body.val.length →
      (∀ (k : Nat) (hk : k < body.val.length), k < j.val → (body.val[k]'hk).val < bound.val) →
      nbe.union_vars_loop0 body vars bound merged j = ok j' →
      j'.val ≤ body.val.length ∧
      (∀ (k : Nat) (hk : k < body.val.length), k < j'.val → (body.val[k]'hk).val < bound.val) ∧
      (∀ (k : Nat) (hk : k < body.val.length), j'.val ≤ k → bound.val ≤ (body.val[k]'hk).val) := by
  partial_induct nbe.union_vars_loop0
  intro rec ih j j' hjLe hlt h
  dsimp only at h
  by_cases hltLen : j < Slice.len body
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hltLen)] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨b0, hb0, hs⟩ := bind_eq_ok hs
    have hb0Get := slice_index_usize_eq_ke hb0
    have hjLt : j.val < body.val.length := hltLen
    have hb0Eq : body.val[j.val]'hjLt = b0 := by
      rw [List.getElem?_eq_getElem hjLt] at hb0Get; exact Option.some.inj hb0Get
    by_cases hltB : b0 < bound
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltB)] at hs
      obtain ⟨j1, hj1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      dsimp only at h
      have hj1Val : j1.val = j.val + 1 := usize_succ_val_ke hj1 hjLt body.property
      apply ih j1 j' (by omega) _ h
      intro k hk hkj1
      by_cases hkJ : k < j.val
      · exact hlt k hk hkJ
      · have heq : k = j.val := by omega
        subst heq; rw [hb0Eq]; exact hltB
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltB)] at hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      refine ⟨hjLe, hlt, fun k hk hjk => ?_⟩
      have hb0Ge : bound.val ≤ b0.val := by have : ¬ (b0.val < bound.val) := hltB; omega
      by_cases heq : k = j.val
      · subst heq; rw [hb0Eq]; exact hb0Ge
      · have hltK := pairwise_lt_get hbody (by omega : j.val < k) hjLt hk
        rw [hb0Eq] at hltK; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hltLen)] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective hs
    cases Result.ok_injective h
    have hjEq : j.val = body.val.length := by
      have : ¬ (j.val < body.val.length) := hltLen; omega
    exact ⟨hjLe, hlt, fun k hk hjk => by omega⟩

private theorem union_vars_loop1_spec {body : Slice U32} {vars : alloc.vec.Vec U32} {bound : U32}
    (hvars : vars.val.Pairwise (fun a b => a.val < b.val))
    (hbody : body.val.Pairwise (fun a b => a.val < b.val)) :
    ∀ (merged out : alloc.vec.Vec U32) (i j : Usize),
      i.val ≤ vars.val.length →
      j.val ≤ body.val.length →
      (∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k → bound.val ≤ (body.val[k]'hk).val) →
      merged.val.Pairwise (fun a b => a.val < b.val) →
      (∀ m ∈ merged.val, ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k → m.val < (vars.val[k]'hk).val) →
      (∀ m ∈ merged.val, ∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k → m.val < (body.val[k]'hk).val - bound.val) →
      nbe.union_vars_loop1 body vars bound merged i j = ok out →
      out.val.Pairwise (fun a b => a.val < b.val) ∧
      ∀ x : Nat,
        (∃ u ∈ out.val, u.val = x) ↔
          (∃ u ∈ merged.val, u.val = x) ∨
          (∃ u ∈ vars.val.drop i.val, u.val = x) ∨
          (∃ u ∈ body.val.drop j.val, u.val = x + bound.val) := by
  partial_induct nbe.union_vars_loop1
  intro rec ih merged out i j hiLe hjLe hgeB hmp hmlV hmlB h
  dsimp only at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr v =>
    cases Result.ok_injective h
    have hiGe : ¬ (i < vars.len) := by
      by_contra hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hs
      cases Result.ok_injective hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hiGe)] at hs
    have hjGe : ¬ (j < Slice.len body) := by
      by_contra hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hs
      cases Result.ok_injective hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hjGe)] at hs
    cases Result.ok_injective hs
    have hiGeNat : ¬ (i.val < vars.val.length) := hiGe
    have hjGeNat : ¬ (j.val < body.val.length) := hjGe
    have hd1 : vars.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hd2 : body.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨hmp, fun x => by simp [hd1, hd2]⟩
  | inl _ =>
    have hsome : i.val < vars.val.length ∨ j.val < body.val.length := by
      by_cases h1 : i < vars.len
      · exact .inl h1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hs
        by_cases h2 : j < Slice.len body
        · exact .inr h2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hs; cases Result.ok_injective hs
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i3, j1, next⟩, hpick, h⟩ := bind_eq_ok h
    obtain ⟨merged1, hpush, hrec⟩ := bind_eq_ok h
    have hpushVal : merged1.val = merged.val ++ [next] := vec_push_val_ke hpush
    -- Two cases: `s1 = Sum.inl ()` (take from `vars[i]`) or `s1 = Sum.inr (i3, j1, next)` (take from `body[j] - bound`)
    cases s1 with
    | inl _ =>
      obtain ⟨next1, hnext1, hpick⟩ := bind_eq_ok hpick
      obtain ⟨i4, hi4, hpick⟩ := bind_eq_ok hpick
      obtain ⟨hi3Eq, hpick2⟩ := Prod.mk.inj (Result.ok_injective hpick)
      obtain ⟨hj1Eq, hnextEq'⟩ := Prod.mk.inj hpick2
      have hnextGet := vec_index_usize_eq_ke hnext1
      have hiLt : i.val < vars.val.length := (List.getElem?_eq_some_iff.mp hnextGet).1
      have hi4Val := usize_succ_val_ke hi4 hiLt vars.slice.property
      have hnextEq : vars.val[i.val]'hiLt = next1 := by
        rw [List.getElem?_eq_getElem hiLt] at hnextGet; exact Option.some.inj hnextGet
      -- Either `j = body.len` or `next1 < body[j] - bound`
      have hltB : ∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k →
          next1.val < (body.val[k]'hk).val - bound.val := by
        intro k hk hjk
        by_cases hjEnd : j = Slice.len body
        · have : j.val = body.val.length := congrArg UScalar.val hjEnd
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjEnd)] at hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ =>
            dsimp only at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            by_cases hI : i < vars.len
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hI)] at hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hs1
              · cases Result.ok_injective hs1
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hI)] at hs1; cases Result.ok_injective hs1
          | inr _ =>
            have hiLt' : i < vars.len := hiLt
            rw [ite_eq_left_of_eq_true _ _ (eq_true hiLt')] at hs2
            obtain ⟨vi, hvi, hs2⟩ := bind_eq_ok hs2
            obtain ⟨bj, hbj, hs2⟩ := bind_eq_ok hs2
            obtain ⟨diff, hdiff, hs2⟩ := bind_eq_ok hs2
            have hviEq : vi = next1 := by
              have h1 := vec_index_usize_eq_ke hvi
              rw [hnextGet] at h1; exact Option.some.inj h1.symm
            have hbjGet := slice_index_usize_eq_ke hbj
            have hjLt : j.val < body.val.length := (List.getElem?_eq_some_iff.mp hbjGet).1
            have hbjEq : body.val[j.val]'hjLt = bj := by
              rw [List.getElem?_eq_getElem hjLt] at hbjGet; exact Option.some.inj hbjGet
            have hdiffVal := u32_sub_val_ke hdiff (hbjEq ▸ hgeB j.val hjLt (Nat.le_refl _))
            have hlt0 : vi.val < diff.val := by
              by_contra hge
              have hge' : ¬ (vi < diff) := hge
              rw [ite_eq_right_of_eq_false _ _ (eq_false hge')] at hs2
              cases Result.ok_injective hs2
            rw [hviEq, hdiffVal] at hlt0
            by_cases heq : k = j.val
            · subst heq; rw [hbjEq]; exact hlt0
            · have hkGt := pairwise_lt_get hbody (by omega : j.val < k) hjLt hk
              rw [hbjEq] at hkGt; omega
      have hpushVal1 : merged1.val = merged.val ++ [next1] := by rw [hpushVal, ← hnextEq']
      have hmp1 : merged1.val.Pairwise (fun a b => a.val < b.val) := by
        rw [hpushVal1]
        exact pairwise_append_singleton hmp (fun m hm => hnextEq ▸ hmlV m hm i.val hiLt (Nat.le_refl _))
      have hmlV1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < vars.val.length), i4.val ≤ k →
          m.val < (vars.val[k]'hk).val := by
        intro m hm k hk hik
        rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hmlV m hm k hk (by omega)
        · rw [← hnextEq]; exact pairwise_lt_get hvars (by omega : i.val < k) hiLt hk
      have hmlB1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < body.val.length), j.val ≤ k →
          m.val < (body.val[k]'hk).val - bound.val := by
        intro m hm k hk hjk
        rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hmlB m hm k hk hjk
        · exact hltB k hk hjk
      have hrecIn : rec merged1 i4 j = ok out := by rw [hi3Eq, hj1Eq]; exact hrec
      obtain ⟨houtP, houtMem⟩ := ih merged1 out i4 j (by omega) hjLe hgeB hmp1 hmlV1 hmlB1 hrecIn
      refine ⟨houtP, fun x => ?_⟩
      rw [houtMem x]
      have hdropV : vars.val.drop i.val = next1 :: vars.val.drop i4.val := by
        rw [hi4Val, ← hnextEq]; exact List.drop_eq_getElem_cons hiLt
      simp only [hpushVal1, hdropV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨u, hu | rfl, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, heq⟩)
        · exact .inl ⟨u, hu, rfl⟩
        · exact .inr (.inl ⟨u, .inl rfl, rfl⟩)
        · exact .inr (.inl ⟨u, .inr hu, rfl⟩)
        · exact .inr (.inr ⟨u, hu, heq⟩)
      · rintro (⟨u, hu, rfl⟩ | ⟨u, rfl | hu, rfl⟩ | ⟨u, hu, heq⟩)
        · exact .inl ⟨u, .inl hu, rfl⟩
        · exact .inl ⟨u, .inr rfl, rfl⟩
        · exact .inr (.inl ⟨u, hu, rfl⟩)
        · exact .inr (.inr ⟨u, hu, heq⟩)
    | inr t =>
      obtain ⟨ht1Eq, hpick2⟩ := Prod.mk.inj (Result.ok_injective hpick)
      obtain ⟨ht2Eq, ht3Eq⟩ := Prod.mk.inj hpick2
      have hjNe : j ≠ Slice.len body := by
        intro heq; rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hs1; cases Result.ok_injective hs1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe)] at hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr _ => cases Result.ok_injective hs1
      | inl _ =>
        obtain ⟨bj, hbj, hs1⟩ := bind_eq_ok hs1
        obtain ⟨nextB, hnextB, hs1⟩ := bind_eq_ok hs1
        obtain ⟨j1', hj1', hs1⟩ := bind_eq_ok hs1
        have hbjGet := slice_index_usize_eq_ke hbj
        have hjLt : j.val < body.val.length := (List.getElem?_eq_some_iff.mp hbjGet).1
        have hbjEq : body.val[j.val]'hjLt = bj := by
          rw [List.getElem?_eq_getElem hjLt] at hbjGet; exact Option.some.inj hbjGet
        have hgeBJ := hbjEq ▸ hgeB j.val hjLt (Nat.le_refl _)
        have hnextBVal := u32_sub_val_ke hnextB hgeBJ
        have hj1'Val := usize_succ_val_ke hj1' hjLt body.property
        -- Either `i < vars.len` (with `nextB ≤ vars[i]`) or `i = vars.len`.
        have hleV : ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k →
            nextB.val ≤ (vars.val[k]'hk).val := by
          intro k hk hik
          have hiLt : i.val < vars.val.length := by omega
          have hiLt' : i < vars.len := hiLt
          rw [ite_eq_left_of_eq_true _ _ (eq_true hiLt')] at hs2
          obtain ⟨vi, hvi, hs2⟩ := bind_eq_ok hs2
          obtain ⟨bj', hbj', hs2⟩ := bind_eq_ok hs2
          obtain ⟨diff, hdiff, hs2⟩ := bind_eq_ok hs2
          have hbj'Eq : bj' = bj := by
            have h1 := slice_index_usize_eq_ke hbj'
            rw [hbjGet] at h1; exact Option.some.inj h1.symm
          have hdiffEq : diff = nextB := by
            rw [hbj'Eq] at hdiff
            exact Result.ok_injective (hdiff.symm.trans hnextB)
          have hviGet := vec_index_usize_eq_ke hvi
          have hviEq : vars.val[i.val]'hiLt = vi := by
            rw [List.getElem?_eq_getElem hiLt] at hviGet; exact Option.some.inj hviGet
          have hge0 : nextB.val ≤ vi.val := by
            by_contra hlt0
            have hltD : vi < diff := by change vi.val < diff.val; rw [hdiffEq]; omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hltD)] at hs2
            cases Result.ok_injective hs2
          by_cases heq : k = i.val
          · subst heq; rw [hviEq]; exact hge0
          · have hkGt := pairwise_lt_get hvars (by omega : i.val < k) hiLt hk
            rw [hviEq] at hkGt; omega
        -- Check whether `i` advances by 1 (when `vars[i] = nextB`) or stays at `i`:
        have hstepI :
            (j1 = j1' ∧ next = nextB ∧
             ((i3 = i ∧ ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k → nextB.val < (vars.val[k]'hk).val) ∨
              (∃ hiLt : i.val < vars.val.length, i3.val = i.val + 1 ∧ (vars.val[i.val]'hiLt).val = nextB.val))) := by
          by_cases hiLt : i < alloc.vec.Vec.len vars
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hiLt)] at hs1
            obtain ⟨vi, hvi, hs1⟩ := bind_eq_ok hs1
            have hviGet := vec_index_usize_eq_ke hvi
            have hiLt' : i.val < vars.val.length := hiLt
            have hviEq : vars.val[i.val]'hiLt' = vi := by
              rw [List.getElem?_eq_getElem hiLt'] at hviGet; exact Option.some.inj hviGet
            by_cases hveq : vi = nextB
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hveq)] at hs1
              obtain ⟨i7, hi7, hs1⟩ := bind_eq_ok hs1
              obtain ⟨he1, h23⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
              obtain ⟨he2, he3⟩ := Prod.mk.inj h23
              refine ⟨ht2Eq.symm.trans he2.symm, ht3Eq.symm.trans he3.symm,
                .inr ⟨hiLt', by rw [← ht1Eq, ← he1]; exact usize_succ_val_ke hi7 hiLt' vars.slice.property, by rw [hviEq, hveq]⟩⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hveq)] at hs1
              obtain ⟨he1, h23⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
              obtain ⟨he2, he3⟩ := Prod.mk.inj h23
              refine ⟨ht2Eq.symm.trans he2.symm, ht3Eq.symm.trans he3.symm,
                .inl ⟨ht1Eq.symm.trans he1.symm, fun k hk hik => ?_⟩⟩
              have hle := hleV k hk hik
              have hneI : nextB.val ≠ (vars.val[i.val]'hiLt').val := fun h =>
                hveq (UScalar.eq_of_val_eq (by rw [← hviEq, h]))
              by_cases heq : k = i.val
              · subst heq; omega
              · have hkGt := pairwise_lt_get hvars (by omega : i.val < k) hiLt' hk
                have hleI := hleV i.val hiLt' (Nat.le_refl _)
                omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hiLt)] at hs1
            obtain ⟨he1, h23⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
            obtain ⟨he2, he3⟩ := Prod.mk.inj h23
            have : ¬ (i.val < vars.val.length) := hiLt
            exact ⟨ht2Eq.symm.trans he2.symm, ht3Eq.symm.trans he3.symm,
              .inl ⟨ht1Eq.symm.trans he1.symm, fun k hk hik => by omega⟩⟩
        obtain ⟨hj1Eq', hnextEq', hIcase⟩ := hstepI
        have hpushVal1 : merged1.val = merged.val ++ [nextB] := by rw [hpushVal, hnextEq']
        have hmp1 : merged1.val.Pairwise (fun a b => a.val < b.val) := by
          rw [hpushVal1]
          exact pairwise_append_singleton hmp (fun m hm => by
            have := hmlB m hm j.val hjLt (Nat.le_refl _)
            rw [hbjEq] at this; omega)
        have hmlB1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < body.val.length), j1'.val ≤ k →
            m.val < (body.val[k]'hk).val - bound.val := by
          intro m hm k hk hjk
          rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hmlB m hm k hk (by omega)
          · have hkGt := pairwise_lt_get hbody (by omega : j.val < k) hjLt hk
            rw [hbjEq] at hkGt; omega
        have hdropB : body.val.drop j.val = bj :: body.val.drop j1'.val := by
          rw [hj1'Val, ← hbjEq]; exact List.drop_eq_getElem_cons hjLt
        rcases hIcase with ⟨hi3Eq', hltV⟩ | ⟨hiLt, hi3Val, hviEq⟩
        · have hmlV1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < vars.val.length), i.val ≤ k →
              m.val < (vars.val[k]'hk).val := by
            intro m hm k hk hik
            rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact hmlV m hm k hk hik
            · exact hltV k hk hik
          have hrecIn : rec merged1 i j1' = ok out := by rw [← hi3Eq', ← hj1Eq']; exact hrec
          obtain ⟨houtP, houtMem⟩ := ih merged1 out i j1' hiLe (by omega)
            (fun k hk hjk => hgeB k hk (by omega)) hmp1 hmlV1 hmlB1 hrecIn
          refine ⟨houtP, fun x => ?_⟩
          rw [houtMem x]
          simp only [hpushVal1, hdropB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨u, hu | rfl, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, heq⟩)
            · exact .inl ⟨u, hu, rfl⟩
            · exact .inr (.inr ⟨bj, .inl rfl, by omega⟩)
            · exact .inr (.inl ⟨u, hu, rfl⟩)
            · exact .inr (.inr ⟨u, .inr hu, heq⟩)
          · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, rfl | hu, heq⟩)
            · exact .inl ⟨u, .inl hu, rfl⟩
            · exact .inr (.inl ⟨u, hu, rfl⟩)
            · exact .inl ⟨nextB, .inr rfl, by omega⟩
            · exact .inr (.inr ⟨u, hu, heq⟩)
        · have hmlV1 : ∀ m ∈ merged1.val, ∀ (k : Nat) (hk : k < vars.val.length), i3.val ≤ k →
              m.val < (vars.val[k]'hk).val := by
            intro m hm k hk hik
            rw [hpushVal1, List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact hmlV m hm k hk (by omega)
            · rw [← hviEq]; exact pairwise_lt_get hvars (by omega : i.val < k) hiLt hk
          have hrecIn : rec merged1 i3 j1' = ok out := by rw [← hj1Eq']; exact hrec
          obtain ⟨houtP, houtMem⟩ := ih merged1 out i3 j1' (by omega) (by omega)
            (fun k hk hjk => hgeB k hk (by omega)) hmp1 hmlV1 hmlB1 hrecIn
          refine ⟨houtP, fun x => ?_⟩
          rw [houtMem x]
          have hdropV : vars.val.drop i.val = (vars.val[i.val]'hiLt) :: vars.val.drop i3.val := by
            rw [hi3Val]; exact List.drop_eq_getElem_cons hiLt
          simp only [hpushVal1, hdropV, hdropB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨u, hu | rfl, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, heq⟩)
            · exact .inl ⟨u, hu, rfl⟩
            · exact .inr (.inr ⟨bj, .inl rfl, by omega⟩)
            · exact .inr (.inl ⟨u, .inr hu, rfl⟩)
            · exact .inr (.inr ⟨u, .inr hu, heq⟩)
          · rintro (⟨u, hu, rfl⟩ | ⟨u, rfl | hu, rfl⟩ | ⟨u, rfl | hu, heq⟩)
            · exact .inl ⟨u, .inl hu, rfl⟩
            · exact .inl ⟨nextB, .inr rfl, hviEq.symm⟩
            · exact .inr (.inl ⟨u, hu, rfl⟩)
            · exact .inl ⟨nextB, .inr rfl, by omega⟩
            · exact .inr (.inr ⟨u, hu, heq⟩)

theorem union_vars_spec {vars merged : alloc.vec.Vec U32} {body : Slice U32} {bound : U32}
    (hvars : vars.val.Pairwise (fun a b => a.val < b.val))
    (hbody : body.val.Pairwise (fun a b => a.val < b.val))
    (h : nbe.union_vars vars body bound = ok merged) :
    merged.val.Pairwise (fun a b => a.val < b.val) ∧
    ∀ x : Nat,
      (∃ u ∈ merged.val, u.val = x) ↔
        (∃ u ∈ vars.val, u.val = x) ∨ (∃ u ∈ body.val, u.val = x + bound.val) := by
  unfold nbe.union_vars at h
  obtain ⟨cap, _, h⟩ := bind_eq_ok h
  obtain ⟨j, hj, h⟩ := bind_eq_ok h
  obtain ⟨hjLe, hltB, hgeB⟩ := union_vars_loop0_spec hbody 0#usize j (Nat.zero_le _)
    (fun _ _ hk => by simp at hk) hj
  have hwcEmpty : (alloc.vec.Vec.with_capacity U32 cap).val = [] := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨hp, hmem⟩ := union_vars_loop1_spec hvars hbody _ merged 0#usize j
    (Nat.zero_le _) hjLe hgeB (by rw [hwcEmpty]; exact .nil)
    (fun m hm => by rw [hwcEmpty] at hm; cases hm)
    (fun m hm => by rw [hwcEmpty] at hm; cases hm) h
  refine ⟨hp, fun x => ?_⟩
  rw [hmem x]
  simp only [hwcEmpty, List.not_mem_nil, false_and, exists_false, false_or,
    show (0#usize).val = 0 by rfl, List.drop_zero]
  constructor
  · rintro (h1 | ⟨u, hu, heq⟩)
    · exact .inl h1
    · exact .inr ⟨u, List.mem_of_mem_drop hu, heq⟩
  · rintro (h1 | ⟨u, hu, heq⟩)
    · exact .inl h1
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hjk : j.val ≤ k := by
        by_contra hlt
        have := hltB k hk (by omega)
        omega
      exact .inr ⟨body.val[k]'hk, mem_iff_exists_getElem_ge.mpr ⟨k, hjk, hk, rfl⟩, heq⟩

private theorem eq_of_pairwise_lt_iff : ∀ {l1 l2 : List Nat},
    l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by have := (h y).mpr (List.Mem.head _); cases this
  | x :: _, [], _, _, h => by have := (h x).mp (List.Mem.head _); cases this
  | x :: xs, y :: ys, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hxy : x = y := by
      have hx : x ∈ y :: ys := (h x).mp (List.Mem.head _)
      have hy : y ∈ x :: xs := (h y).mpr (List.Mem.head _)
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · have := h1.1 y hy'; have := h2.1 x hx'; omega
    subst hxy
    congr 1
    refine eq_of_pairwise_lt_iff h1.2 h2.2 (fun z => ?_)
    have hne1 : ∀ hz : z ∈ xs, z ≠ x := fun hz => by have := h1.1 z hz; omega
    have hne2 : ∀ hz : z ∈ ys, z ≠ x := fun hz => by have := h2.1 z hz; omega
    constructor
    · intro hz
      rcases List.mem_cons.mp ((h z).mp (List.Mem.tail _ hz)) with rfl | hzy
      · exact absurd rfl (hne1 hz)
      · exact hzy
    · intro hz
      rcases List.mem_cons.mp ((h z).mpr (List.Mem.tail _ hz)) with rfl | hzx
      · exact absurd rfl (hne2 hz)
      · exact hzx

private theorem prunedCacheOK_mono_same_envs {G G'} {R R' : Rd}
    (hp : PrunedCacheOK G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (henvs : R'.s.envs = R.s.envs) (hpc : R'.s.pruned_cache = R.s.pruned_cache) :
    PrunedCacheOK G' R' := by
  refine ⟨fun e0 nd hget hne => ?_, fun sl hsl => ?_⟩
  · rw [henvs] at hget
    obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp.1 e0 nd hget hne
    exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
      by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩
  · rw [hpc] at hsl
    obtain ⟨h0, hne⟩ := hp.2 sl hsl
    refine ⟨h0, fun h => ?_⟩
    obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hne h
    exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
      by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩

theorem env_node_is_cons_spec {n : nbe.EnvNode} {b : Bool}
    (h : nbe.EnvNode.is_cons n = ok b) :
    b = decide (frameWord n.link = nbe.NONE) := by
  unfold nbe.EnvNode.is_cons at h
  obtain ⟨ep, hep, h⟩ := bind_eq_ok h
  have hepEq : ep = 1073741824#u32 := by
    unfold nbe.ENV_PRUNED at hep; have := Result.ok_injective hep; subst this; decide
  have hb := (Result.ok_injective h).symm
  subst hb
  rw [hepEq]
  have hfr : nbe.EnvNode.is_frame n = ok (decide (n.link >= 1073741824#u32)) := by
    unfold nbe.EnvNode.is_frame
    rw [hep, bind_ok, hepEq]
  have hfrSpec := env_node_is_frame_spec hfr
  by_cases hlt : n.link.val < 1073741824
  · have hlt' : n.link < 1073741824#u32 := hlt
    have hge' : ¬ (n.link >= 1073741824#u32) := by change ¬ (1073741824 ≤ n.link.val); omega
    simp only [hlt', hge', decide_true, decide_false] at hfrSpec ⊢
    have hnone : frameWord n.link = nbe.NONE := by
      by_contra hne; simp [hne] at hfrSpec
    simp [hnone]
  · have hlt' : ¬ (n.link < 1073741824#u32) := hlt
    have hge' : n.link >= 1073741824#u32 := by change 1073741824 ≤ n.link.val; omega
    simp only [hlt', hge', decide_true, decide_false] at hfrSpec ⊢
    have hne : frameWord n.link ≠ nbe.NONE := of_decide_eq_true hfrSpec.symm
    simp [hne]

private theorem array_index_usize_eq_ke {α : Type} {N : Usize} {a : Array α N} {i : Usize} {x : α}
    (h : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by
    unfold Array.index_usize at h
    cases hg : a.val[i.val]? with
    | none => simp [hg] at h
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  have hsp := Array.index_usize_spec a i (by have := a.property; omega)
  rw [h, WP.spec_ok] at hsp
  rw [List.getElem?_eq_getElem hlt, ← hsp]

private theorem isDenseFrameWord_of_lt_2p30 {x : U32} (h : x.val < 2 ^ 30) :
    isDenseFrameWord x = false := by
  unfold isDenseFrameWord
  have hzero : x &&& DENSE_FRAME_MASK = 0#u32 := by
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UScalar.val_and, Nat.testBit_and, show (0#u32).val = 0 by rfl, Nat.zero_testBit]
    by_cases hi : i < 30
    · have hdm : DENSE_FRAME_MASK.val.testBit i = false := by
        unfold DENSE_FRAME_MASK
        have : (2147483648#u32).val = 2 ^ 31 := by decide
        rw [this, Nat.testBit_two_pow]
        simp [show 31 ≠ i by omega]
      simp [hdm]
    · have hx : x.val.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hx]
  simp [hzero]

theorem view_node_world {W : World} {en : nbe.Engine} {vw : nbe.View} {e : U32}
    {nv : scope_backend.NodeView}
    (hw : WorldMatches W en) (hvw : nbe.Engine.view en = ok vw)
    (hnv : nbe.View.view_node vw e = ok nv) :
    ∃ nd, W.node e = some nd ∧
      (∀ i, nv = .Bound i → nd = .Bound i) ∧
      (∀ a b, nv = .App a b → nd = .App a b) ∧
      (∀ a b, nv = .Lam a b → nd = .Lam a b) ∧
      (∀ a b, nv = .Pi a b → nd = .Pi a b) ∧
      (∀ a v b, nv = .Let a v b → nd = .Let a v b) ∧
      (∀ t i s, nv = .Proj t i s → nd = .Proj t i s) ∧
      ((∀ i, nv ≠ .Bound i) → (∀ a b, nv ≠ .App a b) → (∀ a b, nv ≠ .Lam a b) →
       (∀ a b, nv ≠ .Pi a b) → (∀ a v b, nv ≠ .Let a v b) → (∀ t i s, nv ≠ .Proj t i s) →
       ∀ k, Avoids W e k) := by
  unfold nbe.View.view_node at hnv
  obtain ⟨p, hp, hnv⟩ := bind_eq_ok hnv
  obtain ⟨nd, hnd, hB, hF, hS, hC, hA, hL, hP, hLet, hPr, hNat, hStr⟩ := hw.packed vw e p hvw hp
  unfold scope_backend.PackedNode.decode_view at hnv
  cases hk : p.kind with
  | Bound =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, fun _ h => by cases h; exact hB hk,
      by simp, by simp, by simp, by simp, by simp, fun h _ _ _ _ _ => absurd rfl (h _)⟩
  | Free =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    have hndEq := hF hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .free hnd⟩
  | «Sort» =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    have hndEq := hS hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .sort hnd⟩
  | Const =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨us, hndEq, _, _⟩ := hC hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .const hnd⟩
  | App =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, by simp, fun _ _ h => by cases h; exact hA hk,
      by simp, by simp, by simp, by simp, fun _ h _ _ _ _ => absurd rfl (h _ _)⟩
  | Lam =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, by simp, by simp, fun _ _ h => by cases h; exact hL hk,
      by simp, by simp, by simp, fun _ _ h _ _ _ => absurd rfl (h _ _)⟩
  | Pi =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    exact ⟨nd, hnd, by simp, by simp, by simp, fun _ _ h => by cases h; exact hP hk,
      by simp, by simp, fun _ _ _ h _ _ => absurd rfl (h _ _)⟩
  | Let =>
    rw [hk] at hnv
    obtain ⟨arr, harr, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v0, hv0, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b0, hb0, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    obtain ⟨v, b, hndEq, hex⟩ := hLet hk
    have harrEx : nbe.View.impl.extra vw p.b = ok arr := harr
    obtain ⟨h0, h1⟩ := hex arr harrEx
    have hv0' : arr.val[0]? = some v0 := array_index_usize_eq_ke hv0
    have hb0' : arr.val[1]? = some b0 := array_index_usize_eq_ke hb0
    cases Option.some.inj (h0.symm.trans hv0')
    cases Option.some.inj (h1.symm.trans hb0')
    exact ⟨nd, hnd, by simp, by simp, by simp, by simp, fun _ _ _ h => by cases h; exact hndEq,
      by simp, fun _ _ _ _ h _ => absurd rfl (h _ _ _)⟩
  | Proj =>
    rw [hk] at hnv
    obtain ⟨arr, harr, hnv⟩ := bind_eq_ok hnv
    obtain ⟨t0, ht0, hnv⟩ := bind_eq_ok hnv
    obtain ⟨i0, hi0, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    obtain ⟨t, idx, hndEq, hex⟩ := hPr hk
    have harrEx : nbe.View.impl.extra vw p.b = ok arr := harr
    obtain ⟨h0, h1⟩ := hex arr harrEx
    have ht0' : arr.val[0]? = some t0 := array_index_usize_eq_ke ht0
    have hi0' : arr.val[1]? = some i0 := array_index_usize_eq_ke hi0
    cases Option.some.inj (h0.symm.trans ht0')
    cases Option.some.inj (h1.symm.trans hi0')
    exact ⟨nd, hnd, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ h => by cases h; exact hndEq, fun _ _ _ _ _ h => absurd rfl (h _ _ _)⟩
  | Nat =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨bv, hndEq, _⟩ := hNat hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .nat hnd⟩
  | Str =>
    rw [hk] at hnv; cases Result.ok_injective hnv
    obtain ⟨st, hndEq, _⟩ := hStr hk; subst hndEq
    exact ⟨_, hnd, by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ _ _ _ _ _ k => .str hnd⟩

/-! ### 3. `exact_vars_spec` -/

private theorem exact_vars_loop0_loop0_spec
    {t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o1 b4 o3 e1 ret e2 ready e3 ready1 i5} :
    ∀ (bits : U64) (vars out : alloc.vec.Vec U32),
      nbe.Engine.exact_vars_loop0_loop0 t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o1 b4 o3 e1 ret e2 ready e3 ready1 bits vars i5 = ok out →
      out.val.map UScalar.val = vars.val.map UScalar.val ++ maskIndices 64 bits.val := by
  partial_induct nbe.Engine.exact_vars_loop0_loop0
  intro rec ih bits vars out h
  dsimp only at h
  by_cases hb0 : bits = 0#u64
  · subst hb0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    cases Result.ok_injective h
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    simp [hemp]
  · have hmt : ((bits != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hb0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨tz, htz, h⟩ := bind_eq_ok h
    obtain ⟨vars1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
    obtain ⟨bits1, hbits1, h⟩ := bind_eq_ok h
    simp only [lift] at hbits1
    have hbits1Eq : bits1 = bits &&& b1' := (Result.ok_injective hbits1).symm
    subst hbits1Eq
    have htzVal := u64_trailing_zeros_val htz
    have hpushVal := vec_push_val_ke hpush
    have hpos : 0 < bits.val := by
      by_contra h0; exact hb0 (UScalar.eq_of_val_eq (by change bits.val = 0; omega))
    have hclear := maskIndices_clear (width := 64)
      (by simpa [UScalarTy.U64_numBits_eq] using bits.hBounds) hpos
    have hnextVal := u64_sub_one_and_val hb0 hb1' rfl
    have hrec := ih (bits &&& b1') vars1 out h
    rw [hrec, hpushVal, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, htzVal, hnextVal, ← hclear]

private theorem avoids_iff_bound {W e j i} (h : W.node e = some (.Bound j)) :
    ¬ Avoids W e i ↔ j.val = i := by
  constructor
  · intro hna; by_contra hne; exact hna (.bound h hne)
  · intro heq ha; cases ha <;> simp_all

private theorem avoids_iff_app {W e f a i} (h : W.node e = some (.App f a)) :
    ¬ Avoids W e i ↔ ¬ Avoids W f i ∨ ¬ Avoids W a i := by
  constructor
  · intro hna
    by_cases hf : Avoids W f i
    · by_cases ha : Avoids W a i
      · exact absurd (.app h hf ha) hna
      · exact .inr ha
    · exact .inl hf
  · rintro (hf | ha) he <;> cases he <;> simp_all

private theorem avoids_iff_lam {W e d b i} (h : W.node e = some (.Lam d b)) :
    ¬ Avoids W e i ↔ ¬ Avoids W d i ∨ ¬ Avoids W b (i + 1) := by
  constructor
  · intro hna
    by_cases hd : Avoids W d i
    · by_cases hb : Avoids W b (i + 1)
      · exact absurd (.lam h hd hb) hna
      · exact .inr hb
    · exact .inl hd
  · rintro (hd | hb) he <;> cases he <;> simp_all

private theorem avoids_iff_pi {W e d b i} (h : W.node e = some (.Pi d b)) :
    ¬ Avoids W e i ↔ ¬ Avoids W d i ∨ ¬ Avoids W b (i + 1) := by
  constructor
  · intro hna
    by_cases hd : Avoids W d i
    · by_cases hb : Avoids W b (i + 1)
      · exact absurd (.pi h hd hb) hna
      · exact .inr hb
    · exact .inl hd
  · rintro (hd | hb) he <;> cases he <;> simp_all

private theorem avoids_iff_let {W e ty v b i} (h : W.node e = some (.Let ty v b)) :
    ¬ Avoids W e i ↔ ¬ Avoids W ty i ∨ ¬ Avoids W v i ∨ ¬ Avoids W b (i + 1) := by
  constructor
  · intro hna
    by_cases ht : Avoids W ty i
    · by_cases hv : Avoids W v i
      · by_cases hb : Avoids W b (i + 1)
        · exact absurd (.letE h ht hv hb) hna
        · exact .inr (.inr hb)
      · exact .inr (.inl hv)
    · exact .inl ht
  · rintro (ht | hv | hb) he <;> cases he <;> simp_all

private theorem avoids_iff_proj {W e n f s i} (h : W.node e = some (.Proj n f s)) :
    ¬ Avoids W e i ↔ ¬ Avoids W s i := by
  constructor
  · intro hna hs; exact hna (.proj h hs)
  · intro hs he; cases he <;> simp_all

private theorem exact_vars_step_post {W G Δ} {self : nbe.Engine} {s : nbe.Store}
    {e2 : U32} {vars : alloc.vec.Vec U32}
    {hm : std.collections.hash.map.HashMap U32 (alloc.vec.Vec U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {oOld : Option (alloc.vec.Vec U32)} {i8 : Usize}
    (hinv : Inv W G Δ { self with s })
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher s.exact_vars e2 vars = ok (oOld, hm))
    (hentry : ExactVarsEntry W e2 vars) :
    EnginePost W G Δ { self with s }
      { self with s := { s with exact_vars := hm, sparse_bytes := i8 } } G := by
  let sNew : nbe.Store := { s with exact_vars := hm, sparse_bytes := i8 }
  let en1 : nbe.Engine := { self with s := sNew }
  have hx1 : StoreExtends (EngineRd { self with s }) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hexact1 : ExactVarsOK W (EngineRd en1) := by
    intro ex vs hmem
    rcases hashmap_insert_entries_mem Leap.Refinement.Models.eqSpec_u32 hins ex vs hmem with ⟨rfl, rfl⟩ | hold
    · exact hentry
    · exact hinv.cache.keyEnv.exactVars ex vs hold
  have hkey1 : KeyEnvCacheOK W G (EngineRd en1) :=
    { exactVars := hexact1
      frameIds := fun f hf => by
        obtain ⟨node, σ0, vs, hnd, hrep0, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩ :=
          hinv.cache.keyEnv.frameIds f hf
        exact ⟨node, σ0, vs, hx1.envs _ _ hnd, hrep0.mono hx1, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩
      pruned := prunedCacheOK_mono_same_envs hinv.cache.keyEnv.pruned hx1 (.refl _ _) rfl rfl
      sparseEnvs := fun s0 vs0 c0 hm => by
        obtain ⟨fo0, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm
        exact ⟨fo0, σ0, hx1.substOpt h1, h2.mono hx1, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx1, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx1⟩, h6⟩
      sparseKeys := fun k v htab => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k v htab
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx1, h3.mono hx1, h4, h5, h6⟩
      sparseFrameParent := hinv.cache.keyEnv.sparseFrameParent }
  have hcl1 : StoreClearable sNew := { hinv.clearable with }
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx1 (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      hkey1
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx1, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx1, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx1, ha0.mono hx1, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx1.subst hs0, ha0.mono hx1, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { intern := hinv.intern.same hx1 (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx1 (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx1 rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx1 rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx1⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx1 hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx1 (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx1 (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx1 (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx1 (.refl _ _) }
  exact ⟨hinv1, hx1, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx1⟩

private theorem exact_vars_loop0_spec {W G Δ} {self : nbe.Engine} {e1 : U32}
    (hworld : WorldMatches W self) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (s s' : nbe.Store),
      Inv W G Δ { self with s } →
      nbe.Engine.exact_vars_loop0 self ret self.t self.env self.context s
        self.params self.locals self.local_binders self.local_infer self.local_eval
        self.local_values self.scope self.unsafe_ self.known self.config self.string_expansion_supported
        self.eager self.native self.wanted self.d self.depth self.depth_limit self.budget self.admission
        self.in_whnf self.first_trial_env self.trial_evals self.region_at self.region
        self.dropped_whnf_fps self.region_subst_keys self.closures self.probe self.aborted self.failure e1 = ok s' →
      EnginePost W G Δ { self with s } { self with s := s' } G ∧
      s'.envs = s.envs ∧ s'.vals = s.vals ∧ s'.frame_values = s.frame_values ∧
      s'.frame_ids = s.frame_ids ∧ s'.sparse_envs = s.sparse_envs ∧
      s'.sparse_keys = s.sparse_keys ∧ s'.complete_envs = s.complete_envs := by
  partial_induct nbe.Engine.exact_vars_loop0
  intro rec ih ret s s' hinv h
  dsimp only at h
  obtain ⟨⟨o2, ret1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none =>
    cases Result.ok_injective h
    exact ⟨EnginePost.refl hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    obtain ⟨e2, ready⟩ := p
    obtain ⟨b5, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inl todo =>
      exact ih todo s s' hinv h
    | inr t3 =>
      -- `b5` must be false so we entered the `else` branch and inserted `(e2, vars)` into `exact_vars`
      have hb5F : b5 = false := by
        cases b5
        · rfl
        · simp only [↓reduceIte] at hs1; cases Result.ok_injective hs1
      subst hb5F
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨vw, hvw, hs1⟩ := bind_eq_ok hs1
      simp only [hvw, bind_ok] at hs1
      obtain ⟨bits, hbits, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr _ => cases Result.ok_injective hs1
      | inl p1 =>
        obtain ⟨todo, vars⟩ := p1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨i8, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨_, hm⟩, hins, hs1⟩ := bind_eq_ok hs1
        have ht3Eq := Sum.inr.inj (Result.ok_injective hs1)
        subst ht3Eq
        dsimp only at h
        -- Show `ExactVarsEntry W e2 vars` from `hs2`!
        have hvwEq : nbe.Engine.view { self with s } = ok vw := by
          have henEq : ({ self with
              t := self.t, env := self.env, context := self.context, s := s,
              params := self.params, locals := self.locals, local_binders := self.local_binders,
              local_infer := self.local_infer, local_eval := self.local_eval,
              local_values := self.local_values, scope := self.scope, unsafe_ := self.unsafe_,
              known := self.known, config := self.config, string_expansion_supported := self.string_expansion_supported,
              eager := self.eager, d := self.d, depth := self.depth,
              depth_limit := self.depth_limit, budget := self.budget, admission := self.admission,
              in_whnf := self.in_whnf, first_trial_env := self.first_trial_env,
              trial_evals := self.trial_evals, probe := self.probe, aborted := self.aborted,
              failure := self.failure } :
              nbe.Engine) = { self with s } := by
            cases self; rfl
          rwa [henEq] at hvw
        have hentry : ExactVarsEntry W e2 vars := by
          by_cases hmask : ((bits != scope_backend.ALL_VARIABLES) = true)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmask)] at hs2
            obtain ⟨vars0, hloop, hs2⟩ := bind_eq_ok hs2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2))
            have hneAll : bits ≠ scope_backend.ALL_VARIABLES := bne_iff_ne.mp hmask
            have hmeta := hinv.world.viewMask vw e2 bits hvwEq hbits hneAll
            have hmap := exact_vars_loop0_loop0_spec bits (alloc.vec.Vec.new U32) vars0 hloop
            have hnewEmpty : (alloc.vec.Vec.new U32).val = [] := rfl
            rw [hnewEmpty, List.map_nil, List.nil_append] at hmap
            refine ⟨?_, fun idx => ?_⟩
            · have hp := maskIndices_pairwise 64 bits.val
              rw [← hmap] at hp
              exact List.pairwise_map.mp hp
            · rw [← hmeta idx]
              constructor
              · rintro ⟨u, hu, rfl⟩
                have hmem : u.val ∈ maskIndices 64 bits.val := hmap ▸ List.mem_map_of_mem hu
                exact maskIndices_mem.mp hmem
              · intro ⟨h64, htb⟩
                have hmem : idx ∈ vars0.val.map UScalar.val :=
                  hmap.symm ▸ maskIndices_mem.mpr ⟨h64, htb⟩
                exact List.mem_map.mp hmem
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmask)] at hs2
            cases ready with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
            | true =>
              simp only [↓reduceIte] at hs2
              obtain ⟨nv, hnv, hs2⟩ := bind_eq_ok hs2
              obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨todo', vars'⟩, hs4, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2))
              obtain ⟨nd, hWnode, hnvB, hnvA, hnvL, hnvP, hnvLet, hnvPr, hnvLeaf⟩ :=
                view_node_world hinv.world hvwEq hnv
              have hgetExact : ∀ (sub : U32) (o3 : Option (alloc.vec.Vec U32)) (vs : alloc.vec.Vec U32),
                  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
                    s.exact_vars sub = ok o3 →
                  core.option.Option.expect o3 (toStr "cached variable set") = ok vs →
                  ExactVarsEntry W sub vs := by
                intro sub o3 vs hget hexp
                have ho3 := option_expect_eq hexp
                rw [ho3] at hget
                obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem borrow_spec_u32 hget
                have hkEq : k0 = sub := hk0
                rw [hkEq] at hmem
                exact hinv.cache.keyEnv.exactVars sub vs hmem
              cases nv with
              | Bound j =>
                have hWnode' : W.node e2 = some (.Bound j) := hnvB j rfl ▸ hWnode
                obtain ⟨vs0, hpush0, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                have hvs0 : vs0.val = [j] := by simpa [alloc.vec.Vec.new] using vec_push_val_ke hpush0
                refine ⟨by rw [hvs0]; exact List.pairwise_singleton _ _, fun idx => ?_⟩
                rw [hvs0, avoids_iff_bound hWnode']
                simp
              | App a1 b6 =>
                have hWnode' : W.node e2 = some (.App a1 b6) := hnvA a1 b6 rfl ▸ hWnode
                obtain ⟨o3, ho3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨a2, ha2, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o4, ho4, hs3⟩ := bind_eq_ok hs3
                obtain ⟨b7, hb7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs0, hcl0, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs1, hun, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o4 b7 ho4 hb7
                have hclVal := vec_clone_u32_val hcl0
                obtain ⟨huP, huM⟩ := union_vars_spec (body := b7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hbP) hun
                refine ⟨huP, fun idx => ?_⟩
                rw [huM idx, vec_deref_val_ke, avoids_iff_app hWnode', hclVal, haM idx]
                simpa using Iff.or Iff.rfl (hbM idx)
              | Lam a1 b6 =>
                have hWnode' : W.node e2 = some (.Lam a1 b6) := hnvL a1 b6 rfl ▸ hWnode
                cases Result.ok_injective hs3
                obtain ⟨o3, ho3, hs4⟩ := bind_eq_ok hs4
                obtain ⟨a2, ha2, hs4⟩ := bind_eq_ok hs4
                obtain ⟨o4, ho4, hs4⟩ := bind_eq_ok hs4
                obtain ⟨b7, hb7, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs1, hcl1, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs2, hun, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o4 b7 ho4 hb7
                have hclVal := vec_clone_u32_val hcl1
                obtain ⟨huP, huM⟩ := union_vars_spec (body := b7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hbP) hun
                refine ⟨huP, fun idx => ?_⟩
                rw [huM idx, vec_deref_val_ke, avoids_iff_lam hWnode', hclVal, haM idx]
                simpa using Iff.or Iff.rfl (hbM (idx + 1))
              | Pi a1 b6 =>
                have hWnode' : W.node e2 = some (.Pi a1 b6) := hnvP a1 b6 rfl ▸ hWnode
                cases Result.ok_injective hs3
                obtain ⟨o3, ho3, hs4⟩ := bind_eq_ok hs4
                obtain ⟨a2, ha2, hs4⟩ := bind_eq_ok hs4
                obtain ⟨o4, ho4, hs4⟩ := bind_eq_ok hs4
                obtain ⟨b7, hb7, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs1, hcl1, hs4⟩ := bind_eq_ok hs4
                obtain ⟨vs2, hun, hs4⟩ := bind_eq_ok hs4
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o4 b7 ho4 hb7
                have hclVal := vec_clone_u32_val hcl1
                obtain ⟨huP, huM⟩ := union_vars_spec (body := b7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hbP) hun
                refine ⟨huP, fun idx => ?_⟩
                rw [huM idx, vec_deref_val_ke, avoids_iff_pi hWnode', hclVal, haM idx]
                simpa using Iff.or Iff.rfl (hbM (idx + 1))
              | Let a1 v6 b6 =>
                have hWnode' : W.node e2 = some (.Let a1 v6 b6) := hnvLet a1 v6 b6 rfl ▸ hWnode
                obtain ⟨o3, ho3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨a2, ha2, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o4, ho4, hs3⟩ := bind_eq_ok hs3
                obtain ⟨v7, hv7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨o5, ho5, hs3⟩ := bind_eq_ok hs3
                obtain ⟨b7, hb7, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs0, hcl0, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs1, hun1, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs2, hun2, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 a2 ho3 ha2
                obtain ⟨hvP, hvM⟩ := hgetExact v6 o4 v7 ho4 hv7
                obtain ⟨hbP, hbM⟩ := hgetExact b6 o5 b7 ho5 hb7
                have hclVal := vec_clone_u32_val hcl0
                obtain ⟨hu1P, hu1M⟩ := union_vars_spec (body := v7.deref) (hclVal.symm ▸ haP)
                  (by rw [vec_deref_val_ke]; exact hvP) hun1
                obtain ⟨hu2P, hu2M⟩ := union_vars_spec (body := b7.deref) hu1P
                  (by rw [vec_deref_val_ke]; exact hbP) hun2
                refine ⟨hu2P, fun idx => ?_⟩
                rw [hu2M idx, hu1M idx, vec_deref_val_ke, vec_deref_val_ke,
                  avoids_iff_let hWnode', hclVal, haM idx]
                have h1 := hvM idx
                have h2 := hbM (idx + 1)
                change (¬ Avoids W a1 idx ∨ (∃ u ∈ v7.val, u.val = idx + 0)) ∨
                  (∃ u ∈ b7.val, u.val = idx + 1) ↔ _
                simp [h1, h2, or_assoc]
              | Proj n f a1 =>
                have hWnode' : W.node e2 = some (.Proj n f a1) := hnvPr n f a1 rfl ▸ hWnode
                obtain ⟨o3, ho3, hs3⟩ := bind_eq_ok hs3
                obtain ⟨v6, hv6, hs3⟩ := bind_eq_ok hs3
                obtain ⟨vs0, hcl0, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                obtain ⟨haP, haM⟩ := hgetExact a1 o3 v6 ho3 hv6
                have hclVal := vec_clone_u32_val hcl0
                refine ⟨hclVal.symm ▸ haP, fun idx => ?_⟩
                rw [avoids_iff_proj hWnode', hclVal]; exact haM idx
              | Free _ | «Sort» _ | Const _ _ | Nat | Str =>
                cases Result.ok_injective hs3; obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs4)
                have hav := hnvLeaf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
                exact ⟨by simp [alloc.vec.Vec.new], fun idx => by simp [alloc.vec.Vec.new, hav idx]⟩
        let sNew : nbe.Store := { s with exact_vars := hm, sparse_bytes := i8 }
        have hp1 : EnginePost W G Δ { self with s } { self with s := sNew } G :=
          exact_vars_step_post hinv hins hentry
        obtain ⟨hp2, h2e, h2v, h2fv, h2fi, h2se, h2sk, h2ce⟩ := ih todo sNew s' hp1.inv h
        exact ⟨hp1.trans hp2, h2e, h2v, h2fv, h2fi, h2se, h2sk, h2ce⟩

theorem exact_vars_spec {W G Δ} {en en' : nbe.Engine} {e : U32}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.exact_vars en e = ok en') :
    EnginePost W G Δ en en' G ∧
    en'.s.envs = en.s.envs ∧ en'.s.vals = en.s.vals ∧ en'.s.frame_values = en.s.frame_values ∧
    en'.s.frame_ids = en.s.frame_ids ∧ en'.s.sparse_envs = en.s.sparse_envs ∧
    en'.s.sparse_keys = en.s.sparse_keys ∧ en'.s.complete_envs = en.s.complete_envs := by
  unfold nbe.Engine.exact_vars at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨EnginePost.refl hinv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨s', hs', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact exact_vars_loop0_spec hinv.world _ en.s s' hinv hs'

/-! ### 4. `complete_env_spec` -/

private theorem complete_env_loop0_spec {W G Δ} {self : nbe.Engine}
    (hinv : Inv W G Δ self) :
    ∀ (env1 : nbe.EnvId) (todo : alloc.vec.Vec nbe.EnvId)
      (res : Sum (nbe.Store × U32 × alloc.vec.Vec nbe.EnvId) (nbe.Fail × nbe.Engine)),
      nbe.Engine.complete_env_loop0 self self.t self.env self.context self.s
        self.params self.locals self.local_binders self.local_infer self.local_eval
        self.local_values self.scope self.unsafe_ self.known self.config self.string_expansion_supported
        self.eager self.native self.wanted self.d self.depth self.depth_limit self.budget
        self.admission self.in_whnf self.first_trial_env self.trial_evals self.region_at self.region
        self.dropped_whnf_fps self.region_subst_keys self.closures self.probe
        self.aborted self.failure env1 todo = ok res →
      match res with
      | .inl (s1, _, _) => s1 = self.s
      | .inr (f, en') => EnginePost W G Δ self en' G ∧ FailureIn W G Δ en' f := by
  partial_induct nbe.Engine.complete_env_loop0
  intro rec ih env1 todo res h
  dsimp only at h
  obtain ⟨_, hlift, h⟩ := bind_eq_ok h
  cases Result.ok_injective hlift
  obtain ⟨o2, _, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have hselfEq : ({ self with
      t := self.t, env := self.env, context := self.context, s := self.s,
      params := self.params, locals := self.locals, local_binders := self.local_binders,
      local_infer := self.local_infer, local_eval := self.local_eval,
      local_values := self.local_values, scope := self.scope, unsafe_ := self.unsafe_,
      known := self.known, config := self.config, string_expansion_supported := self.string_expansion_supported,
      eager := self.eager, native := self.native, wanted := self.wanted, d := self.d,
      depth := self.depth, depth_limit := self.depth_limit, budget := self.budget,
      admission := self.admission, in_whnf := self.in_whnf,
      first_trial_env := self.first_trial_env, trial_evals := self.trial_evals,
      probe := self.probe, aborted := self.aborted, failure := self.failure } : nbe.Engine) = self := by
    cases self; rfl
  cases s1 with
  | inl todo1 =>
    cases Result.ok_injective h; rfl
  | inr s2 =>
    cases s2 with
    | inr p =>
      cases Result.ok_injective h
      obtain ⟨f, en'⟩ := p
      cases hnone : core.option.Option.is_none o2 with
      | false => rw [hnone] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1; cases Result.ok_injective hs1
      | true =>
        rw [hnone] at hs1; simp only [↓reduceIte, lift, bind_ok] at hs1
        obtain ⟨node, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨todo1, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr s3' =>
          cases Sum.inr.inj (Result.ok_injective hs1)
          by_cases hlen0 : node.len = 0#u32
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlen0)] at hs2'; cases Result.ok_injective hs2'
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlen0)] at hs2'
            obtain ⟨b6, _, hs2'⟩ := bind_eq_ok hs2'
            obtain ⟨s3, hs3, hs2'⟩ := bind_eq_ok hs2'
            cases s3 with
            | inl _ => cases Result.ok_injective hs2'
            | inr s4 =>
              cases s4 with
              | inl _ => cases Result.ok_injective hs2'
              | inr p' =>
                cases Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs2'))
                cases b6 with
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs3; cases Result.ok_injective hs3
                | true =>
                  simp only [↓reduceIte] at hs3
                  obtain ⟨bDense, _, hs3⟩ := bind_eq_ok hs3
                  cases bDense with
                  | true => simp only [↓reduceIte] at hs3; cases Result.ok_injective hs3
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs3
                    obtain ⟨pn, _, hs3⟩ := bind_eq_ok hs3
                    let width := U32.wrapping_sub node.len pn.len
                    by_cases hw : width > 64#u32
                    · dsimp only [width] at hw
                      rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at hs3
                      obtain ⟨⟨f1, en1⟩, hfs, hs3⟩ := bind_eq_ok hs3
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs3)))
                      rw [hselfEq] at hfs
                      exact ⟨EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩
                    · dsimp only [width] at hw
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at hs3
                      obtain ⟨mask, _, hs3⟩ := bind_eq_ok hs3
                      by_cases hpm : ((node.presence != mask) = true)
                      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpm)] at hs3
                        obtain ⟨⟨f1, en1⟩, hfs, hs3⟩ := bind_eq_ok hs3
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs3)))
                        rw [hselfEq] at hfs
                        exact ⟨EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpm)] at hs3
                        cases Result.ok_injective hs3
    | inl t3 =>
      cases hnone : core.option.Option.is_none o2 with
      | false => rw [hnone] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1; cases Result.ok_injective hs1
      | true =>
        rw [hnone] at hs1; simp only [↓reduceIte, lift, bind_ok] at hs1
        obtain ⟨node, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨todo1, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr s3' =>
          cases Sum.inr.inj (Result.ok_injective hs1)
          by_cases hlen0 : node.len = 0#u32
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlen0)] at hs2'; cases Result.ok_injective hs2'
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlen0)] at hs2'
            obtain ⟨b6, _, hs2'⟩ := bind_eq_ok hs2'
            obtain ⟨s3, hs3, hs2'⟩ := bind_eq_ok hs2'
            cases s3 with
            | inr s4 => cases s4 <;> cases Result.ok_injective hs2'
            | inl env2 =>
              cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective hs2'))
              exact ih env2 todo1 res h

private theorem complete_env_loop1_spec {W G Δ} {self : nbe.Engine} :
    ∀ (todo : alloc.vec.Vec nbe.EnvId) (s s' : nbe.Store),
      Inv W G Δ { self with s } → self.region = none →
      nbe.Engine.complete_env_loop1 todo s = ok s' →
      EnginePost W G Δ { self with s } { self with s := s' } G := by
  partial_induct nbe.Engine.complete_env_loop1
  intro rec ih todo s s' hinv idle h
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact EnginePost.refl hinv
  | some env1 =>
    obtain ⟨i, hlift, h⟩ := bind_eq_ok h
    cases Result.ok_injective hlift
    obtain ⟨t', ht', h⟩ := bind_eq_ok h
    have hclT := hinv.clearable.complete_envs.insert (table_key_u32_live env1) ht'
    let s1 : nbe.Store := { s with complete_envs := t' }
    let en1 : nbe.Engine := { self with s := s1 }
    have hx1 : StoreExtends (EngineRd { self with s }) (EngineRd en1) :=
      StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hcl1 : StoreClearable s1 := by
      have h0 := hinv.clearable; cases h0; constructor <;> assumption
    have hc1 : CacheOK W G (EngineRd en1) :=
      hinv.cache.of_cache_only hx1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx1 (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
        (hinv.cache.keyEnv.mono_same hx1 (.refl _ _) rfl rfl rfl rfl rfl rfl)
        (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx1, ho⟩)
        (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx1, hev⟩)
        (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
          ⟨e0, ex, σ0, a0, h0, he0.mono hx1, ha0.mono hx1, h1, h2, h3⟩)
        (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
          ⟨s0, ex, f0, a0, h0, hx1.subst hs0, ha0.mono hx1, h1, h2, h3⟩)
    have hinv1 : Inv W G Δ en1 :=
      { intern := hinv.intern.same hx1 (.refl _ _) rfl rfl
        binders := hinv.binders.mono hx1 (.refl _ _) rfl
        reverseKeys := hinv.reverseKeys.same hx1 rfl rfl rfl
        world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
        levels := hinv.levels
        clearable := hcl1
        localEvalClearable := hinv.localEvalClearable
        cache := hc1
        valsRead := valsRead_same_vals hinv.valsRead hx1 rfl
        envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx1⟩,
          hinv.envsRead.2⟩
        envOrigin := fun e0 σ0 j v hr0 hc0 => by
          obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
          obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
          exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx1 hσOld)
        valsClass := hinv.valsClass
        closureOrigin := hinv.closureOrigin
        neuOrigin := hinv.neuOrigin
        localHead := localHead_mono hinv.localHead hx1 (.refl _ _) rfl
        frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
        localEval := localEval_mono hinv.localEval hx1 (.refl _ _) rfl
        trialEvals := trialEvals_mono hinv.trialEvals hx1 (.refl _ _) rfl
        spinesPos := hinv.spinesPos
        extra := hinv.extra.mono hx1 (.refl _ _) }
    have hp1 : EnginePost W G Δ { self with s } en1 G :=
      ⟨hinv1, hx1, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
    exact hp1.trans (ih todo1 s1 s' hinv1 idle h)

theorem complete_env_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId}
    {r : core.result.Result Unit nbe.Fail}
    (hinv : Inv W G Δ en)
    (h : nbe.Engine.complete_env en env1 = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (∀ f, r = .Err f → FailureIn W G Δ en' f) := by
  unfold nbe.Engine.complete_env at h
  obtain ⟨res, hres, h⟩ := bind_eq_ok h
  have hloop0 := complete_env_loop0_spec hinv env1 (alloc.vec.Vec.new nbe.EnvId) res hres
  cases res with
  | inl t =>
    obtain ⟨s1, _, todo⟩ := t
    dsimp only at hloop0 h
    subst hloop0
    simp only [nbe.region.Engine.in_region, bind_ok] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨.refl hinv, fun _ hc => by cases hc⟩
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨complete_env_loop1_spec todo en.s s2 hinv (Region.idle rfl (by assumption)) hs2, fun _ hc => by cases hc⟩
  | inr p =>
    obtain ⟨f, e1⟩ := p
    dsimp only at hloop0 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hloop0.1, fun _ _ => hloop0.2⟩

/-! ### 5. `sparse_frame_spec` and `prune_sparse_spec` -/

theorem Inv.appendCaptures {W G Δ} {en : nbe.Engine} {vs : List nbe.V}
    {fv1 : alloc.vec.Vec nbe.V}
    (hinv : Inv W G Δ en) (hfvVal : fv1.val = en.s.frame_values.val ++ vs) :
    let en1 : nbe.Engine := { en with s := { en.s with frame_values := fv1 } }
    EnginePost W G Δ en en1 G := by
  intro en1
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun _ _ h => h
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun j x hj => by
        have hlt := (List.getElem?_eq_some_iff.mp hj).1
        change fv1.val[j]? = some x
        rw [hfvVal, List.getElem?_append_left hlt]; exact hj
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_growth hx (.refl _ _) rfl
      (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
      (same_vals_dom hinv.cache hx (.refl _ _) rfl)
      (same_vals_red hinv.cache hx (.refl _ _) rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
      hinv.cache.envChain (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
      rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have hinv1 : Inv W G Δ en1 :=
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j u hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j u hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx⟩

/-- Chain facts required at the newly allocated handle. -/
def ChainLink (R : Rd) (node : Rd.EnvCore) : Prop :=
  node.frame_start = nbe.NONE → node.len ≠ 0#u32 →
    ∃ bn, R.envAt node.base = some bn ∧
      bn.len.val < node.len.val ∧
      (bn.len = 0#u32 ∨ bn.frame_start ≠ nbe.NONE) ∧
      ((node.parent = node.base ∧ bn.len.val + 1 = node.len.val) ∨
        ∃ pn, R.envAt node.parent = some pn ∧ pn.frame_start = nbe.NONE ∧
          bn.len.val < pn.len.val ∧ pn.len.val + 1 = node.len.val ∧ pn.base = node.base)

theorem appended_env {en : nbe.Engine} {envs1 : alloc.vec.Vec nbe.EnvNode}
    {i1 : nbe.EnvId} {newNode : nbe.EnvNode} (G : Ghost) (oNew : LocalOrigin)
    (hi1Len : i1.val = en.s.envs.val.length)
    (henvs1Val : envs1.val = en.s.envs.val ++ [newNode]) :
    let en1 : nbe.Engine := { en with s := { en.s with envs := envs1 } }
    let G' := G.withEnv i1 oNew
    StoreExtends (EngineRd en) (EngineRd en1) ∧ GhostExtends G G' (EngineRd en) ∧
    G'.handles.env i1 = oNew ∧ (EngineRd en1).envAt i1 = some (Rd.EnvCore.ofNode newNode) := by
  intro en1 G'
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun e0 x he0 => by
        simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
        obtain ⟨raw, hraw, rfl⟩ := he0
        have hlt := (List.getElem?_eq_some_iff.mp hraw).1
        exact ⟨raw, by change envs1.val[e0.val]? = _; rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun _ _ h => h
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hnewGet : en1.s.envs.val[i1.val]? = some newNode := by
    change envs1.val[i1.val]? = some newNode
    rw [henvs1Val, hi1Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hfresh : (EngineRd en).envAt i1 = none := by
    simp only [Rd.envAt, Option.map_eq_none_iff]
    exact List.getElem?_eq_none (by omega)
  have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hfresh
  have hGi1 : G'.handles.env i1 = oNew := by simp [G', Ghost.withEnv]
  exact ⟨hx, hg, hGi1, by simp [Rd.envAt, hnewGet]⟩

/-- Append an unindexed node, preserving all prior cache entries. -/
theorem Inv.appendEnv {W G Δ} {en : nbe.Engine} {envs1 : alloc.vec.Vec nbe.EnvNode}
    {i1 : nbe.EnvId} {newNode : nbe.EnvNode} {σNew : CEnv} {oNew : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hi1 : nbe.env_id (alloc.vec.Vec.len en.s.envs) = ok i1)
    (henvs1Val : envs1.val = en.s.envs.val ++ [newNode])
    (hpruned : newNode.pruned = nbe.ROOT)
    (hparentLen : frameWord newNode.link ≠ nbe.NONE →
      isDenseFrameWord (frameWord newNode.link) = false → newNode.len.val ≤ 64 →
      ∃ pn, (EngineRd en).envAt newNode.parent = some pn ∧ pn.len = 0#u32) :
    let en' : nbe.Engine := { en with s := { en.s with envs := envs1 } }
    let G' := G.withEnv i1 oNew
    ChainLink (EngineRd en') (Rd.EnvCore.ofNode newNode) →
    EnvRep (EngineRd en') i1 σNew →
    (∀ j v, EnvHasCell (EngineRd en') i1 j v → UsableBy oNew (G.handles.val v)) →
    EnginePost W G Δ en en' G' ∧ G'.handles.env i1 = oNew := by
  intro _ G' hcons hrepNew horigNew
  obtain ⟨hi1Val, hi1Lt30⟩ := env_id_spec hi1
  have hmax : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hi1Lt : i1.val < U32.max := by omega
  have hnoneVal : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
  have hi1NeNone : i1 ≠ nbe.NONE := fun heq => by have := congrArg UScalar.val heq; omega
  have hi1Len : i1.val = en.s.envs.val.length := by simpa [alloc.vec.Vec.len] using hi1Val
  let en1 : nbe.Engine := { en with s := { en.s with envs := envs1 } }
  obtain ⟨hx, hg, hGi1, _⟩ := appended_env (en := en) G oNew hi1Len henvs1Val
  have hprunedNew : ∀ (e0 : nbe.EnvId) (raw : nbe.EnvNode), en1.s.envs.val[e0.val]? = some raw →
      en.s.envs.val[e0.val]? = some raw ∨ raw.pruned = nbe.ROOT := by
    intro e0 raw hraw
    change envs1.val[e0.val]? = some raw at hraw
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_singleton] at hlenR
      have h0 : e0.val - en.s.envs.val.length = 0 := by omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw; exact .inr hpruned
  have hch1 : EnvChainOK (EngineRd en1) := by
    intro e0 nd he0 hfs hlen0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    change envs1.val[e0.val]? = some raw at hraw
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      have hrawAt : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
      obtain ⟨bn, hbn, h1, h2, hpar⟩ := hinv.cache.envChain e0 _ hrawAt hfs hlen0
      refine ⟨bn, hx.envs _ _ hbn, h1, h2, ?_⟩
      rcases hpar with ⟨h3, h4⟩ | ⟨pn, hpn, h3, h4, h5, h6⟩
      · exact .inl ⟨h3, h4⟩
      · exact .inr ⟨pn, hx.envs _ _ hpn, h3, h4, h5, h6⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_singleton] at hlenR
      have h0 : e0.val - en.s.envs.val.length = 0 := by omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      exact hcons hfs hlen0
  have hcl1 : StoreClearable en1.s := by
    have bound : envs1.val.length ≤ U32.max := by
      rw [henvs1Val, List.length_append, List.length_singleton, ← hi1Len]
      exact Nat.succ_le_of_lt hi1Lt
    exact { hinv.clearable with
      envsBound := bound
      initialized := fun hs => ⟨(hinv.clearable.initialized hs).1, by
        change envs1.val ≠ []
        simp [henvs1Val]⟩ }
  have hkey1 : KeyEnvCacheOK W G' (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f0 hf0 => by
        obtain ⟨nd0, σ0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinv.cache.keyEnv.frameIds f0 hf0
        have hmapEq : vs.map G'.handles.val = vs.map G.handles.val := rfl
        refine ⟨nd0, σ0, vs, hx.envs _ _ h1, h2.mono hx, h3, h4, h5, h6, h7, h8, ?_⟩
        rw [hmapEq, hg.envOrigin h2]; exact h9
      pruned := ⟨fun e0 nd hget hne => by
        rcases hprunedNew e0 nd hget with hold | hp0
        · obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
            hinv.cache.keyEnv.pruned.1 e0 nd hold hne
          exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
            by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩
        · exact absurd hp0 hne,
        fun sl hsl => by
          obtain ⟨h0, hne⟩ := hinv.cache.keyEnv.pruned.2 sl hsl
          refine ⟨h0, fun h => ?_⟩
          obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hne h
          exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
            by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩⟩
      sparseEnvs := fun s0 vs0 c0 hm0 => by
        obtain ⟨fo, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm0
        have hmapEq : vs0.val.map (fun p => G'.handles.val p.2) =
            vs0.val.map (fun p => G.handles.val p.2) := rfl
        exact ⟨fo, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩,
          by rw [hmapEq, hg.envOrigin h2]; exact h6⟩
      sparseKeys := fun k0 e0 htab0 => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k0 e0 htab0
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5,
          by rw [hg.envOrigin h2, hg.envOrigin h3]; exact h6⟩
      sparseFrameParent := fun e0 nd hnd hfs hnotDense hle64 => by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd
        obtain ⟨raw, hraw, rfl⟩ := hnd
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw
          obtain ⟨pn, hpn, hlen0⟩ := hinv.cache.keyEnv.sparseFrameParent e0 _
            (by simp [Rd.envAt, hraw]) hfs hnotDense hle64
          exact ⟨pn, hx.envs _ _ hpn, hlen0⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlenR
          have h0 : e0.val - en.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw
          obtain ⟨pn, hpn, hlen0⟩ := hparentLen hfs hnotDense hle64
          exact ⟨pn, hx.envs _ _ hpn, hlen0⟩ }
  have hc1 : CacheOK W G' (EngineRd en1) :=
    hinv.cache.of_growth hx hg rfl
      (same_vals_whnf hinv.cache hx hg rfl)
      (same_vals_dom hinv.cache hx hg rfl)
      (same_vals_red hinv.cache hx hg rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono hg (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx hg (fun _ h => h)⟩
      hch1 (hinv.cache.substRoots_mono hx hg rfl) rfl hkey1 rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have henvsRead1 : EnvsReadOK (EngineRd en1) := by
    refine ⟨fun e0 nd he0 => ?_, ?_⟩
    · simp only [Rd.envAt, Option.map_eq_some_iff] at he0
      obtain ⟨raw, hraw, rfl⟩ := he0
      change envs1.val[e0.val]? = some raw at hraw
      rw [henvs1Val] at hraw
      by_cases hlt : e0.val < en.s.envs.val.length
      · rw [List.getElem?_append_left hlt] at hraw
        have hrawAt : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
        obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 _ hrawAt
        exact ⟨σ0, hσ0.mono hx⟩
      · have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_append, List.length_singleton] at hlenR
        have heq : e0 = i1 := UScalar.eq_of_val_eq (by omega)
        subst heq; exact ⟨σNew, hrepNew⟩
    · change envs1.val[nbe.NONE.val]? = none
      rw [henvs1Val]
      have hge : en.s.envs.val.length ≤ nbe.NONE.val :=
        List.getElem?_eq_none_iff.mp hinv.envsRead.2
      have hltNone : en.s.envs.val.length < nbe.NONE.val := by
        have : i1.val ≠ nbe.NONE.val := fun h => hi1NeNone (UScalar.eq_of_val_eq h)
        omega
      exact List.getElem?_eq_none (by simp; omega)
  have henvOrigin1 : EnvOriginOK G' (EngineRd en1) := by
    intro e0 σ0 j v hrep0 hcell0
    obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
    by_cases heq : e0 = i1
    · subst heq
      rw [hGi1]
      exact horigNew j v hcell0
    · have hndOld : (EngineRd en).envAt e0 = some nd0 := by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd0 ⊢
        obtain ⟨raw, hraw, rfl⟩ := hnd0
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact ⟨raw, hraw, rfl⟩
        · have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_append, List.length_singleton] at hlenR
          exact absurd (UScalar.eq_of_val_eq (by omega)) heq
      obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hndOld
      have hcellOld := hcell0.back_of_envRep hx hσOld
      rw [hg.envOrigin hσOld]
      exact hinv.envOrigin e0 σOld j v hσOld hcellOld
  have hinv1 : Inv W G' Δ en1 :=
    { intern := hinv.intern.same hx hg rfl rfl
      binders := hinv.binders.mono hx hg rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := henvsRead1
      envOrigin := henvOrigin1
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead hg rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx hg rfl
      localHead := localHead_mono hinv.localHead hx hg rfl
      frame := frame_mono hinv.frame hg rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx hg rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx hg rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx hg }
  exact ⟨⟨hinv1, hx, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx (envs := fun _ _ _ _ p => p.envs.trans ⟨_, henvs1Val.symm⟩)⟩, hGi1⟩

/-- `nbe.Engine.sparse_frame` appends a non-dense sparse frame node representing `σNew`,
assigning it origin `oNew` when every cell of the new node has origin usable by `oNew`. -/
private theorem sparse_frame_spec {W G Δ} {en en' : nbe.Engine}
    {parent id' : nbe.EnvId} {len subst start inlineVal : U32} {mask : U64}
    {σNew : CEnv} {oNew : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hstartLt : start.val < 2 ^ 30)
    (hparentLen : len.val ≤ 64 → ∃ pn, (EngineRd en).envAt parent = some pn ∧ pn.len = 0#u32)
    (h : nbe.Engine.sparse_frame en parent len subst mask start inlineVal = ok (id', en'))
    (hrepNew : EnvRep (EngineRd en') id' σNew)
    (horigNew : ∀ j v, EnvHasCell (EngineRd en') id' j v → UsableBy oNew (G.handles.val v)) :
    let G' := G.withEnv id' oNew
    EnginePost W G Δ en en' G' ∧
    G'.handles.env id' = oNew := by
  intro G'
  unfold nbe.Engine.sparse_frame at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨ep, hep, h⟩ := bind_eq_ok h
  obtain ⟨lnk, hlnk, h⟩ := bind_eq_ok h
  obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨_, hi1Lt30⟩ := env_id_spec hi1
  have hnoneVal : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
  have hepEq : ep = 0x40000000#u32 := by
    unfold nbe.ENV_PRUNED at hep; have := Result.ok_injective hep; subst this; decide
  have hlnkEq : lnk = start ||| 0x40000000#u32 := by
    rw [hepEq] at hlnk; simp only [lift] at hlnk; exact (Result.ok_injective hlnk).symm
  have hstartNe : frameWord lnk ≠ nbe.NONE := by
    rw [hlnkEq, show (0x40000000#u32) = 1073741824#u32 by decide, frameWord_sparse_or hstartLt]
    intro heq; have := congrArg UScalar.val heq; omega
  let newNode : nbe.EnvNode :=
    { parent := parent, value := inlineVal, len := len, subst := subst,
      link := lnk, pruned := nbe.ROOT, presence := mask }
  have henvs1Val : envs1.val = en.s.envs.val ++ [newNode] := vec_push_val_ke henvs1
  exact hinv.appendEnv hi1 henvs1Val rfl (fun _ _ => hparentLen)
    (fun hfs => (hstartNe hfs).elim) hrepNew horigNew

private theorem prune_sparse_loop0_loop0_spec {values : Slice (U32 × nbe.V)}
    {i len subst parent «end» base i1 v s e1 c}
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    ∀ (en en' : nbe.Engine) (first first' : Usize) (hflt : first.val < values.val.length),
      base.val ≤ (values.val[first.val]'hflt).1.val →
      nbe.Engine.prune_sparse_loop0_loop0 values en i len subst parent «end» base first i1 v s e1 c =
        ok (en', first') →
      en' = en ∧ first'.val ≤ first.val ∧
      (∀ (k : Nat) (hk : k < values.val.length), first'.val ≤ k → base.val ≤ (values.val[k]'hk).1.val) ∧
      (∀ (k : Nat) (hk : k < values.val.length), k < first'.val → (values.val[k]'hk).1.val < base.val) := by
  partial_induct nbe.Engine.prune_sparse_loop0_loop0
  intro rec ih en en' first first' hflt hge h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inl _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨rfl, Nat.le_refl _, fun k hk hfk => ?_, fun k hk hkf => ?_⟩
    · by_cases heq : k = first.val
      · subst heq; exact hge
      · have := pairwise_lt_get hsorted (by omega : first.val < k) hflt hk; omega
    · by_cases hpos : first > 0#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)] at hs1
        obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨i3, _⟩, hi3, hs1⟩ := bind_eq_ok hs1
        have hi2Val : i2.val = first.val - 1 := usize_pred_val_ke hi2 hpos
        have hi3Get := slice_index_usize_eq_ke hi3
        have hlt1 : first.val - 1 < values.val.length := by omega
        have hi3Eq : (values.val[first.val - 1]'hlt1).1 = i3 := by
          rw [hi2Val, List.getElem?_eq_getElem hlt1] at hi3Get
          exact congrArg Prod.fst (Option.some.inj hi3Get)
        have hltB : i3.val < base.val := by
          by_contra hlt3
          have hge3 : i3 ≥ base := Nat.le_of_not_lt hlt3
          change (if i3 ≥ base then _ else _) = _ at hs1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hge3)] at hs1
          simp only [lift, bind_ok] at hs1
          cases Result.ok_injective hs1
        by_cases heq : k = first.val - 1
        · subst heq; rw [hi3Eq]; exact hltB
        · have := pairwise_lt_get hsorted (by omega : k < first.val - 1) hk hlt1
          rw [hi3Eq] at this; omega
      · have : ¬ (0 < first.val) := hpos; omega
  | inr t =>
    by_cases hpos : first > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)] at hs1
      obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨i3, _⟩, hi3, hs1⟩ := bind_eq_ok hs1
      have hi2Val : i2.val = first.val - 1 := usize_pred_val_ke hi2 hpos
      have hi3Get := slice_index_usize_eq_ke hi3
      have hlt1 : first.val - 1 < values.val.length := by omega
      have hi3Eq : (values.val[first.val - 1]'hlt1).1 = i3 := by
        rw [hi2Val, List.getElem?_eq_getElem hlt1] at hi3Get
        exact congrArg Prod.fst (Option.some.inj hi3Get)
      change (if i3 ≥ base then _ else _) = _ at hs1
      by_cases hge3 : i3 >= base
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge3)] at hs1
        simp only [lift, bind_ok] at hs1
        cases Sum.inr.inj (Result.ok_injective hs1)
        change rec en i len subst parent «end» base (Usize.wrapping_sub first 1#usize) i1 v s e1 c =
          ok (en', first') at h
        rw [Result.ok_injective hi2] at h
        have hrec := ih en en' i2 first' (by omega) (by
          have : (values.val[i2.val]'(by omega)).1 = i3 := by
            rw [List.getElem?_eq_getElem (by omega)] at hi3Get
            exact congrArg Prod.fst (Option.some.inj hi3Get)
          rw [this]; exact hge3) h
        exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge3)] at hs1; cases Result.ok_injective hs1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at hs1; cases Result.ok_injective hs1

private theorem prune_sparse_loop0_loop1_spec {W G Δ} {values : Slice (U32 × nbe.V)}
    {i0 len subst parent : U32} {«end» : Usize} {base : U32} {first0 : Usize} {start0 i20 : U32}
    {v0 : nbe.V} {sStr : Str} {eEnv : env.Environment} {cCtx : synthetic.Context}
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hendLe : «end».val ≤ values.val.length) :
    ∀ (en en' : nbe.Engine) (mask mask' : U64) (i : Usize),
      Inv W G Δ en →
      i.val ≤ «end».val →
      (∀ (k : Nat) (hk : k < «end».val), i.val ≤ k →
        base.val ≤ (values.val[k]'(by omega)).1.val ∧ (values.val[k]'(by omega)).1.val < base.val + 64) →
      (∀ b, mask.val.testBit b = true → ∀ (k : Nat) (hk : k < «end».val), i.val ≤ k →
        b < (values.val[k]'(by omega)).1.val - base.val) →
      nbe.Engine.prune_sparse_loop0_loop1 values en i0 len subst parent «end» base first0 start0 mask i i20 v0 sStr eEnv cCtx = ok (en', mask') →
      EnginePost W G Δ en en' G ∧
      en'.s.frame_values.val = en.s.frame_values.val ++ ((values.val.drop i.val).take («end».val - i.val)).map Prod.snd ∧
      (∀ b, mask'.val.testBit b = true ↔
        mask.val.testBit b = true ∨
        ∃ k, i.val ≤ k ∧ ∃ hk : k < «end».val, (values.val[k]'(by omega)).1.val - base.val = b) := by
  partial_induct nbe.Engine.prune_sparse_loop0_loop1
  intro rec ih en en' mask mask' i hinv hiLe hrange hmaskLt h
  dsimp only at h
  by_cases hlt : i < «end»
  · have hltNat : i.val < «end».val := hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨⟨i1, v⟩, hv, h⟩ := bind_eq_ok h
    simp only [hv, bind_ok, uncurry_apply_pair] at h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨mask1, hmask1, h⟩ := bind_eq_ok h
    simp only [lift] at hmask1
    have hmask1Eq : mask1 = mask ||| i3 := (Result.ok_injective hmask1).symm
    subst hmask1Eq
    obtain ⟨fv1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hvGet := slice_index_usize_eq_ke hv
    have hiLtV : i.val < values.val.length := by omega
    have hvEq : values.val[i.val]'hiLtV = (i1, v) := by
      rw [List.getElem?_eq_getElem hiLtV] at hvGet; exact Option.some.inj hvGet
    have hbase := hrange i.val hltNat (Nat.le_refl _)
    rw [hvEq] at hbase
    have hi2Val := u32_sub_val_ke hi2 hbase.1
    have hi2_64 : i2.val < 64 := by
      have : i1.val < base.val + 64 := hbase.2
      omega
    have hi3Val := u64_shiftLeft_one_val hi3 hi2_64
    have hi4Val := usize_succ_val_ke hi4 hiLtV values.property
    have hpushVal := vec_push_val_ke hpush
    have hp1 := hinv.appendCaptures hpushVal
    have hmask1Bit : ∀ b, (mask ||| i3).val.testBit b = true ↔ mask.val.testBit b = true ∨ b = i2.val := by
      intro b
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hi3Val, Nat.testBit_two_pow,
        decide_eq_true_eq, @eq_comm _ i2.val b]
    have hmaskLt1 : ∀ b, (mask ||| i3).val.testBit b = true →
        ∀ (k : Nat) (hk : k < «end».val), i4.val ≤ k → b < (values.val[k]'(by omega)).1.val - base.val := by
      intro b hb k hk hik
      rcases (hmask1Bit b).mp hb with h1 | rfl
      · exact hmaskLt b h1 k hk (by omega)
      · have hkGt := pairwise_lt_get hsorted (by omega : i.val < k) hiLtV (by omega)
        rw [hvEq] at hkGt; dsimp only at hkGt
        have hr0 := hrange i.val hltNat (Nat.le_refl _)
        rw [hvEq] at hr0; dsimp only at hr0
        omega
    obtain ⟨hp2, hfv2, hmask2⟩ := ih { en with s := { en.s with frame_values := fv1 } } en'
      (mask ||| i3) mask' i4 hp1.inv (by omega)
      (fun k hk hik => hrange k hk (by omega)) hmaskLt1 h
    refine ⟨hp1.trans hp2, ?_, fun b => ?_⟩
    · have hslice : ((values.val.drop i.val).take («end».val - i.val)) =
          (i1, v) :: (values.val.drop i4.val).take («end».val - i4.val) := by
        rw [List.drop_eq_getElem_cons hiLtV, hvEq, show «end».val - i.val = («end».val - i4.val) + 1 by omega,
          List.take_succ_cons, ← hi4Val]
      rw [hfv2, hpushVal, hslice, List.map_cons, List.append_assoc, List.singleton_append]
    · rw [hmask2 b, hmask1Bit b]
      constructor
      · rintro ((hm | rfl) | ⟨k, hik, hk, hkb⟩)
        · exact .inl hm
        · exact .inr ⟨i.val, Nat.le_refl _, hltNat, by rw [hvEq]; exact hi2Val.symm⟩
        · exact .inr ⟨k, by omega, hk, hkb⟩
      · rintro (hm | ⟨k, hik, hk, hkb⟩)
        · exact .inl (.inl hm)
        · by_cases heq : k = i.val
          · subst heq
            have h1 : (values.val[i.val]'(by omega)).1 = i1 := congrArg Prod.fst hvEq
            rw [h1] at hkb
            exact .inl (.inr (by omega))
          · exact .inr ⟨k, by omega, hk, hkb⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have heq : «end».val - i.val = 0 := by have : ¬ (i.val < «end».val) := hlt; omega
    refine ⟨EnginePost.refl hinv, by simp [heq], fun b => ?_⟩
    constructor
    · exact .inl
    · rintro (hm | ⟨k, hik, hk, _⟩)
      · exact hm
      · omega

private theorem nat_lt_two_pow_of_testBit_false {x n : Nat}
    (h : ∀ b, n ≤ b → x.testBit b = false) : x < 2 ^ n := by
  have hmod : x % 2 ^ n = x := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, h k (by omega)]
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

private theorem prune_sparse_loop0_loop1_same_engine
    {values : Slice (U32 × nbe.V)} {env1 : nbe.EnvId} {len subst : U32}
    {parent : nbe.EnvId} {«end» : Usize} {base1 : U32} {first : Usize} {start1 i2 : U32}
    {v : nbe.V} {sStr eEnv cCtx} :
    ∀ (enA enB : nbe.Engine) (mA mB : U64) (iA : Usize),
      nbe.Engine.prune_sparse_loop0_loop1 values enA env1 len subst parent «end»
        base1 first start1 mA iA i2 v sStr eEnv cCtx = ok (enB, mB) →
      { enA with s := enB.s } = enB := by
  partial_induct nbe.Engine.prune_sparse_loop0_loop1
  intro rec ih enA enB mA mB iA hl
  dsimp only at hl
  by_cases hlt : iA < «end»
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    have hrec := ih _ enB _ mB _ hl
    simpa using hrec
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hl)
    rfl

private theorem prune_sparse_maskIndices_notPow
    {values : Slice (U32 × nbe.V)} {«end» first : Usize} {base1Val : Nat} {mask1 : U64}
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hendLe : «end».val ≤ values.val.length)
    (hfirstLtEnd : first.val < «end».val)
    (hlenGe2 : 2 ≤ «end».val - first.val)
    (hrange1 : ∀ (k : Nat) (hk : k < «end».val), first.val ≤ k →
      base1Val ≤ (values.val[k]'(by omega)).1.val ∧
      (values.val[k]'(by omega)).1.val < base1Val + 64)
    (hmaskBit' : ∀ b, mask1.val.testBit b = true ↔
      ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
        (values.val[k]'(by omega)).1.val - base1Val = b) :
    maskIndices 64 mask1.val =
      ((values.val.drop first.val).take («end».val - first.val)).map (fun p => p.1.val - base1Val) ∧
    (∀ i, ¬ (mask1.val = 2 ^ i)) := by
  have hsubListEq : maskIndices 64 mask1.val =
      ((values.val.drop first.val).take («end».val - first.val)).map (fun p => p.1.val - base1Val) := by
    apply eq_of_pairwise_lt_iff (maskIndices_pairwise 64 mask1.val)
    · apply List.pairwise_map.mpr
      have hpwDrop : (values.val.drop first.val).Pairwise (fun a b => a.1.val < b.1.val) :=
        hsorted.drop
      have hpwTake : ((values.val.drop first.val).take («end».val - first.val)).Pairwise
          (fun a b => a.1.val < b.1.val) := hpwDrop.take
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpwTake
      have haMem : ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val, values.val[k]'(by omega) = a := by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        have hj' : j < «end».val - first.val := by
          have := List.length_take_le («end».val - first.val) (values.val.drop first.val); omega
        refine ⟨first.val + j, by omega, by omega, ?_⟩
        rw [List.getElem_take, List.getElem_drop]
      obtain ⟨ka, hfka, hkaE, hkaEq⟩ := haMem
      have hra := (hrange1 ka hkaE hfka).1
      rw [hkaEq] at hra
      omega
    · intro b
      rw [maskIndices_mem, List.mem_map]
      constructor
      · rintro ⟨_, htb⟩
        obtain ⟨k, hfk, hkE, rfl⟩ := (hmaskBit' b).mp htb
        refine ⟨values.val[k]'(by omega), ?_, rfl⟩
        have hlenT : ((values.val.drop first.val).take («end».val - first.val)).length =
            «end».val - first.val := by
          rw [List.length_take, List.length_drop]; omega
        have hidx : k - first.val < ((values.val.drop first.val).take («end».val - first.val)).length := by omega
        have hget : ((values.val.drop first.val).take («end».val - first.val))[k - first.val]'hidx =
            values.val[k]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [← hget]; exact List.getElem_mem hidx
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        have hj' : j < «end».val - first.val := by
          have := List.length_take_le («end».val - first.val) (values.val.drop first.val); omega
        have hget : ((values.val.drop first.val).take («end».val - first.val))[j]'hj =
            values.val[first.val + j]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
        rw [hget]
        have hr := hrange1 (first.val + j) (by omega) (by omega)
        exact ⟨by omega, (hmaskBit' _).mpr ⟨first.val + j, by omega, by omega, rfl⟩⟩
  have hnotPow : ∀ i, ¬ (mask1.val = 2 ^ i) := by
    intro i heq
    have hlen1 : (maskIndices 64 mask1.val).length ≤ 1 := by
      match hl : maskIndices 64 mask1.val with
      | [] => simp
      | [_] => simp
      | x :: y :: rest =>
        exfalso
        have hx := (maskIndices_mem.mp (hl ▸ List.Mem.head _)).2
        have hy := (maskIndices_mem.mp (hl ▸ List.Mem.tail _ (List.Mem.head _))).2
        rw [heq, Nat.testBit_two_pow, decide_eq_true_eq] at hx hy
        have hpw := hl ▸ maskIndices_pairwise 64 mask1.val
        rw [List.pairwise_cons] at hpw
        have hxy := hpw.1 y (List.Mem.head _)
        omega
    rw [hsubListEq, List.length_map, List.length_take, List.length_drop] at hlen1
    omega
  exact ⟨hsubListEq, hnotPow⟩

-- An interior sparse frame can be interned by itself during a checkpoint.
-- Its origin therefore covers just the suffix it captures.
private theorem prune_sparse_step_rep {en0 en e2 self1' : nbe.Engine}
    {env1 parent id1 : nbe.EnvId} {σ : CEnv}
    {values : Slice (U32 × nbe.V)} {len subst base i2 i6 start lnk1 : U32}
    {mask : U64} {inlineVal v : nbe.V} {«end» first i1 : Usize}
    (hrep0 : EnvRep (EngineRd en0) env1 σ)
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hcells : ∀ p ∈ values.val, EnvHasCell (EngineRd en0) env1 p.1.val p.2)
    (hsub0 : (EngineRd en0).SubstOptReads subst σ.substOpt)
    (hlenLast : ∀ hne : 0 < values.val.length,
      len.val = (values.val[values.val.length - 1]'(by omega)).1.val + 1)
    (hx0 : StoreExtends (EngineRd en0) (EngineRd en))
    (hp1Ext : StoreExtends (EngineRd en) (EngineRd e2))
    (hx2 : StoreExtends (EngineRd e2) (EngineRd self1'))
    (hfvEq : self1'.s.frame_values = e2.s.frame_values)
    (hendLe : «end».val ≤ values.val.length)
    (hbaseLe : base.val ≤ len.val)
    (hparInv : «end».val < values.val.length →
      base.val % 64 = 0 ∧ base.val < len.val ∧
      EnvRep (EngineRd en) parent (σ.sparseWindow (values.val.map (·.1.val)) base.val (len.val - base.val)) ∧
      (∀ j u, EnvHasCell (EngineRd en) parent j u → ∃ p ∈ values.val.drop «end».val, p.2 = u))
    (hgeB : ∀ (k : Nat) (hk : k < values.val.length), «end».val ≤ k → base.val ≤ (values.val[k]'hk).1.val)
    (hi1Val : i1.val = «end».val - 1)
    (hi1Lt : i1.val < values.val.length)
    (hvEq : values.val[i1.val]'hi1Lt = (i2, v))
    (hb1Mod : (i2 &&& ~~~63#u32).val % 64 = 0)
    (hb1Le : (i2 &&& ~~~63#u32).val ≤ i2.val)
    (hb1Hi : i2.val < (i2 &&& ~~~63#u32).val + 64)
    (hi2LtLen : i2.val < len.val)
    (hi2LtBase : i2.val < base.val)
    (hfirstLtEnd : first.val < «end».val)
    (hfirstLtAll : ∀ (k : Nat) (hk : k < values.val.length), k < first.val →
      (values.val[k]'hk).1.val < (i2 &&& ~~~63#u32).val)
    (hrange1 : ∀ (k : Nat) (hk : k < «end».val), first.val ≤ k →
      (i2 &&& ~~~63#u32).val ≤ (values.val[k]'(by omega)).1.val ∧
      (values.val[k]'(by omega)).1.val < (i2 &&& ~~~63#u32).val + 64)
    (hmaskBit : ∀ b, mask.val.testBit b = true ↔
      ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
        (values.val[k]'(by omega)).1.val - (i2 &&& ~~~63#u32).val = b)
    (hfvSpec : ∀ j, j < 64 → mask.val.testBit j = true →
      ∃ v0, frameValue (EngineRd e2).s ⟨mask, start, inlineVal⟩ j = some v0 ∧
        ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
          (values.val[k]'(by omega)).1.val = (i2 &&& ~~~63#u32).val + j ∧
          (values.val[k]'(by omega)).2 = v0)
    (hi6Val : i6.val = len.val - (i2 &&& ~~~63#u32).val)
    (hfw1 : frameWord lnk1 = start)
    (hstartNe : frameWord lnk1 ≠ nbe.NONE)
    (hstartNotDense : isDenseFrameWord (frameWord lnk1) = false)
    (hnewAt : (EngineRd self1').envAt id1 = some (Rd.EnvCore.ofNode
      { parent := parent, value := inlineVal, len := i6, subst := subst,
        link := lnk1, pruned := nbe.ROOT, presence := mask })) :
    EnvRep (EngineRd self1') id1
      (σ.sparseWindow (values.val.map (·.1.val)) (i2 &&& ~~~63#u32).val (len.val - (i2 &&& ~~~63#u32).val)) ∧
    (∀ j u, EnvHasCell (EngineRd self1') id1 j u → ∃ p ∈ values.val.drop first.val, p.2 = u) := by
  let base1Val := (i2 &&& ~~~63#u32).val
  let idxList := values.val.map (·.1.val)
  let tail := if «end».val < values.val.length then len.val - base.val else 0
  let width := (len.val - base1Val) - tail
  have hwidthEq : width + tail = len.val - base1Val := by
    dsimp only [width, tail]
    by_cases hlt : «end».val < values.val.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      exact Nat.sub_add_cancel (Nat.sub_le_sub_left (Nat.le_of_lt (Nat.lt_of_le_of_lt hb1Le hi2LtBase)) len.val)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]; omega
  have hbitsWin : ∀ j, j < width → (mask.val.testBit j = true ↔ base1Val + j ∈ idxList) := by
    intro j hj
    rw [hmaskBit j]
    constructor
    · rintro ⟨k, hfk, hk, hkb⟩
      have h1 : (values.val[k]'(by omega)).1.val = base1Val + j := by
        have := (hrange1 k hk hfk).1; omega
      exact List.mem_map.mpr ⟨values.val[k]'(by omega), List.getElem_mem (by omega), h1⟩
    · intro hmem
      obtain ⟨⟨ix, vx⟩, hmemV, hix⟩ := List.mem_map.mp hmem
      dsimp only at hix
      obtain ⟨k, hkV, hgetK⟩ := List.getElem_of_mem hmemV
      have hfk : first.val ≤ k := by
        by_contra hltF
        have := hfirstLtAll k (by omega)
        rw [hgetK] at this; dsimp only at this; omega
      have hkEnd : k < «end».val := by
        by_contra hgeE
        have hge := hgeB k hkV (by omega)
        rw [hgetK] at hge; dsimp only at hge
        dsimp only [width, tail] at hj
        by_cases hlt : «end».val < values.val.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hj; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hj; omega
      refine ⟨k, hfk, hkEnd, ?_⟩
      rw [hgetK]; dsimp only; omega
  have hfvFrame : ∀ r j, frameValue (EngineRd self1').s r j = frameValue (EngineRd e2).s r j := by
    intro r j; unfold frameValue; simp [hfvEq]
  have hfvAt : ∀ j, j < width → mask.val.testBit j = true →
      ∃ v0, frameValue (EngineRd self1').s (Rd.EnvCore.ofNode
        { parent := parent, value := inlineVal, len := i6, subst := subst,
          link := lnk1, pruned := nbe.ROOT, presence := mask }).region j = some v0 ∧
        EnvHasCell (EngineRd en0) env1 (base1Val + j) v0 := by
    intro j hj htb
    have hj64 : j < 64 := by
      obtain ⟨k, hfk, hkE, hkb⟩ := (hmaskBit j).mp htb
      have hrk := hrange1 k hkE hfk; omega
    obtain ⟨v0, hfv, k, hfk, hkE, hk1, hk2⟩ := hfvSpec j hj64 htb
    refine ⟨v0, ?_, ?_⟩
    · rw [hfvFrame]
      change frameValue (EngineRd e2).s ⟨mask, frameWord lnk1, inlineVal⟩ j = some v0
      rw [hfw1]; exact hfv
    · have hc := hcells (values.val[k]'(by omega)) (List.getElem_mem (by omega))
      rw [hk1, hk2] at hc; exact hc
  have hrepNew : EnvRep (EngineRd self1') id1 (σ.sparseWindow idxList base1Val (len.val - base1Val)) := by
    have h1 := sparse_window_frame (tail := tail) (width := width) (base := base1Val)
      hrep0 ((hx0.trans hp1Ext).trans hx2) hnewAt hstartNe hstartNotDense rfl
      (((hx0.trans hp1Ext).trans hx2).substOpt hsub0) (by change i6.val = width + tail; omega)
      hbitsWin hfvAt ?_ ?_
    · rwa [hwidthEq] at h1
    · intro htail0
      have hendFull : «end».val = values.val.length := by
        by_contra hne
        have hlt : «end».val < values.val.length := by omega
        dsimp only [tail] at htail0; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at htail0
        have := (hparInv hlt).2.1; omega
      have hwVal : width = len.val - base1Val := by dsimp only [width]; omega
      have hi2Last : len.val = i2.val + 1 := by
        have h1 := hlenLast (by omega)
        have hidxEq : i1.val = values.val.length - 1 := by omega
        have h2 : (values.val[values.val.length - 1]'(by omega)).1 = i2 := by
          have := hvEq; simp only [hidxEq] at this; exact congrArg Prod.fst this
        rw [h2] at h1; exact h1
      refine ⟨by omega, nat_lt_two_pow_of_testBit_false fun b hb => ?_⟩
      by_contra hnt
      have htb : mask.val.testBit b = true := Bool.eq_true_of_not_eq_false hnt
      obtain ⟨k, hfk, hkEnd, hkb⟩ := (hmaskBit b).mp htb
      have hkLe : (values.val[k]'(by omega)).1.val ≤ i2.val := by
        by_cases heq : k = i1.val
        · subst heq; rw [hvEq]
        · have := pairwise_lt_get hsorted (by omega : k < i1.val) (by omega) hi1Lt
          rw [hvEq] at this; dsimp only at this; omega
      omega
    · intro htailPos
      have hendLt : «end».val < values.val.length := by
        by_contra hge; dsimp only [tail] at htailPos
        rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at htailPos; omega
      obtain ⟨hbMod, hbLt, hparRep, _⟩ := hparInv hendLt
      have hwVal : width = base.val - base1Val := by
        dsimp only [width, tail]; rw [ite_eq_left_of_eq_true _ _ (eq_true hendLt)]; omega
      have h64 : 64 ≤ width := by omega
      refine ⟨h64, ?_⟩
      have hparMono := (hparRep.mono hp1Ext).mono hx2
      rwa [show base1Val + width = base.val by omega, show tail = len.val - base.val by
        dsimp only [tail]; rw [ite_eq_left_of_eq_true _ _ (eq_true hendLt)]]
  have hcellsId1 : ∀ j u, EnvHasCell (EngineRd self1') id1 j u → ∃ p ∈ values.val.drop first.val, p.2 = u := by
    intro j u hc
    cases hc with
    | consZero he hf _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
    | consSucc he hf _ _ => rw [hnewAt] at he; cases he; exact absurd hf hstartNe
    | dense he _ hd _ _ =>
      rw [hnewAt] at he; cases he
      change isDenseFrameWord (frameWord lnk1) = true at hd; rw [hstartNotDense] at hd; cases hd
    | frame he _ _ hj64 _ htb hfv =>
      rw [hnewAt] at he; cases he
      obtain ⟨v0, hfv0, k, hfk, hkE, _, hk2⟩ := hfvSpec j hj64 htb
      have hfv1 : frameValue (EngineRd e2).s ⟨mask, start, inlineVal⟩ j = some u := by
        rw [hfvFrame] at hfv
        change frameValue (EngineRd e2).s ⟨mask, frameWord lnk1, inlineVal⟩ j = some u at hfv
        rwa [hfw1] at hfv
      cases Option.some.inj (hfv0.symm.trans hfv1)
      refine ⟨values.val[k]'(by omega), ?_, hk2⟩
      apply List.mem_of_getElem? (i := k - first.val)
      rw [List.getElem?_drop, Nat.add_sub_of_le hfk, List.getElem?_eq_getElem (by omega)]
    | chain he _ _ _ _ hge hcPar =>
      rw [hnewAt] at he; cases he
      have hendLt : «end».val < values.val.length := by
        by_contra hgeE
        have hendFull : «end».val = values.val.length := by omega
        have h1 := hlenLast (by omega)
        have hidxEq : i1.val = values.val.length - 1 := by omega
        have h2 : (values.val[values.val.length - 1]'(by omega)).1 = i2 := by
          have := hvEq; simp only [hidxEq] at this; exact congrArg Prod.fst this
        rw [h2] at h1
        change 64 + _ ≤ i6.val at hge; omega
      obtain ⟨_, _, hparRep, hparMem⟩ := hparInv hendLt
      have hcPar0 : EnvHasCell (EngineRd en) parent _ u :=
        hcPar.back_of_envRep (hp1Ext.trans hx2) hparRep
      obtain ⟨p, hp, rfl⟩ := hparMem _ u hcPar0
      refine ⟨p, ?_, rfl⟩
      rw [← Nat.add_sub_of_le hfirstLtEnd.le, ← List.drop_drop] at hp
      exact List.mem_of_mem_drop hp
  exact ⟨hrepNew, hcellsId1⟩

private theorem sparse_frame_unpack {e2 self1 : nbe.Engine}
    {parent parent1 : nbe.EnvId} {i6 subst start : U32} {mask : U64} {inlineVal : nbe.V}
    (hstartLt : start.val < 2 ^ 30)
    (hsf : nbe.Engine.sparse_frame e2 parent i6 subst mask start inlineVal = ok (parent1, self1)) :
    ∃ lnk1 : U32,
      StoreExtends (EngineRd e2) (EngineRd self1) ∧
      self1.s.frame_values = e2.s.frame_values ∧
      frameWord lnk1 = start ∧
      frameWord lnk1 ≠ nbe.NONE ∧
      isDenseFrameWord (frameWord lnk1) = false ∧
      (EngineRd self1).envAt parent1 = some (Rd.EnvCore.ofNode
        { parent := parent, value := inlineVal, len := i6, subst := subst,
          link := lnk1, pruned := nbe.ROOT, presence := mask }) := by
  unfold nbe.Engine.sparse_frame at hsf
  obtain ⟨id1, hid1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨ep1, hep1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨lnk1, hlnk1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨envs1, henvs1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsf)
  have hid1Len : id1.val = e2.s.envs.val.length := by
    simpa [alloc.vec.Vec.len] using (env_id_spec hid1).1
  have hep1Eq : ep1 = 0x40000000#u32 := by
    unfold nbe.ENV_PRUNED at hep1; have := Result.ok_injective hep1; subst this; decide
  have hlnk1Eq : lnk1 = start ||| 0x40000000#u32 := by
    rw [hep1Eq] at hlnk1; simp only [lift] at hlnk1; exact (Result.ok_injective hlnk1).symm
  have hfw1 : frameWord lnk1 = start :=
    hlnk1Eq ▸ (show (0x40000000#u32) = 1073741824#u32 by decide) ▸ frameWord_sparse_or hstartLt
  have hstartNe : frameWord lnk1 ≠ nbe.NONE := by
    rw [hfw1]; intro heq; have h1 := congrArg UScalar.val heq
    have h2 : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
    omega
  have hstartNotDense : isDenseFrameWord (frameWord lnk1) = false :=
    hfw1 ▸ isDenseFrameWord_of_lt_2p30 hstartLt
  let newNode : nbe.EnvNode :=
    { parent := parent, value := inlineVal, len := i6, subst := subst,
      link := lnk1, pruned := nbe.ROOT, presence := mask }
  have henvs1Val : envs1.val = e2.s.envs.val ++ [newNode] := vec_push_val_ke henvs1
  refine ⟨lnk1, ?_, rfl, hfw1, hstartNe, hstartNotDense, ?_⟩
  · exact
      { levels := fun _ _ h => h
        vals := fun _ _ h => h
        envs := fun e0 x he0 => by
          simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
          obtain ⟨raw, hraw, rfl⟩ := he0
          have hlt := (List.getElem?_eq_some_iff.mp hraw).1
          exact ⟨raw, by rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
        spines := fun _ _ h => h
        spine_args := fun _ _ h => h
        frame_values := fun _ _ h => h
        lists := fun _ _ h => h
        nats := fun _ _ h => h
        substs := fun _ _ h => h
        locals := fun _ _ h => h }
  · have hnewGet : envs1.val[id1.val]? = some newNode := by
      rw [henvs1Val, hid1Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    simp [Rd.envAt, hnewGet, newNode]

private theorem prune_sparse_step_frame {W G0 G Δ} {en0 en e2 self1 : nbe.Engine}
    {env1 parent parent1 : nbe.EnvId} {σ : CEnv}
    {values : Slice (U32 × nbe.V)} {len subst base i2 i6 start : U32}
    {mask : U64} {inlineVal v : nbe.V} {«end» first i1 : Usize}
    (hrep0 : EnvRep (EngineRd en0) env1 σ)
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hcells : ∀ p ∈ values.val, EnvHasCell (EngineRd en0) env1 p.1.val p.2)
    (hsub0 : (EngineRd en0).SubstOptReads subst σ.substOpt)
    (hlenLast : ∀ hne : 0 < values.val.length,
      len.val = (values.val[values.val.length - 1]'(by omega)).1.val + 1)
    (hallowV : ∀ p ∈ values.val, (G0.handles.val p.2).Allows Δ)
    (hx0 : StoreExtends (EngineRd en0) (EngineRd en))
    (hg0 : GhostExtends G0 G (EngineRd en0))
    (hendLe : «end».val ≤ values.val.length)
    (hbaseLe : base.val ≤ len.val)
    (hparRoot : «end».val = values.val.length → ∃ pn, (EngineRd en).envAt parent = some pn ∧ pn.len = 0#u32)
    (hparInv : «end».val < values.val.length →
      base.val % 64 = 0 ∧ base.val < len.val ∧
      EnvRep (EngineRd en) parent (σ.sparseWindow (values.val.map (·.1.val)) base.val (len.val - base.val)) ∧
      (∀ j u, EnvHasCell (EngineRd en) parent j u → ∃ p ∈ values.val.drop «end».val, p.2 = u) ∧
      G.handles.env parent = LocalOrigin.joinList ((values.val.drop «end».val).map (fun p => G0.handles.val p.2)))
    (hgeB : ∀ (k : Nat) (hk : k < values.val.length), «end».val ≤ k → base.val ≤ (values.val[k]'hk).1.val)
    (hi1Val : i1.val = «end».val - 1)
    (hi1Lt : i1.val < values.val.length)
    (hvEq : values.val[i1.val]'hi1Lt = (i2, v))
    (hb1Mod : (i2 &&& ~~~63#u32).val % 64 = 0)
    (hb1Le : (i2 &&& ~~~63#u32).val ≤ i2.val)
    (hb1Hi : i2.val < (i2 &&& ~~~63#u32).val + 64)
    (hi2LtLen : i2.val < len.val)
    (hi2LtBase : i2.val < base.val)
    (hfirstLtEnd : first.val < «end».val)
    (hfirstLtAll : ∀ (k : Nat) (hk : k < values.val.length), k < first.val →
      (values.val[k]'hk).1.val < (i2 &&& ~~~63#u32).val)
    (hrange1 : ∀ (k : Nat) (hk : k < «end».val), first.val ≤ k →
      (i2 &&& ~~~63#u32).val ≤ (values.val[k]'(by omega)).1.val ∧
      (values.val[k]'(by omega)).1.val < (i2 &&& ~~~63#u32).val + 64)
    (hp1 : EnginePost W G Δ en e2 G)
    (hstartLt : start.val < 2 ^ 30)
    (hmaskBit : ∀ b, mask.val.testBit b = true ↔
      ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
        (values.val[k]'(by omega)).1.val - (i2 &&& ~~~63#u32).val = b)
    (hfvSpec : ∀ j, j < 64 → mask.val.testBit j = true →
      ∃ v0, frameValue (EngineRd e2).s ⟨mask, start, inlineVal⟩ j = some v0 ∧
        ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
          (values.val[k]'(by omega)).1.val = (i2 &&& ~~~63#u32).val + j ∧
          (values.val[k]'(by omega)).2 = v0)
    (hi6Val : i6.val = len.val - (i2 &&& ~~~63#u32).val)
    (hsf : nbe.Engine.sparse_frame e2 parent i6 subst mask start inlineVal = ok (parent1, self1)) :
    let oNew := LocalOrigin.joinList ((values.val.drop first.val).map (fun p => G0.handles.val p.2))
    EnginePost W G Δ e2 self1 (G.withEnv parent1 oNew) ∧
    EnvRep (EngineRd self1) parent1
      (σ.sparseWindow (values.val.map (·.1.val)) (i2 &&& ~~~63#u32).val (len.val - (i2 &&& ~~~63#u32).val)) ∧
    (∀ j u, EnvHasCell (EngineRd self1) parent1 j u → ∃ p ∈ values.val.drop first.val, p.2 = u) ∧
    (G.withEnv parent1 oNew).handles.env parent1 = oNew := by
  intro oNew
  obtain ⟨lnk1, hx2, hfvEq, hfw1, hstartNe, hstartNotDense, hnewAt⟩ :=
    sparse_frame_unpack hstartLt hsf
  obtain ⟨hrepNew, hcellsId1⟩ := prune_sparse_step_rep hrep0 hsorted hcells hsub0 hlenLast
    hx0 hp1.ext hx2 hfvEq hendLe hbaseLe
    (fun hlt => let ⟨a, b, c, d, _⟩ := hparInv hlt; ⟨a, b, c, d⟩)
    hgeB hi1Val hi1Lt hvEq hb1Mod hb1Le hb1Hi hi2LtLen hi2LtBase hfirstLtEnd hfirstLtAll hrange1
    hmaskBit hfvSpec hi6Val hfw1 hstartNe hstartNotDense hnewAt
  have horigNew : ∀ j u, EnvHasCell (EngineRd self1) parent1 j u → UsableBy oNew (G.handles.val u) := by
    intro j u hc
    obtain ⟨p, hp, rfl⟩ := hcellsId1 j u hc
    obtain ⟨a, _, ha⟩ := (hcells p (List.mem_of_mem_drop hp)).reads hrep0
    rw [hg0.valOrigin ha]
    exact origin_mem_joinList_refines (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (fun o ho => let ⟨q, hq, hqEq⟩ := List.mem_map.mp ho; hqEq ▸ hallowV q (List.mem_of_mem_drop hq))
  have hparLen1 : i6.val ≤ 64 → ∃ pn, (EngineRd e2).envAt parent = some pn ∧ pn.len = 0#u32 := by
    intro hle64
    by_cases hendFull : «end».val = values.val.length
    · obtain ⟨pn, hpn, hlen0⟩ := hparRoot hendFull
      exact ⟨pn, hp1.ext.envs _ _ hpn, hlen0⟩
    · obtain ⟨hbMod, hbLt, _, _, _⟩ := hparInv (Nat.lt_of_le_of_ne hendLe hendFull)
      omega
  obtain ⟨hp2, hG2id⟩ := sparse_frame_spec hp1.inv hstartLt hparLen1 hsf hrepNew horigNew
  exact ⟨hp2, hrepNew, hcellsId1, hG2id⟩

private theorem prune_sparse_loop0_spec {W G0 Δ} {en0 : nbe.Engine} {env1 : nbe.EnvId} {σ : CEnv}
    {values : Slice (U32 × nbe.V)} {len subst : U32} {sStr eEnv cCtx}
    (hrep0 : EnvRep (EngineRd en0) env1 σ)
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hcells : ∀ p ∈ values.val, EnvHasCell (EngineRd en0) env1 p.1.val p.2)
    (hsub0 : (EngineRd en0).SubstOptReads subst σ.substOpt)
    (hlastLen : ∀ p ∈ values.val, p.1.val < len.val)
    (hlenLast : ∀ hne : 0 < values.val.length,
      len.val = (values.val[values.val.length - 1]'(by omega)).1.val + 1)
    (hallowV : ∀ p ∈ values.val, (G0.handles.val p.2).Allows Δ) :
    let oNew := LocalOrigin.joinList (values.val.map (fun p => G0.handles.val p.2))
    ∀ (G : Ghost) (en en' : nbe.Engine) (parent parent' : nbe.EnvId) («end» : Usize) (base base' : U32),
      Inv W G Δ en →
      StoreExtends (EngineRd en0) (EngineRd en) →
      GhostExtends G0 G (EngineRd en0) →
      «end».val ≤ values.val.length →
      base.val ≤ len.val →
      («end».val = values.val.length → ∃ pn, (EngineRd en).envAt parent = some pn ∧ pn.len = 0#u32) →
      («end».val < values.val.length →
        base.val % 64 = 0 ∧ base.val < len.val ∧
        EnvRep (EngineRd en) parent (σ.sparseWindow (values.val.map (·.1.val)) base.val (len.val - base.val)) ∧
        (∀ j v, EnvHasCell (EngineRd en) parent j v → ∃ p ∈ values.val.drop «end».val, p.2 = v) ∧
        G.handles.env parent = LocalOrigin.joinList ((values.val.drop «end».val).map (fun p => G0.handles.val p.2))) →
      (∀ (k : Nat) (hk : k < values.val.length), k < «end».val → (values.val[k]'hk).1.val < base.val) →
      (∀ (k : Nat) (hk : k < values.val.length), «end».val ≤ k → base.val ≤ (values.val[k]'hk).1.val) →
      nbe.Engine.prune_sparse_loop0 values en env1 len subst parent «end» base sStr eEnv cCtx =
        ok (en', parent', base') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        («end».val > 0 ∨ «end».val < values.val.length →
          base'.val % 64 = 0 ∧ base'.val < len.val ∧
          (∀ p ∈ values.val, base'.val ≤ p.1.val) ∧
          EnvRep (EngineRd en') parent' (σ.sparseWindow (values.val.map (·.1.val)) base'.val (len.val - base'.val)) ∧
          (∀ j v, EnvHasCell (EngineRd en') parent' j v → ∃ p ∈ values.val, p.2 = v) ∧
          G'.handles.env parent' = oNew) := by
  intro oNew
  partial_induct nbe.Engine.prune_sparse_loop0
  intro rec ih G en en' parent parent' «end» base base' hinv hx0 hg0 hendLe hbaseLe hparRoot hparInv hltB hgeB h
  dsimp only at h
  by_cases hpos : «end» > 0#usize
  · have hposNat : 0 < «end».val := hpos
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, v⟩, hv, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    simp only [lift] at hi3
    have hi3Eq : i3 = ~~~63#u32 := (Result.ok_injective hi3).symm
    subst hi3Eq
    obtain ⟨base1, hbase1, h⟩ := bind_eq_ok h
    simp only [lift] at hbase1
    have hbase1Eq : base1 = i2 &&& ~~~63#u32 := (Result.ok_injective hbase1).symm
    subst hbase1Eq
    obtain ⟨_, hfirst, h⟩ := bind_eq_ok h
    cases (Result.ok_injective hfirst).symm.trans (Result.ok_injective hi1)
    obtain ⟨⟨e1, first⟩, hloop0, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨⟨s1, mask, start, inlineVal⟩, hbr, h⟩ := bind_eq_ok h
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    obtain ⟨⟨parent1, self1⟩, hsf, hrec⟩ := bind_eq_ok h
    have hi1Val : i1.val = «end».val - 1 := usize_pred_val_ke hi1 hposNat
    have hi1Lt : i1.val < values.val.length := by omega
    have hvGet := slice_index_usize_eq_ke hv
    have hvEq : values.val[i1.val]'hi1Lt = (i2, v) := by
      rw [List.getElem?_eq_getElem hi1Lt] at hvGet; exact Option.some.inj hvGet
    obtain ⟨hb1Mod, hb1Le, hb1Hi⟩ := u32_and_not_63 i2
    have hi2LtLen : i2.val < len.val := hlastLen (i2, v) (hvEq ▸ List.getElem_mem hi1Lt)
    have hi2LtBase : i2.val < base.val := by
      have := hltB i1.val hi1Lt (by omega)
      rw [hvEq] at this; exact this
    have hfirstGe : (i2 &&& ~~~63#u32).val ≤ (values.val[i1.val]'hi1Lt).1.val := by
      rw [hvEq]; exact hb1Le
    obtain ⟨he1Eq, hfirstLe, hfirstGeAll, hfirstLtAll⟩ :=
      prune_sparse_loop0_loop0_spec hsorted en e1 i1 first hi1Lt hfirstGe hloop0
    subst e1
    have hfirstLtEnd : first.val < «end».val := by omega
    have hi4Val : i4.val = «end».val - first.val := by
      simp only [lift] at hi4; rw [← Result.ok_injective hi4]
      exact uscalar_wrapping_sub_val «end» first (Nat.le_of_lt hfirstLtEnd)
    have hrange1 : ∀ (k : Nat) (hk : k < «end».val), first.val ≤ k →
        (i2 &&& ~~~63#u32).val ≤ (values.val[k]'(by omega)).1.val ∧
        (values.val[k]'(by omega)).1.val < (i2 &&& ~~~63#u32).val + 64 := by
      intro k hk hfk
      refine ⟨hfirstGeAll k (by omega) hfk, ?_⟩
      by_cases heq : k = i1.val
      · subst heq; rw [hvEq]; exact hb1Hi
      · have hkLt := pairwise_lt_get hsorted (by omega : k < i1.val) (by omega) hi1Lt
        rw [hvEq] at hkLt; dsimp only at hkLt; omega
    let e2 : nbe.Engine := { en with s := s1 }
    have hbrSpec : EnginePost W G Δ en e2 G ∧
        start.val < 2 ^ 30 ∧
        (∀ b, mask.val.testBit b = true ↔
          ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
            (values.val[k]'(by omega)).1.val - (i2 &&& ~~~63#u32).val = b) ∧
        (∀ j, j < 64 → mask.val.testBit j = true →
          ∃ v0, frameValue (EngineRd e2).s ⟨mask, start, inlineVal⟩ j = some v0 ∧
            ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
              (values.val[k]'(by omega)).1.val = (i2 &&& ~~~63#u32).val + j ∧
              (values.val[k]'(by omega)).2 = v0) := by
      by_cases h1 : i4 = 1#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hbr
        obtain ⟨⟨i5, _⟩, hi5, hbr⟩ := bind_eq_ok hbr
        obtain ⟨i6', hi6', hbr⟩ := bind_eq_ok hbr
        obtain ⟨i7, hi7, hbr⟩ := bind_eq_ok hbr
        obtain ⟨⟨_, v1⟩, hv1, hbr⟩ := bind_eq_ok hbr
        have hbrEq := Result.ok_injective hbr
        have hs1Eq : s1 = en.s := (congrArg Prod.fst hbrEq).symm
        have hmaskEq : mask = i7 := (congrArg (Prod.fst ∘ Prod.snd) hbrEq).symm
        have hstartEq : start = 0#u32 := (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hbrEq).symm
        have hvalEq : inlineVal = v1 := (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hbrEq).symm
        have hlen1 : «end».val - first.val = 1 := by
          have : i4.val = 1 := congrArg UScalar.val h1; omega
        have hi5Get := slice_index_usize_eq_ke hi5
        have hv1Get := slice_index_usize_eq_ke hv1
        have hfLtV : first.val < values.val.length := by omega
        have hpairEq : values.val[first.val]'hfLtV = (i5, v1) := by
          rw [List.getElem?_eq_getElem hfLtV] at hi5Get hv1Get
          have h1' := Option.some.inj hi5Get
          have h2' := Option.some.inj hv1Get
          have hf1 : (values.val[first.val]'hfLtV).1 = i5 := congrArg Prod.fst h1'
          have hf2 : (values.val[first.val]'hfLtV).2 = v1 := congrArg Prod.snd h2'
          exact Prod.ext hf1 hf2
        have hrF := hrange1 first.val hfirstLtEnd (Nat.le_refl _)
        rw [hpairEq] at hrF; dsimp only at hrF
        have hi6'Val : i6'.val = i5.val - (i2 &&& ~~~63#u32).val := by
          simp only [lift] at hi6'; rw [← Result.ok_injective hi6']
          exact uscalar_wrapping_sub_val i5 (i2 &&& ~~~63#u32) hrF.1
        have hi6'Lt64 : i6'.val < 64 := by omega
        have hi7Val : i7.val = 2 ^ i6'.val := by
          simp only [lift] at hi7; rw [← Result.ok_injective hi7]
          exact u64_shift_one_val hi6'Lt64
        refine ⟨by rw [show e2 = en by simp [e2, hs1Eq]]; exact EnginePost.refl hinv,
          by rw [hstartEq]; decide, fun b => ?_, fun j hj htb => ?_⟩
        · rw [hmaskEq, hi7Val, Nat.testBit_two_pow, decide_eq_true_eq]
          constructor
          · intro hbe
            refine ⟨first.val, Nat.le_refl _, hfirstLtEnd, ?_⟩
            rw [hpairEq]; dsimp only; omega
          · rintro ⟨k, hfk, hkE, hkb⟩
            have hkf : k = first.val := by omega
            subst hkf; rw [hpairEq] at hkb; dsimp only at hkb; omega
        · rw [hmaskEq, hi7Val, Nat.testBit_two_pow, decide_eq_true_eq] at htb
          refine ⟨v1, ?_, first.val, Nat.le_refl _, hfirstLtEnd, ?_, ?_⟩
          · unfold frameValue
            simp [hmaskEq, hvalEq, hi7Val, htb]
          · rw [hpairEq]; dsimp only; omega
          · rw [hpairEq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hbr
        obtain ⟨start1, hstart, hbr⟩ := bind_eq_ok hbr
        obtain ⟨⟨e2', mask1⟩, hloop1, hbr⟩ := bind_eq_ok hbr
        have hbrEq := Result.ok_injective hbr
        have hs1Eq : s1 = e2'.s := (congrArg Prod.fst hbrEq).symm
        have hmaskEq : mask = mask1 := (congrArg (Prod.fst ∘ Prod.snd) hbrEq).symm
        have hstartEq : start = start1 := (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hbrEq).symm
        obtain ⟨hp1, hfv2, hmask2⟩ := prune_sparse_loop0_loop1_spec hsorted hendLe en e2' 0#u64 mask1 first
          hinv (by omega) hrange1 (fun b hb => by simp at hb) hloop1
        obtain ⟨hstartVal, hstartLt30⟩ := frame_id_spec hstart
        have hstartLen : start1.val = en.s.frame_values.val.length := by
          simpa [alloc.vec.Vec.len] using hstartVal
        have he2Eq : e2 = e2' := by
          dsimp only [e2]; rw [hs1Eq]
          exact prune_sparse_loop0_loop1_same_engine en e2' 0#u64 mask1 first hloop1
        have hmaskBit' : ∀ b, mask1.val.testBit b = true ↔
            ∃ k, first.val ≤ k ∧ ∃ hk : k < «end».val,
              (values.val[k]'(by omega)).1.val - (i2 &&& ~~~63#u32).val = b := by
          intro b; simpa using hmask2 b
        have hlenGe2 : 2 ≤ «end».val - first.val := by
          have : i4.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h); omega
        obtain ⟨hsubListEq, hnotPow⟩ := prune_sparse_maskIndices_notPow hsorted hendLe hfirstLtEnd
          hlenGe2 hrange1 hmaskBit'
        refine ⟨he2Eq ▸ hp1, hstartEq ▸ hstartLt30, hmaskEq ▸ hmaskBit', fun j hj htb => ?_⟩
        rw [hmaskEq] at htb
        obtain ⟨k, hfk, hkE, hkb⟩ := (hmaskBit' j).mp htb
        have hrk := hrange1 k hkE hfk
        have hpop : bitsBelow mask1.val j = k - first.val := by
          apply bitsBelow_maskIndices (width := 64)
          rw [hsubListEq, List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            show first.val + (k - first.val) = k by omega, List.getElem?_eq_getElem (by omega)]
          simp only [Option.map_some, hkb]
        refine ⟨(values.val[k]'(by omega)).2, ?_, k, hfk, hkE, by omega, rfl⟩
        unfold frameValue
        simp only [hmaskEq, hstartEq, hnotPow j, ↓reduceIte]
        rw [he2Eq, hfv2, hpop, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_take_of_lt (by omega),
          List.getElem?_drop, show first.val + (k - first.val) = k by omega,
          List.getElem?_eq_getElem (by omega)]
        rfl
    obtain ⟨hp1, hstartLt, hmaskBit, hfvSpec⟩ := hbrSpec
    have hi6Val := u32_sub_val_ke hi6 (Nat.le_of_lt (Nat.lt_of_le_of_lt hb1Le hi2LtLen))
    obtain ⟨hp2, hrepNew, hcellsId1, hG2id⟩ := prune_sparse_step_frame hrep0 hsorted hcells hsub0
      hlenLast hallowV hx0 hg0 hendLe hbaseLe hparRoot hparInv hgeB hi1Val hi1Lt hvEq
      hb1Mod hb1Le hb1Hi hi2LtLen hi2LtBase hfirstLtEnd hfirstLtAll hrange1
      hp1 hstartLt hmaskBit hfvSpec hi6Val hsf
    let suffixOrigin := LocalOrigin.joinList ((values.val.drop first.val).map (fun p => G0.handles.val p.2))
    have hparInv1 : first.val < values.val.length →
        (i2 &&& ~~~63#u32).val % 64 = 0 ∧ (i2 &&& ~~~63#u32).val < len.val ∧
        EnvRep (EngineRd self1) parent1
          (σ.sparseWindow (values.val.map (·.1.val)) (i2 &&& ~~~63#u32).val (len.val - (i2 &&& ~~~63#u32).val)) ∧
        (∀ j u, EnvHasCell (EngineRd self1) parent1 j u → ∃ p ∈ values.val.drop first.val, p.2 = u) ∧
        (G.withEnv parent1 suffixOrigin).handles.env parent1 = suffixOrigin := fun _ =>
      ⟨hb1Mod, by omega, hrepNew, hcellsId1, hG2id⟩
    have hp12 := hp1.trans hp2
    obtain ⟨G', hp3, hfin⟩ := ih (G.withEnv parent1 suffixOrigin) self1 en' parent1 parent' first (i2 &&& ~~~63#u32) base'
      hp12.inv (hx0.trans hp12.ext) (hg0.trans hp12.ghost hx0) (by omega) (by omega)
      (fun heq => by omega) hparInv1 hfirstLtAll hfirstGeAll hrec
    exact ⟨G', hp12.trans hp3, fun _ => hfin (.inr (by omega))⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)] at h
    obtain ⟨rfl, h23⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    have hend0 : «end».val = 0 := by have : ¬ (0 < «end».val) := hpos; omega
    refine ⟨G, EnginePost.refl hinv, fun hne => ?_⟩
    have hlt : «end».val < values.val.length := by rcases hne with h1 | h2 <;> omega
    obtain ⟨hbMod, hbLt, hrepP, hmemP, hGP⟩ := hparInv hlt
    rw [hend0, List.drop_zero] at hmemP hGP
    refine ⟨hbMod, hbLt, fun p hp => ?_, hrepP, hmemP, hGP⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact hgeB k hk (by omega)

theorem prune_sparse_spec {W G Δ} {en en' : nbe.Engine} {env1 canonical : nbe.EnvId}
    {values : Slice (U32 × nbe.V)} {σ : CEnv}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hsorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hcells : ∀ p ∈ values.val, EnvHasCell (EngineRd en) env1 p.1.val p.2)
    (h : nbe.Engine.prune_sparse en env1 values = ok (canonical, en')) :
    ∃ G' σ',
      EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') canonical σ' ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ p ∈ values.val, ∃ a, ReadsVal (EngineRd en') p.2 a ∧ σ'.cell p.1.val = some a) ∧
      (∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal (EngineRd en') p.2 a) ∧
      UsableBy (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2)))
        (G'.handles.env canonical) ∧
      UsableBy (G.handles.env env1) (G'.handles.env canonical) := by
  have hallowV : ∀ p ∈ values.val, (G.handles.val p.2).Allows Δ := fun p hp =>
    hinv.envOrigin env1 σ p.1.val p.2 hrep (hcells p hp) Δ hallow
  have hrefV : (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2))).Refines
      (G.handles.env env1) := by
    apply origin_joinList_refines
    intro o ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    exact hinv.envOrigin env1 σ p.1.val p.2 hrep (hcells p hp)
  unfold nbe.Engine.prune_sparse at h
  obtain ⟨oLast, hoLast, h⟩ := bind_eq_ok h
  obtain ⟨⟨iLast, vLast⟩, hexp, h⟩ := bind_eq_ok h
  have hoLastSome := option_expect_eq hexp
  rw [hoLastSome] at hoLast
  obtain ⟨hneV, hlastGet⟩ := slice_last_spec hoLast
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  obtain ⟨_, hlift, h⟩ := bind_eq_ok h
  cases Result.ok_injective hlift
  obtain ⟨enNode, henNode, h⟩ := bind_eq_ok h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨parent0, hroot, h⟩ := bind_eq_ok h
  obtain ⟨⟨eMid, parent1, base⟩, hloop0, h⟩ := bind_eq_ok h
  have hlastMem : (iLast, vLast) ∈ values.val := List.mem_of_getElem? hlastGet
  obtain ⟨_, lastCell, _⟩ := (hcells _ hlastMem).reads hrep
  have lastLt : iLast.val < σ.cells.length := by
    by_contra notLt
    simp [CEnv.cell, List.getElem?_eq_none (Nat.le_of_not_gt notLt)] at lastCell
  obtain ⟨node, _, _, length⟩ := hrep.node
  have lenFit : iLast.val + 1 < 2 ^ 32 := by
    have bound : node.len.val < 2 ^ 32 := node.len.hBounds
    omega
  have hlenVal : len.val = iLast.val + 1 := by
    rw [← Result.ok_injective hlen]
    exact u32_wrapping_add_val _ _ lenFit
  have hlastLen : ∀ p ∈ values.val, p.1.val < len.val := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    by_cases heq : k = values.val.length - 1
    · have hget : values.val[values.val.length - 1]'(by omega) = (iLast, vLast) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlastGet; exact Option.some.inj hlastGet
      subst heq; rw [hget]; dsimp only; omega
    · have hlt := pairwise_lt_get hsorted (by omega : k < values.val.length - 1) hk (by omega)
      have hget : values.val[values.val.length - 1]'(by omega) = (iLast, vLast) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlastGet; exact Option.some.inj hlastGet
      rw [hget] at hlt; dsimp only at hlt; omega
  have hlenLast : ∀ _ : 0 < values.val.length,
      len.val = (values.val[values.val.length - 1]'(by omega)).1.val + 1 := by
    intro _
    have hget : values.val[values.val.length - 1]'(by omega) = (iLast, vLast) := by
      rw [List.getElem?_eq_getElem (by omega)] at hlastGet; exact Option.some.inj hlastGet
    rw [hget]; exact hlenVal
  have henNodeGet := vec_index_usize_eq_ke henNode
  rw [cast_u32_usize_val] at henNodeGet
  have hsub0 : (EngineRd en).SubstOptReads enNode.subst σ.substOpt := by
    obtain ⟨nd, hnd, hsr, _⟩ := hrep.nodeOpt
    have h1 : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode enNode) := by simp [Rd.envAt, henNodeGet]
    rw [h1] at hnd; cases hnd; exact hsr
  let oNew := LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2))
  let idxList := values.val.map (·.1.val)
  have hparRoot0 : (Slice.len values).val = values.val.length →
      ∃ pn, (EngineRd en).envAt parent0 = some pn ∧ pn.len = 0#u32 := by
    intro _
    obtain ⟨hrootRep, _⟩ := view_root_of_spec hinv hvw hrep hroot
    obtain ⟨pn, hpn, _, hpnLen⟩ := hrootRep.node
    exact ⟨pn, hpn, UScalar.eq_of_val_eq (by simpa [CEnv.cells] using hpnLen)⟩
  obtain ⟨G1, hp1, hfin1⟩ := prune_sparse_loop0_spec hrep hsorted hcells hsub0 hlastLen hlenLast hallowV
    G en eMid parent0 parent1 (Slice.len values) len base
    hinv (.refl _) (.refl _ _) (Nat.le_refl _) (Nat.le_refl _) hparRoot0
    (fun hlt => absurd hlt (lt_irrefl _))
    (fun k hk _ => hlastLen _ (List.getElem_mem hk))
    (fun k hk hge => by simp [Slice.len] at hge; omega) hloop0
  obtain ⟨hbMod, hbLt, hallGeB, hrepP1, hmemP1, hGP1⟩ := hfin1 (.inl hneV)
  -- Helper: finish once we have `EnvRep (EngineRd en') canonical (σ.sparseWindow idxList 0 len.val)`
  -- and `G'.handles.env canonical = oNew`!
  have hfinish : ∀ {G' : Ghost} {en' : nbe.Engine} {can : nbe.EnvId},
      EnginePost W G Δ en en' G' →
      EnvRep (EngineRd en') can (σ.sparseWindow idxList 0 len.val) →
      G'.handles.env can = oNew →
      ∃ G' σ',
        EnginePost W G Δ en en' G' ∧
        EnvRep (EngineRd en') can σ' ∧
        σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
        (∀ p ∈ values.val, ∃ a, ReadsVal (EngineRd en') p.2 a ∧ σ'.cell p.1.val = some a) ∧
        (∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal (EngineRd en') p.2 a) ∧
        UsableBy oNew (G'.handles.env can) ∧
        UsableBy (G.handles.env env1) (G'.handles.env can) := by
    intro G' en' can hp' hrepC hGC
    refine ⟨G', σ.sparseWindow idxList 0 len.val, hp', hrepC, rfl, ?_, ?_, ?_,
      by rw [hGC]; exact .refl _, by rw [hGC]; exact hrefV⟩
    · refine ⟨rfl, fun i a hc => ?_⟩
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · simpa using hc
      · cases hc
    · intro p hp
      obtain ⟨a, hσc, ha⟩ := (hcells p hp).reads hrep
      refine ⟨a, ha.mono hp'.ext, ?_⟩
      rw [CEnv.sparseWindow_cell]
      have hlt : p.1.val < len.val := hlastLen p hp
      have hmem : p.1.val ∈ idxList := List.mem_map.mpr ⟨p, hp, rfl⟩
      simp only [Nat.zero_add, hlt, true_and, hmem, ↓reduceIte, hσc]
    · intro i a hc
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · rename_i hcond
        rw [Nat.zero_add] at hcond hc
        obtain ⟨p, hp, hp1Eq⟩ := List.mem_map.mp hcond.2
        obtain ⟨b, hσc, hb⟩ := (hcells p hp).reads hrep
        rw [hp1Eq] at hσc
        rw [hσc] at hc
        cases Option.some.inj hc
        exact ⟨p, hp, hp1Eq, hb.mono hp'.ext⟩
      · cases hc
  change (if base > 0#u32 then _ else _) = ok (canonical, en') at h
  by_cases hbPos : base > 0#u32
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbPos)] at h
    obtain ⟨start, hstart, h⟩ := bind_eq_ok h
    obtain ⟨_, hstartLt⟩ := frame_id_spec hstart
    obtain ⟨lnk1, hxF, _, _, hstartNe, hstartNotDense, hnewAt⟩ :=
      sparse_frame_unpack hstartLt h
    have hbase64 : 64 ≤ base.val := by have : 0 < base.val := hbPos; omega
    have hrepF : EnvRep (EngineRd en') canonical (σ.sparseWindow idxList 0 len.val) := by
      have h1 := sparse_window_frame (tail := len.val - base.val) (width := base.val) (base := 0)
        hrep (hp1.ext.trans hxF) hnewAt hstartNe hstartNotDense rfl
        ((hp1.ext.trans hxF).substOpt hsub0) (by change len.val = base.val + (len.val - base.val); omega)
        (fun i hi => by
          change (0 : Nat).testBit i = true ↔ 0 + i ∈ idxList
          rw [Nat.zero_testBit, Nat.zero_add]
          constructor
          · intro hc; cases hc
          · intro hmem
            obtain ⟨p, hp, hp1Eq⟩ := List.mem_map.mp hmem
            have := hallGeB p hp; omega)
        (fun i _ htb => by change (0 : Nat).testBit i = true at htb; simp at htb)
        (fun h0 => by omega)
        (fun _ => ⟨hbase64, by rw [Nat.zero_add]; exact hrepP1.mono hxF⟩)
      rwa [show base.val + (len.val - base.val) = len.val by omega] at h1
    have horigF : ∀ j u, EnvHasCell (EngineRd en') canonical j u → UsableBy oNew (G1.handles.val u) := by
      intro j u hc
      cases hc with
      | consZero he0 hfs => rw [hnewAt] at he0; cases he0; exact absurd hfs hstartNe
      | consSucc he0 hfs => rw [hnewAt] at he0; cases he0; exact absurd hfs hstartNe
      | dense he0 _ hd0 =>
        rw [hnewAt] at he0; cases he0
        change isDenseFrameWord (frameWord lnk1) = true at hd0
        rw [hstartNotDense] at hd0; cases hd0
      | frame he0 _ _ _ _ htb =>
        rw [hnewAt] at he0; cases he0; change (0 : Nat).testBit j = true at htb; simp at htb
      | chain he0 _ _ _ _ _ hcPar =>
        rw [hnewAt] at he0; cases he0
        have hcParMid := hcPar.back_of_envRep hxF hrepP1
        obtain ⟨p, hp, rfl⟩ := hmemP1 _ _ hcParMid
        obtain ⟨a, _, ha⟩ := (hcells p hp).reads hrep
        rw [hp1.ghost.valOrigin ha]
        exact origin_mem_joinList_refines (List.mem_map.mpr ⟨p, hp, rfl⟩)
          (fun o ho => let ⟨q, hq, hqEq⟩ := List.mem_map.mp ho; hqEq ▸ hallowV q hq)
    obtain ⟨hp2, hG2id1⟩ := sparse_frame_spec hp1.inv hstartLt (fun hle64 => by omega) h hrepF horigF
    exact hfinish (hp1.trans hp2) hrepF hG2id1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbPos)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hb0 : base.val = 0 := by have : ¬ (base.val > 0) := hbPos; omega
    have hrep0' : EnvRep (EngineRd eMid) parent1 (σ.sparseWindow idxList 0 len.val) := by
      simpa [hb0] using hrepP1
    exact hfinish hp1 hrep0' hGP1

/-! ### 6. `sparse_key_spec` and `fast_key_env_spec` -/

private theorem sparse_key_loop0_spec {vars : alloc.vec.Vec U32}
    (hvars64 : ∀ v ∈ vars.val, v.val < 64) :
    ∀ (mask mask' : U64) (i : Usize),
      i.val ≤ vars.val.length →
      nbe.Engine.sparse_key_loop0 vars mask i = ok mask' →
      ∀ b, mask'.val.testBit b = true ↔
        mask.val.testBit b = true ∨ ∃ k, i.val ≤ k ∧ ∃ hk : k < vars.val.length, (vars.val[k]'hk).val = b := by
  partial_induct nbe.Engine.sparse_key_loop0
  intro rec ih mask mask' i hiLe h
  dsimp only at h
  by_cases hlt : i < alloc.vec.Vec.len vars
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨vi, hvi, h⟩ := bind_eq_ok h
    obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨mask1, hmask1, h⟩ := bind_eq_ok h
    simp only [lift] at hmask1
    have hmask1Eq : mask1 = mask ||| p := (Result.ok_injective hmask1).symm
    subst hmask1Eq
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hviGet := vec_index_usize_eq_ke hvi
    have hiLt : i.val < vars.val.length := hlt
    have hviEq : vars.val[i.val]'hiLt = vi := by
      rw [List.getElem?_eq_getElem hiLt] at hviGet; exact Option.some.inj hviGet
    have hpVal := u64_shiftLeft_one_val hp (hvars64 vi (hviEq ▸ List.getElem_mem hiLt))
    have hi4Val := usize_succ_val_ke hi4 hiLt vars.slice.property
    have hrec := ih (mask ||| p) mask' i4 (by omega) h
    intro b
    rw [hrec b, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hpVal, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ((hm | rfl) | ⟨k, hik, hk, hkb⟩)
      · exact .inl hm
      · exact .inr ⟨i.val, Nat.le_refl _, hiLt, hviEq.symm ▸ rfl⟩
      · exact .inr ⟨k, by omega, hk, hkb⟩
    · rintro (hm | ⟨k, hik, hk, hkb⟩)
      · exact .inl (.inl hm)
      · by_cases heq : k = i.val
        · subst heq; rw [hviEq] at hkb; exact .inl (.inr hkb)
        · exact .inr ⟨k, by omega, hk, hkb⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    cases Result.ok_injective h
    have hiGe : vars.val.length ≤ i.val := by have : ¬ (i.val < vars.val.length) := hlt; omega
    intro b
    constructor
    · exact .inl
    · rintro (hm | ⟨k, hik, hk, _⟩)
      · exact hm
      · omega

private theorem sparse_key_loop1_loop0_spec {en : nbe.Engine}
    {env1 e1 : U32} {cache_key : U64} {vars : alloc.vec.Vec U32}
    {values : alloc.vec.Vec (U32 × nbe.V)} {i1 : Usize} {index : U32}
    {sStr : Str} {eEnv : env.Environment} {cCtx : synthetic.Context}
    (her : EnvsReadOK (EngineRd en)) (hsp : SparseFrameParentOK (EngineRd en)) :
    ∀ (offset offset' : U32) (cur : nbe.EnvId) (node node' : nbe.EnvNode) (en' : nbe.Engine),
      en.s.envs.val[cur.val]? = some node →
      offset.val ≤ index.val →
      index.val < offset.val + node.len.val →
      (∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset.val + j) v) →
      nbe.Engine.sparse_key_loop1_loop0 en env1 e1 cache_key vars values i1 offset node index sStr eEnv cCtx =
        ok (en', offset', node') →
      en' = en ∧
      ∃ cur', en.s.envs.val[cur'.val]? = some node' ∧
        offset'.val ≤ index.val ∧
        offset'.val + node'.len.val = offset.val + node.len.val ∧
        (frameWord node'.link = nbe.NONE → offset'.val = index.val ∧ node'.len ≠ 0#u32) ∧
        (∀ j v, EnvHasCell (EngineRd en) cur' j v → EnvHasCell (EngineRd en) env1 (offset'.val + j) v) := by
  partial_induct nbe.Engine.sparse_key_loop1_loop0
  intro rec ih offset offset' cur node node' en' hcur hoffLe hidxLt hlift h
  dsimp only at h
  by_cases hlt : offset < index
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨bCons, hbCons, h1⟩ := bind_eq_ok h
    obtain ⟨⟨node1, width⟩, hcw, h2⟩ := bind_eq_ok h1
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    have hbConsEq := env_node_is_cons_spec hbCons
    have hi2Val : i2.val = index.val - offset.val := by
      simp only [lift] at hi2; rw [← Result.ok_injective hi2]
      exact uscalar_wrapping_sub_val index offset hoffLe
    have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
    obtain ⟨σcur, hσcur⟩ := her.1 cur _ hcurAt
    have hcwSpec : node1 = node ∧
        ((frameWord node.link = nbe.NONE ∧ width = 1#u32) ∨
         (frameWord node.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord node.link) = true ∧ width = node.len) ∨
         (frameWord node.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord node.link) = false ∧
          ∃ pn, en.s.envs.val[node.parent.val]? = some pn ∧ width.val = node.len.val - pn.len.val)) := by
      cases bCons with
      | true =>
        simp only [↓reduceIte] at hcw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcw)
        have hfs : frameWord node.link = nbe.NONE := of_decide_eq_true hbConsEq.symm
        exact ⟨rfl, .inl ⟨hfs, rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcw
        have hfs : frameWord node.link ≠ nbe.NONE := of_decide_eq_false hbConsEq.symm
        obtain ⟨bD, hbD, hcw⟩ := bind_eq_ok hcw
        have hbDEq := env_node_is_dense_spec hbD
        cases bD with
        | true =>
          simp only [↓reduceIte] at hcw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcw)
          exact ⟨rfl, .inr (.inl ⟨hfs, hbDEq.symm, rfl⟩)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hcw
          obtain ⟨pn, hpn, hcw⟩ := bind_eq_ok hcw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcw)
          have hpnGet := vec_index_usize_eq_ke hpn
          rw [cast_u32_usize_val] at hpnGet
          have pnAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode pn) := by
            simp [Rd.envAt, hpnGet]
          have parentLength : pn.len.val ≤ node.len.val := by
            cases hσcur with
            | root at0 frame0 _ _ => rw [hcurAt] at at0; cases at0; exact absurd frame0 hfs
            | cons at0 frame0 _ _ _ _ => rw [hcurAt] at at0; cases at0; exact absurd frame0 hfs
            | dense at0 _ dense0 _ _ _ _ _ _ =>
              rw [hcurAt] at at0; cases at0
              change isDenseFrameWord (frameWord node.link) = true at dense0
              rw [hbDEq.symm] at dense0; cases dense0
            | frame at0 _ sparse0 _ _ _ _ _ _ _ le64 =>
              rw [hcurAt] at at0; cases at0
              obtain ⟨p, read, zero⟩ := hsp cur _ hcurAt hfs sparse0 le64
              change (EngineRd en).envAt node.parent = some p at read
              rw [pnAt] at read; cases read
              change pn.len = 0#u32 at zero; simp [zero]
            | @chain _ _ _ _ _ _ tail w0 at0 _ _ _ _ _ parentRep _ _ total _ _ _ =>
              rw [hcurAt] at at0; cases at0
              obtain ⟨p, read, _, len⟩ := EnvRep.node parentRep
              change (EngineRd en).envAt node.parent = some p at read
              rw [pnAt] at read; cases read
              change node.len.val = w0 + tail.length at total
              change pn.len.val = tail.length at len
              omega
          have widthValue : (U32.wrapping_sub node.len pn.len).val = node.len.val - pn.len.val :=
            uscalar_wrapping_sub_val node.len pn.len parentLength
          exact ⟨rfl, .inr (.inr ⟨hfs, hbDEq.symm, pn, hpnGet, widthValue⟩)⟩
    obtain ⟨hn1Eq, hcases⟩ := hcwSpec
    rw [hn1Eq] at h3
    by_cases hltW : i2 < width
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltW)] at h3
      obtain ⟨rfl, h23⟩ := Prod.mk.inj (Result.ok_injective h3)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
      refine ⟨rfl, cur, hcur, hoffLe, rfl, fun hfs => ?_, hlift⟩
      rcases hcases with ⟨_, rfl⟩ | ⟨hne, _, _⟩ | ⟨hne, _, _⟩
      · have : index.val - offset.val < 1 := by have : i2.val < 1 := hltW; omega
        have : offset.val < index.val := hlt; omega
      · exact absurd hfs hne
      · exact absurd hfs hne
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltW)] at h3
      obtain ⟨_, hlift2, h3⟩ := bind_eq_ok h3
      cases Result.ok_injective hlift2
      obtain ⟨node2, hnode2, h3⟩ := bind_eq_ok h3
      obtain ⟨offset1, hoff1, h3⟩ := bind_eq_ok h3
      have hnode2Get := vec_index_usize_eq_ke hnode2
      rw [cast_u32_usize_val] at hnode2Get
      have hi2GeW : width.val ≤ index.val - offset.val := by
        have : ¬ (i2.val < width.val) := hltW; omega
      have hwidthLt : offset.val + width.val ≤ index.val := by omega
      have hsumLt : offset.val + width.val < 2 ^ 32 := by
        have hltU : index.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using index.hBounds
        omega
      have hoff1Val : offset1.val = offset.val + width.val := by
        simp only [lift] at hoff1; rw [← Result.ok_injective hoff1]
        exact u32_wrapping_add_val offset width hsumLt
      have hstepInv : offset1.val + node2.len.val = offset.val + node.len.val ∧
          (∀ j v, EnvHasCell (EngineRd en) node.parent j v → EnvHasCell (EngineRd en) env1 (offset1.val + j) v) := by
        rcases hcases with ⟨hfs, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hfsNe, hnotDense, pn, hpnGet, hwidthVal⟩
        · cases hσcur with
          | root he0 _ hlen0 _ =>
            rw [hcurAt] at he0; cases he0
            change node.len = 0#u32 at hlen0
            have : node.len.val = 0 := congrArg UScalar.val hlen0; omega
          | cons he0 _ hlen0 _ _ hpar =>
            rw [hcurAt] at he0; cases he0
            obtain ⟨pn0, hpn0, _, hpnLen⟩ := EnvRep.node hpar
            change (EngineRd en).envAt node.parent = some pn0 at hpn0
            have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode node2) := by
              simp [Rd.envAt, hnode2Get]
            rw [hpAt] at hpn0; cases hpn0
            change node.len.val = _ + 1 at hlen0
            change node2.len.val = _ at hpnLen
            simp only [CEnv.cells] at hpnLen
            have hne0 : node.len ≠ 0#u32 := fun h0 => by
              have := congrArg UScalar.val h0; change node.len.val = 0 at this; omega
            refine ⟨by change offset1.val = offset.val + 1 at hoff1Val; omega, fun j v hc => ?_⟩
            have hstep := hlift (j + 1) v (.consSucc hcurAt hfs hne0 hc)
            change offset1.val = offset.val + 1 at hoff1Val
            rwa [show offset.val + (j + 1) = offset1.val + j by omega] at hstep
          | dense he0 hf0 _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
          | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
          | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
        · omega
        · cases hσcur with
          | root he0 hf0 _ _ => rw [hcurAt] at he0; cases he0; exact absurd hf0 hfsNe
          | cons he0 hf0 _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hf0 hfsNe
          | dense he0 _ hd0 _ _ _ _ _ _ =>
            rw [hcurAt] at he0; cases he0
            change isDenseFrameWord (frameWord node.link) = true at hd0
            rw [hnotDense] at hd0; cases hd0
          | frame he0 _ _ _ _ _ _ _ _ _ hle64 =>
            rw [hcurAt] at he0; cases he0
            obtain ⟨pn0, hpn0, hpnLen0⟩ := hsp cur _ hcurAt hfsNe hnotDense hle64
            have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode pn) := by
              simp [Rd.envAt, hpnGet]
            change (EngineRd en).envAt node.parent = some pn0 at hpn0
            rw [hpAt] at hpn0; cases hpn0
            change pn.len = 0#u32 at hpnLen0
            have h0 : pn.len.val = 0 := congrArg UScalar.val hpnLen0
            omega
          | chain he0 _ _ _ hwide _ hpar hpos _ hlenC _ _ _ =>
            rw [hcurAt] at he0; cases he0
            have hpnEq : node2 = pn := Option.some.inj (hnode2Get.symm.trans hpnGet)
            subst hpnEq
            obtain ⟨pn0, hpn0, _, hpnLen⟩ := EnvRep.node hpar
            change (EngineRd en).envAt node.parent = some pn0 at hpn0
            have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode node2) := by
              simp [Rd.envAt, hnode2Get]
            rw [hpAt] at hpn0; cases hpn0
            change node.len.val = _ + _ at hlenC
            change node2.len.val = _ at hpnLen
            simp only [CEnv.cells] at hpnLen
            refine ⟨by omega, fun j v hc => ?_⟩
            have hstep := hlift (j + (node.len.val - node2.len.val)) v
              (.chain hcurAt hfsNe hnotDense hpAt (show 0 < node2.len.val by omega)
                (show 64 + node2.len.val ≤ node.len.val by omega) hc)
            rwa [show offset.val + (j + (node.len.val - node2.len.val)) = offset1.val + j by omega] at hstep
      obtain ⟨rfl, cur', h1', h2', h3', h4', h5'⟩ := ih offset1 offset' node.parent node2 node' en'
        hnode2Get (by omega) (by omega) hstepInv.2 h3
      exact ⟨rfl, cur', h1', h2', h3'.trans hstepInv.1, h4', h5'⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    obtain ⟨rfl, h23⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    have hoffEq : offset.val = index.val := by have : ¬ (offset.val < index.val) := hlt; omega
    have hne0 : node.len ≠ 0#u32 := fun h0 => by
      have := congrArg UScalar.val h0; change node.len.val = 0 at this; omega
    exact ⟨rfl, cur, hcur, hoffLe, rfl, fun _ => ⟨hoffEq, hne0⟩, hlift⟩

/-- Non-inline postcondition for `sparse_key` / `fast_key_env`. -/
def FastKeyOk (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (env1 : nbe.EnvId)
    (e : U32) (σ : CEnv) (r : core.result.Result nbe.EnvId nbe.Fail) (en' : nbe.Engine) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok keyEnv =>
      ∃ σ', EnvRep (EngineRd en') keyEnv σ' ∧
        Agree W e σ' σ ∧ σ'.Restricts σ ∧
        (∀ k, σ.Below k → σ'.Below k) ∧
        UsableBy (G.handles.env env1) (G'.handles.env keyEnv)

private theorem inv_insert_sparse_key {W G Δ} {en : nbe.Engine}
    {env1 keyEnv : nbe.EnvId} {e : U32} {cache_key : U64}
    {σ σ' : CEnv} {t' : table.Table nbe.EnvId}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hpack : cache_key.val = env1.val * 2 ^ 32 + e.val)
    (hrep1 : EnvRep (EngineRd en) env1 σ)
    (hrepK : EnvRep (EngineRd en) keyEnv σ')
    (hag : Agree W e σ' σ)
    (hres : σ'.Restricts σ)
    (hu : UsableBy (G.handles.env env1) (G.handles.env keyEnv))
    (hins : table.Table.insert nbe.EnvId.Insts.CoreMarkerCopy nbe.EnvId.Insts.CoreDefaultDefault
      en.s.sparse_keys cache_key keyEnv = ok t') :
    EnginePost W G Δ en { en with s := { en.s with sparse_keys := t' } } G := by
  let en1 : nbe.Engine := { en with s := { en.s with sparse_keys := t' } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hclT := hinv.clearable.sparse_keys.insert
    (table_key_pair_live hpack (.inl (env_slot_lt_max hinv.clearable hrep1.node.choose_spec.1))) hins
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hsk1 : SparseKeysOK W G (EngineRd en1) := by
    intro k v htab
    rcases table_insert_has hins htab with ⟨rfl, rfl⟩ | hold
    · exact ⟨env1, e, σ, σ', hpack, hrep1.mono hx, hrepK.mono hx, hag, hres, hu⟩
    · obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k v hold
      exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
  have hkey1 : KeyEnvCacheOK W G (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f hf => by
        obtain ⟨node, σ0, vs, hnd, hrep0, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩ :=
          hinv.cache.keyEnv.frameIds f hf
        exact ⟨node, σ0, vs, hx.envs _ _ hnd, hrep0.mono hx, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩
      pruned := prunedCacheOK_mono_same_envs hinv.cache.keyEnv.pruned hx (.refl _ _) rfl rfl
      sparseEnvs := fun s0 vs0 c0 hm => by
        obtain ⟨fo0, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm
        exact ⟨fo0, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩, h6⟩
      sparseKeys := hsk1
      sparseFrameParent := hinv.cache.keyEnv.sparseFrameParent }
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      hkey1
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩

private theorem inv_insert_sparse_env {W G Δ} {en : nbe.Engine}
    {subst : U32} {values : alloc.vec.Vec (U32 × nbe.V)} {canonical : nbe.EnvId}
    {old : Option nbe.EnvId} {fo : Option (Assign → Assign)} {σ' : CEnv}
    {hm' : std.collections.hash.map.HashMap (U32 × alloc.vec.Vec (U32 × nbe.V)) nbe.EnvId
        rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hsub : (EngineRd en).SubstOptReads subst fo)
    (hrepC : EnvRep (EngineRd en) canonical σ')
    (hsubEq : σ'.substOpt = fo)
    (hcells : ∀ p ∈ values.val, ∃ a, ReadsVal (EngineRd en) p.2 a ∧ σ'.cell p.1.val = some a)
    (honly : ∀ i a, σ'.cell i = some a → ∃ p ∈ values.val, p.1.val = i ∧ ReadsVal (EngineRd en) p.2 a)
    (hu : UsableBy (LocalOrigin.joinList (values.val.map (fun p => G.handles.val p.2))) (G.handles.env canonical))
    (hins : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32
        (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.V.Insts.CoreCmpEq)))
        (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
          (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.V.Insts.CoreHashHash)))
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        en.s.sparse_envs (subst, values) canonical = ok (old, hm')) :
    EnginePost W G Δ en { en with s := { en.s with sparse_envs := hm' } } G := by
  let en1 : nbe.Engine := { en with s := { en.s with sparse_envs := hm' } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hse1 : SparseEnvsOK G (EngineRd en1) := by
    intro s0 vs0 c0 hm
    rcases hashmap_insert_entries_mem eq_spec_sparse_env_key hins (s0, vs0) c0 hm with ⟨hkeq, rfl⟩ | hold
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkeq
      exact ⟨fo, σ', hx.substOpt hsub, hrepC.mono hx, hsubEq,
        fun p hp => let ⟨a, ha, hc⟩ := hcells p hp; ⟨a, ha.mono hx, hc⟩,
        fun i a hc => let ⟨p, hp, hi, ha⟩ := honly i a hc; ⟨p, hp, hi, ha.mono hx⟩, hu⟩
    · obtain ⟨fo0, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hold
      exact ⟨fo0, σ0, hx.substOpt h1, h2.mono hx, h3,
        fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
        fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩, h6⟩
  have hkey1 : KeyEnvCacheOK W G (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f hf => by
        obtain ⟨node, σ0, vs, hnd, hrep0, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩ :=
          hinv.cache.keyEnv.frameIds f hf
        exact ⟨node, σ0, vs, hx.envs _ _ hnd, hrep0.mono hx, hfs, hdense, hlen, hlt, hvslen, hfv, hu0⟩
      pruned := prunedCacheOK_mono_same_envs hinv.cache.keyEnv.pruned hx (.refl _ _) rfl rfl
      sparseEnvs := hse1
      sparseKeys := fun k v htab => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k v htab
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      sparseFrameParent := hinv.cache.keyEnv.sparseFrameParent }
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      hkey1
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩

private theorem inv_set_sparse_bytes {W G Δ} {en : nbe.Engine} {sb : Usize}
    (hinv : Inv W G Δ en) :
    EnginePost W G Δ en { en with s := { en.s with sparse_bytes := sb } } G := by
  let en1 : nbe.Engine := { en with s := { en.s with sparse_bytes := sb } }
  have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcl1 : StoreClearable en1.s := by
    have h0 := hinv.clearable; cases h0; constructor <;> assumption
  have hc1 : CacheOK W G (EngineRd en1) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv1 : Inv W G Δ en1 :=
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc1
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩,
        hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j v hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j v hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv1, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx⟩

private theorem sparse_key_loop1_loop1_spec {en : nbe.Engine}
    {env1 e1 : U32} {cache_key : U64} {vars : alloc.vec.Vec U32}
    {offset : U32} {cur : nbe.EnvId} {node : nbe.EnvNode} {index start : U32}
    {sStr : Str} {eEnv : env.Environment} {cCtx : synthetic.Context}
    (her : EnvsReadOK (EngineRd en))
    (hcur : en.s.envs.val[cur.val]? = some node)
    (hfs : frameWord node.link ≠ nbe.NONE)
    (hdense : isDenseFrameWord (frameWord node.link) = true)
    (hstart : start = frameWord node.link &&& ~~~DENSE_FRAME_MASK)
    (hlift : ∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset.val + j) v) :
    ∀ (values values' : alloc.vec.Vec (U32 × nbe.V)) (i1 : Usize) (err : Option nbe.LookupErr),
      i1.val ≤ vars.val.length →
      (∀ (k : Nat) (hk : k < vars.val.length), i1.val ≤ k → offset.val ≤ (vars.val[k]'hk).val) →
      values.val.map Prod.fst = vars.val.take i1.val →
      (∀ p ∈ values.val, EnvHasCell (EngineRd en) env1 p.1.val p.2) →
      nbe.Engine.sparse_key_loop1_loop1 en env1 e1 cache_key vars values i1 offset node index start sStr eEnv cCtx =
        ok (values', err) →
      err = none →
      values'.val.map Prod.fst = vars.val ∧
      (∀ p ∈ values'.val, EnvHasCell (EngineRd en) env1 p.1.val p.2) := by
  partial_induct nbe.Engine.sparse_key_loop1_loop1
  intro rec ih values values' i1 err hi1Le hoffLeV hmapFst hcells h herr
  dsimp only at h
  by_cases hlt : i1 < alloc.vec.Vec.len vars
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    obtain ⟨rel, hrel, h⟩ := bind_eq_ok h
    by_cases hge : rel >= node.len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at h
      obtain ⟨_, herr'⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [herr] at herr'; cases herr'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨values1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      have hi1Lt : i1.val < vars.val.length := hlt
      have hidxGet := vec_index_usize_eq_ke hidx
      have hidxEq : vars.val[i1.val]'hi1Lt = idx := by
        rw [List.getElem?_eq_getElem hi1Lt] at hidxGet; exact Option.some.inj hidxGet
      have hoffLeIdx : offset.val ≤ idx.val := hidxEq ▸ hoffLeV i1.val hi1Lt (Nat.le_refl _)
      have hrelVal : rel.val = idx.val - offset.val := by
        simp only [lift] at hrel; rw [← Result.ok_injective hrel]
        exact uscalar_wrapping_sub_val idx offset hoffLeIdx
      have hrelLt : rel.val < node.len.val := by have : ¬ (node.len.val ≤ rel.val) := hge; omega
      have hfvGet := vec_index_usize_eq_ke hv
      have hi4Val : i4.val = i3.val := by
        simp only [lift] at hi4; rw [← Result.ok_injective hi4]; exact cast_u32_usize_val i3
      have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
      have hclear := dense_word_clear_mask (dense_word_ge_mask hdense)
      obtain ⟨σ1, hr1⟩ := her.1 cur _ hcurAt
      have hfit : (frameWord node.link).val - DENSE_FRAME_MASK.val + node.len.val < DENSE_FRAME_MASK.val := by
        cases hr1 with
        | root at0 frame _ _ => rw [hcurAt] at at0; cases at0; exact absurd frame hfs
        | cons at0 frame _ _ _ _ => rw [hcurAt] at at0; cases at0; exact absurd frame hfs
        | dense at0 _ _ _ _ _ _ _ _ fit => rw [hcurAt] at at0; cases at0; exact fit.1
        | frame at0 _ sparse _ _ _ _ _ _ _ _ =>
          rw [hcurAt] at at0; cases at0
          change isDenseFrameWord (frameWord node.link) = false at sparse
          rw [hdense] at sparse; cases sparse
        | chain at0 _ sparse _ _ _ _ _ _ _ _ _ _ =>
          rw [hcurAt] at at0; cases at0
          change isDenseFrameWord (frameWord node.link) = false at sparse
          rw [hdense] at sparse; cases sparse
      have hstartVal : start.val = (frameWord node.link).val - DENSE_FRAME_MASK.val := by
        rw [hstart]; exact hclear
      have hsum : start.val + rel.val < 2 ^ 32 := by
        have half : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
        rw [hstartVal]; rw [half] at hfit; omega
      have hi3Val : i3.val = start.val + rel.val := u32_add_val_ke hi3 hsum
      have hcellIdx : EnvHasCell (EngineRd en) env1 idx.val v := by
        have hc := hlift rel.val v (.dense hcurAt hfs hdense hrelLt (by
          unfold denseFrameValue
          change en.s.frame_values.val[(frameWord node.link).val - DENSE_FRAME_MASK.val + rel.val]? = some v
          rw [← hstartVal, ← hi3Val, ← hi4Val]; exact hfvGet))
        rwa [show offset.val + rel.val = idx.val by omega] at hc
      have hpushVal := vec_push_val_ke hpush
      have hi5Val := usize_succ_val_ke hi5 hi1Lt vars.slice.property
      have hmap1 : values1.val.map Prod.fst = vars.val.take i5.val := by
        rw [hpushVal, List.map_append, hmapFst, List.map_singleton, hi5Val,
          List.take_add_one, List.getElem?_eq_getElem hi1Lt, hidxEq]; simp
      have hcells1 : ∀ p ∈ values1.val, EnvHasCell (EngineRd en) env1 p.1.val p.2 := by
        intro p hp
        rw [hpushVal, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hcells p hp
        · exact hcellIdx
      exact ih values1 values' i5 err (by omega) (fun k hk hik => hoffLeV k hk (by omega))
        hmap1 hcells1 h herr
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have heq : i1.val = vars.val.length := by have : ¬ (i1.val < vars.val.length) := hlt; omega
    rw [heq, List.take_length] at hmapFst
    exact ⟨hmapFst, hcells⟩

private theorem sparse_key_loop1_spec {en : nbe.Engine} {env1 e1 : U32} {cache_key : U64}
    {vars : alloc.vec.Vec U32} {envNode : nbe.EnvNode}
    {sStr : Str} {eEnv : env.Environment} {cCtx : synthetic.Context}
    (her : EnvsReadOK (EngineRd en)) (hsp : SparseFrameParentOK (EngineRd en))
    (hvarsSorted : vars.val.Pairwise (fun a b => a.val < b.val))
    (hvarsLt : ∀ u ∈ vars.val, u.val < envNode.len.val) :
    ∀ (values values' : alloc.vec.Vec (U32 × nbe.V)) (i1 : Usize) (offset : U32)
      (cur : nbe.EnvId) (curNode : nbe.EnvNode) (en' : nbe.Engine) (err : Option nbe.LookupErr),
      i1.val ≤ vars.val.length →
      en.s.envs.val[cur.val]? = some curNode →
      offset.val + curNode.len.val = envNode.len.val →
      (∀ (k : Nat) (hk : k < vars.val.length), i1.val ≤ k → offset.val ≤ (vars.val[k]'hk).val) →
      (∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset.val + j) v) →
      values.val.map Prod.fst = vars.val.take i1.val →
      (∀ p ∈ values.val, EnvHasCell (EngineRd en) env1 p.1.val p.2) →
      nbe.Engine.sparse_key_loop1 en env1 e1 cache_key vars values i1 offset curNode sStr eEnv cCtx =
        ok (en', values', err) →
      en' = en ∧
      (err = none →
        values'.val.map Prod.fst = vars.val ∧
        (∀ p ∈ values'.val, EnvHasCell (EngineRd en) env1 p.1.val p.2)) := by
  partial_induct nbe.Engine.sparse_key_loop1
  intro rec ih values values' i1 offset cur curNode en' err hi1Le hcurGet hoffSum hoffLeV hlift hmapFst hcells h
  dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inl p =>
    obtain ⟨vOut, errOut⟩ := p
    obtain ⟨hEnEq, h23⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    refine ⟨hEnEq.symm, fun herr => ?_⟩
    by_cases hlt : i1 < alloc.vec.Vec.len vars
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hs1
      obtain ⟨index, hindex, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨e3, offset1, node1⟩, hloop0, hs1⟩ := bind_eq_ok hs1
      obtain ⟨bCons, hbCons, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inl _ => cases Result.ok_injective hs1
      | inr p2 =>
        cases Sum.inl.inj (Result.ok_injective hs1)
        have hi1Lt : i1.val < vars.val.length := hlt
        have hidxGet := vec_index_usize_eq_ke hindex
        have hidxEq : vars.val[i1.val]'hi1Lt = index := by
          rw [List.getElem?_eq_getElem hi1Lt] at hidxGet; exact Option.some.inj hidxGet
        have hidxLtEnv : index.val < envNode.len.val := hvarsLt index (hidxEq ▸ List.getElem_mem hi1Lt)
        have hoffLeIdx : offset.val ≤ index.val := hidxEq ▸ hoffLeV i1.val hi1Lt (Nat.le_refl _)
        obtain ⟨he3Eq, cur1, hcur1Get, hoff1Le, hoff1Sum, hnone1, hlift1⟩ :=
          sparse_key_loop1_loop0_spec her hsp offset offset1 cur curNode node1 e3
            hcurGet hoffLeIdx (by omega) hlift hloop0
        subst e3
        have hbConsEq := env_node_is_cons_spec hbCons
        cases bCons with
        | true =>
          simp only [↓reduceIte] at hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          have hfs1 : frameWord node1.link ≠ nbe.NONE := of_decide_eq_false hbConsEq.symm
          obtain ⟨bD, hbD, hs2⟩ := bind_eq_ok hs2
          have hbDEq := env_node_is_dense_spec hbD
          cases bD with
          | true =>
            simp only [↓reduceIte] at hs2
            have hdense1 : isDenseFrameWord (frameWord node1.link) = true := hbDEq.symm
            obtain ⟨start, hstart, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨v1, err1⟩, hloop11, hs2⟩ := bind_eq_ok hs2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
            have hstartEq := env_node_frame_start_spec hstart hdense1
            have hoff1LeV : ∀ (k : Nat) (hk : k < vars.val.length), i1.val ≤ k → offset1.val ≤ (vars.val[k]'hk).val := by
              intro k hk hik
              by_cases heq : k = i1.val
              · subst heq; rw [hidxEq]; exact hoff1Le
              · have := pairwise_lt_get hvarsSorted (by omega : i1.val < k) hi1Lt hk
                rw [hidxEq] at this; omega
            exact sparse_key_loop1_loop1_spec her hcur1Get hfs1 hdense1 hstartEq hlift1
              values v1 i1 err1 hi1Le hoff1LeV hmapFst hcells hloop11 herr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs2
            obtain ⟨rel, _, hs2⟩ := bind_eq_ok hs2
            by_cases hge : rel >= 64#u32
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hs2
              obtain ⟨_, herr'⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
              rw [herr] at herr'; cases herr'
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hs2
              obtain ⟨bit, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨i3, _, hs2⟩ := bind_eq_ok hs2
              by_cases hz : i3 = 0#u64
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hs2
                obtain ⟨_, herr'⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2))
                rw [herr] at herr'; cases herr'
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hs1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))
      have heq : i1.val = vars.val.length := by have : ¬ (i1.val < vars.val.length) := hlt; omega
      rw [heq, List.take_length] at hmapFst
      exact ⟨hmapFst, hcells⟩
  | inr t =>
    by_cases hlt : i1 < alloc.vec.Vec.len vars
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hs1
      obtain ⟨index, hindex, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨e3, offset1, node1⟩, hloop0, hs1⟩ := bind_eq_ok hs1
      obtain ⟨bCons, hbCons, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr _ => cases Result.ok_injective hs1
      | inl t2 =>
        cases Sum.inr.inj (Result.ok_injective hs1)
        obtain ⟨values1, i3, node1'⟩ := t2
        dsimp only at h
        have hi1Lt : i1.val < vars.val.length := hlt
        have hidxGet := vec_index_usize_eq_ke hindex
        have hidxEq : vars.val[i1.val]'hi1Lt = index := by
          rw [List.getElem?_eq_getElem hi1Lt] at hidxGet; exact Option.some.inj hidxGet
        have hidxLtEnv : index.val < envNode.len.val := hvarsLt index (hidxEq ▸ List.getElem_mem hi1Lt)
        have hoffLeIdx : offset.val ≤ index.val := hidxEq ▸ hoffLeV i1.val hi1Lt (Nat.le_refl _)
        obtain ⟨he3Eq, cur1, hcur1Get, hoff1Le, hoff1Sum, hnone1, hlift1⟩ :=
          sparse_key_loop1_loop0_spec her hsp offset offset1 cur curNode node1 e3
            hcurGet hoffLeIdx (by omega) hlift hloop0
        subst e3
        have hbConsEq := env_node_is_cons_spec hbCons
        have hcur1At : (EngineRd en).envAt cur1 = some (Rd.EnvCore.ofNode node1) := by simp [Rd.envAt, hcur1Get]
        have hstepVal : node1' = node1 ∧ i3.val = i1.val + 1 ∧
            ∃ val, values1.val = values.val ++ [(index, val)] ∧ EnvHasCell (EngineRd en) env1 index.val val := by
          cases bCons with
          | true =>
            simp only [↓reduceIte] at hs2
            have hfs1 : frameWord node1.link = nbe.NONE := of_decide_eq_true hbConsEq.symm
            obtain ⟨v1, hpush, hs2⟩ := bind_eq_ok hs2
            obtain ⟨i3', hi3', hs2⟩ := bind_eq_ok hs2
            cases Sum.inl.inj (Result.ok_injective hs2)
            obtain ⟨hoffEq, hne0⟩ := hnone1 hfs1
            have hc0 := hlift1 0 node1.value (.consZero hcur1At hfs1 hne0)
            exact ⟨rfl, usize_succ_val_ke hi3' hi1Lt vars.slice.property, node1.value,
              vec_push_val_ke hpush, by rwa [show offset1.val + 0 = index.val by omega] at hc0⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs2
            have hfs1 : frameWord node1.link ≠ nbe.NONE := of_decide_eq_false hbConsEq.symm
            obtain ⟨bD, hbD, hs2⟩ := bind_eq_ok hs2
            have hbDEq := env_node_is_dense_spec hbD
            cases bD with
            | true =>
              simp only [↓reduceIte] at hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs2
              have hnotDense1 : isDenseFrameWord (frameWord node1.link) = false := hbDEq.symm
              obtain ⟨rel, hrel, hs2⟩ := bind_eq_ok hs2
              by_cases hge : rel >= 64#u32
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hs2; cases Result.ok_injective hs2
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hs2
                obtain ⟨bit, hbit, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3', hi3', hs2⟩ := bind_eq_ok hs2
                by_cases hz : i3' = 0#u64
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hs2; cases Result.ok_injective hs2
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hs2
                  obtain ⟨val, hval, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨v1, hpush, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i4', hi4', hs2⟩ := bind_eq_ok hs2
                  cases Sum.inl.inj (Result.ok_injective hs2)
                  have hrelVal : rel.val = index.val - offset1.val := by
                    simp only [lift] at hrel; rw [← Result.ok_injective hrel]
                    exact uscalar_wrapping_sub_val index offset1 hoff1Le
                  have hrelLt64 : rel.val < 64 := by have : ¬ (64 ≤ rel.val) := hge; omega
                  have hbitVal : bit.val = 2 ^ rel.val := by
                    simp only [lift] at hbit; rw [← Result.ok_injective hbit]
                    exact u64_shift_one_val hrelLt64
                  have htb : node1.presence.val.testBit rel.val = true := by
                    have hne : (node1.presence &&& bit).val ≠ 0 := by
                      intro h0; exact hz (UScalar.eq_of_val_eq (by
                        simp only [lift] at hi3'; rw [← Result.ok_injective hi3']; exact h0))
                    by_contra hnt
                    have hf : node1.presence.val.testBit rel.val = false := Bool.eq_false_iff.mpr hnt
                    apply hne
                    apply Nat.eq_of_testBit_eq; intro k
                    rw [UScalar.val_and, Nat.testBit_and, hbitVal, Nat.testBit_two_pow, Nat.zero_testBit]
                    by_cases hk : rel.val = k
                    · subst hk; simp [hf]
                    · simp [hk]
                  have hfv : frameValue (EngineRd en).s (Rd.EnvCore.ofNode node1).region rel.val = some val := by
                    by_cases hpeq : node1.presence = bit
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at hval
                      cases Result.ok_injective hval
                      unfold frameValue
                      simp [Rd.EnvCore.ofNode, Rd.EnvCore.region, hpeq, hbitVal]
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at hval
                      obtain ⟨bm1, hbm1, hval⟩ := bind_eq_ok hval
                      obtain ⟨below, hbelow, hval⟩ := bind_eq_ok hval
                      obtain ⟨i5, hi5, hval⟩ := bind_eq_ok hval
                      obtain ⟨i6, hi6, hval⟩ := bind_eq_ok hval
                      obtain ⟨i7, hi7, hval⟩ := bind_eq_ok hval
                      obtain ⟨i8, hi8, hval⟩ := bind_eq_ok hval
                      have hfvGet := vec_index_usize_eq_ke hval
                      have hnotPt : ¬ (node1.presence.val = 2 ^ rel.val) := fun heq =>
                        hpeq (UScalar.eq_of_val_eq (by rw [heq, hbitVal]))
                      have hstartEq := env_node_sparse_frame_start_spec hi5 hfs1 hnotDense1
                      have hbelowEq : node1.presence &&& bm1 = below := by
                        simp only [lift] at hbelow; exact Result.ok_injective hbelow
                      have hi6Val : i6.val = bitsBelow node1.presence.val rel.val :=
                        u64_bit_below_count_ones hrelLt64 hbit hbm1 hbelowEq hi6
                      have hi7Val : i7.val = (frameWord node1.link).val + bitsBelow node1.presence.val rel.val := by
                        have hlt30 : (frameWord node1.link).val < 2 ^ 30 := by
                          have hfs1' : frameWord node1.link ≠ nbe.NONE := hfs1
                          have hnd1' : isDenseFrameWord (frameWord node1.link) = false := hnotDense1
                          unfold frameWord at hfs1' hnd1' ⊢
                          by_cases hlt : node1.link.val < 2 ^ 30
                          · rw [ite_eq_left hlt] at hfs1'; exact absurd rfl hfs1'
                          · rw [ite_eq_right hlt] at hnd1' ⊢
                            by_cases hd : (node1.link &&& DENSE_FRAME_MASK) ≠ 0#u32
                            · exfalso
                              rw [ite_eq_left hd] at hnd1'
                              unfold isDenseFrameWord at hnd1'
                              have h1 : ((DENSE_FRAME_MASK ||| (node1.link &&& 0x3fffffff#u32)) &&& DENSE_FRAME_MASK) ≠ 0#u32 := by
                                intro h0; have hv := congrArg UScalar.val h0
                                have hb : (((DENSE_FRAME_MASK ||| (node1.link &&& 0x3fffffff#u32)) &&& DENSE_FRAME_MASK).val).testBit 31 = true := by
                                  rw [UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or]
                                  have : DENSE_FRAME_MASK.val.testBit 31 = true := by unfold DENSE_FRAME_MASK; decide
                                  simp [this]
                                rw [hv] at hb; simp at hb
                              have h2 : (DENSE_FRAME_MASK ||| (node1.link &&& 0x3fffffff#u32)) ≠ nbe.NONE := by
                                intro h0; have hv := congrArg UScalar.val h0
                                have hb : ((DENSE_FRAME_MASK ||| (node1.link &&& 0x3fffffff#u32)).val).testBit 30 = false := by
                                  rw [UScalar.val_or, UScalar.val_and, Nat.testBit_or, Nat.testBit_and]
                                  have h1' : DENSE_FRAME_MASK.val.testBit 30 = false := by unfold DENSE_FRAME_MASK; decide
                                  have h2' : (0x3fffffff#u32).val.testBit 30 = false := by decide
                                  rw [h1', h2']; simp
                                rw [hv] at hb; have h3' : nbe.NONE.val.testBit 30 = true := by unfold nbe.NONE; decide
                                rw [h3'] at hb; cases hb
                              simp [bne_iff_ne, h1, h2] at hnd1'
                            · rw [ite_eq_right hd]
                              have hle : (node1.link &&& 0x3fffffff#u32).val ≤ (0x3fffffff#u32).val := by
                                rw [UScalar.val_and]; exact Nat.and_le_right
                              have : (0x3fffffff#u32).val < 2 ^ 30 := by decide
                              omega
                        have hpopLe : bitsBelow node1.presence.val rel.val ≤ 64 := by
                          unfold bitsBelow
                          have := List.length_filter_le (fun j => node1.presence.val.testBit j) (List.range rel.val)
                          rw [List.length_range] at this; omega
                        have hsum := u32_add_val_ke hi7 (by rw [hstartEq, hi6Val]; omega)
                        rwa [hstartEq, hi6Val] at hsum
                      have hi8Val : i8.val = i7.val := by
                        simp only [lift] at hi8; rw [← Result.ok_injective hi8]; exact cast_u32_usize_val i7
                      unfold frameValue
                      simp only [Rd.EnvCore.ofNode, Rd.EnvCore.region, hnotPt, ↓reduceIte]
                      rwa [hi8Val, hi7Val] at hfvGet
                  have hc := hlift1 rel.val val (.frame hcur1At hfs1 hnotDense1 hrelLt64 (by change rel.val < node1.len.val; omega) htb hfv)
                  exact ⟨rfl, usize_succ_val_ke hi4' hi1Lt vars.slice.property, val,
                    vec_push_val_ke hpush, by rwa [show offset1.val + rel.val = index.val by omega] at hc⟩
        obtain ⟨hnd1Eq, hi3Val, val, hpushVal, hcellIdx⟩ := hstepVal
        subst node1'
        have hmap1 : values1.val.map Prod.fst = vars.val.take i3.val := by
          rw [hpushVal, List.map_append, hmapFst, List.map_singleton, hi3Val,
            List.take_add_one, List.getElem?_eq_getElem hi1Lt, hidxEq]; simp
        have hcells1 : ∀ p ∈ values1.val, EnvHasCell (EngineRd en) env1 p.1.val p.2 := by
          intro p hp
          rw [hpushVal, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hcells p hp
          · exact hcellIdx
        have hoff1LeV : ∀ (k : Nat) (hk : k < vars.val.length), i3.val ≤ k → offset1.val ≤ (vars.val[k]'hk).val := by
          intro k hk hik
          have := pairwise_lt_get hvarsSorted (by omega : i1.val < k) hi1Lt hk
          rw [hidxEq] at this; omega
        exact ih values1 values' i3 offset1 cur1 node1 en' err (by omega) hcur1Get (hoff1Sum.trans hoffSum)
          hoff1LeV hlift1 hmap1 hcells1 h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hs1; cases Result.ok_injective hs1

private theorem joinList_refines_of_all {o : LocalOrigin} {os : List LocalOrigin}
    (h : ∀ x ∈ os, UsableBy o x) : UsableBy o (LocalOrigin.joinList os) :=
  origin_joinList_refines h

/-- Cache the final key only in the absence of a frame. -/
private theorem finish_sparse_key {W G Δ} {en out : nbe.Engine} {env1 keyEnv : nbe.EnvId}
    {e : U32} {cacheKey : U64} {σ σ' : CEnv} {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en) (pack : cacheKey.val = env1.val * 2 ^ 32 + e.val)
    (source : EnvRep (EngineRd en) env1 σ) (target : EnvRep (EngineRd en) keyEnv σ')
    (agree : Agree W e σ' σ) (restricts : σ'.Restricts σ)
    (origin : UsableBy (G.handles.env env1) (G.handles.env keyEnv))
    (h : (do
      let active ← nbe.region.Engine.in_region en
      if active then ok (core.result.Result.Ok keyEnv, en)
      else
        let t ← table.Table.insert nbe.EnvId.Insts.CoreMarkerCopy nbe.EnvId.Insts.CoreDefaultDefault
          en.s.sparse_keys cacheKey keyEnv
        ok (core.result.Result.Ok keyEnv, { en with s := { en.s with sparse_keys := t } })) = ok (r, out)) :
    r = .Ok keyEnv ∧ EnginePost W G Δ en out G := by
  obtain ⟨_, mode, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
    exact ⟨rfl, .refl hinv⟩
  · obtain ⟨_, insert, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, inv_insert_sparse_key hinv (Region.idle mode (by assumption)) pack source target agree restricts origin insert⟩

private theorem sparse_pruned_entry {W G Δ} {en out : nbe.Engine} {env1 canonical : nbe.EnvId}
    {subst : U32} {values : alloc.vec.Vec (U32 × nbe.V)} {σ : CEnv}
    (hinv : Inv W G Δ en)
    (rep : EnvRep (EngineRd en) env1 σ) (sub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (allow : (G.handles.env env1).Allows Δ)
    (sorted : values.val.Pairwise (fun a b => a.1.val < b.1.val))
    (cells : ∀ p ∈ values.val, EnvHasCell (EngineRd en) env1 p.1.val p.2)
    (h : nbe.Engine.prune_sparse en env1 values.deref = ok (canonical, out)) :
    ∃ G', EnginePost W G Δ en out G' ∧ SparseEntry G' (EngineRd out) subst values canonical := by
  obtain ⟨G', σ', post, read, substEq, _, each, onlyCells, origin, _⟩ :=
    prune_sparse_spec hinv rep allow (by rw [vec_deref_val_ke]; exact sorted)
      (by rw [vec_deref_val_ke]; exact cells) h
  rw [vec_deref_val_ke] at each onlyCells origin
  refine ⟨G', post, _, σ', post.ext.substOpt sub, read, substEq, each, onlyCells, ?_⟩
  have eq : values.val.map (fun p => G'.handles.val p.2) = values.val.map (fun p => G.handles.val p.2) := by
    apply List.map_congr_left
    intro p mem
    obtain ⟨a, _, ha⟩ := (cells p mem).reads rep
    exact post.ghost.valOrigin ha
  rw [eq]; exact origin

theorem sparse_key_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.sparse_key en env1 e = ok (r, en')) :
    FastKeyOk W G Δ en env1 e σ r en' := by
  unfold nbe.Engine.sparse_key at h
  obtain ⟨cache_key, hpack, h⟩ := bind_eq_ok h
  have hpackVal : cache_key.val = env1.val * 2 ^ 32 + e.val := pack_val hpack
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some key =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have htab : TableHas en.s.sparse_keys cache_key key := table_get_has' ho
    obtain ⟨env0, e0, σ0, σ', hk0, hrep0, hrepK, hag0, hres0, hu0⟩ :=
      hinv.cache.keyEnv.sparseKeys cache_key key htab
    have hltE : e.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using e.hBounds
    have hltE0 : e0.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using e0.hBounds
    have henvEq : env0 = env1 := UScalar.eq_of_val_eq (by omega)
    have heEq : e0 = e := UScalar.eq_of_val_eq (by omega)
    subst henvEq; subst heEq
    have hσEq : σ0 = σ := Reads.functional hrep0 hrep
    subst hσEq
    exact ⟨G, EnginePost.refl hinv, σ', hrepK, hag0, hres0,
      fun k hbk => CEnv.Below.of_restricts hres0 hbk, hu0⟩
  | none =>
    obtain ⟨self1, hexact, h⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨vars, hexp, h⟩ := bind_eq_ok h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    obtain ⟨hp1, h1envs, _, _, _, _, _, _⟩ := exact_vars_spec hinv hexact
    have ho1Some := option_expect_eq hexp
    rw [ho1Some] at ho1
    obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem borrow_spec_u32 ho1
    have hkEq : k0 = e := hk0
    rw [hkEq] at hmem
    have hvarsEntry : ExactVarsEntry W e vars := hp1.inv.cache.keyEnv.exactVars e vars hmem
    have hrep1 : EnvRep (EngineRd self1) env1 σ := hrep.mono hp1.ext
    by_cases hsbLe : sb <= 64#u16
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsbLe)] at h
      obtain ⟨mask, hmask, h⟩ := bind_eq_ok h
      obtain ⟨⟨r0, self2⟩, hmk, h⟩ := bind_eq_ok h
      have hvars64 : ∀ u ∈ vars.val, u.val < 64 := fun u hu =>
        hp1.inv.world.packedShortBoundLe vw e pn sb hvw hpn hsb hsbLe _ ((hvarsEntry.2 u.val).mp ⟨u, hu, rfl⟩)
      have hmaskBit : ∀ b, mask.val.testBit b = true ↔ ∃ u ∈ vars.val, u.val = b := by
        intro b
        have h1 := sparse_key_loop0_spec hvars64 0#u64 mask 0#usize (Nat.zero_le _) hmask b
        simp only [show (0#u64).val = 0 by rfl, Nat.zero_testBit, Bool.false_eq_true, false_or,
          show (0#usize).val = 0 by rfl, Nat.zero_le, true_and] at h1
        rw [h1]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨vars.val[k]'hk, List.getElem_mem hk, rfl⟩
        · rintro ⟨u, hu, rfl⟩; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu; exact ⟨k, hk, rfl⟩
      have hpruned := masked_key_spec hp1.inv hrep1 hallow hmk
      obtain ⟨G2, hp2, hmkPost⟩ := hpruned
      cases r0 with
      | Err f =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp1.trans hp2, hmkPost⟩
      | Ok val =>
        obtain ⟨σ', hrepV, hsubOpt, hresV, hagreeM, huV⟩ := hmkPost
        have hagV : Agree W e σ' σ := by
          refine ⟨by simp [CEnv.subst, hsubOpt], fun i hna => ?_⟩
          have hi64 : i < 64 := hp1.inv.world.packedShortBoundLe vw e pn sb hvw hpn hsb hsbLe i hna
          have hbit : mask.val.testBit i = true := (hmaskBit i).mpr ((hvarsEntry.2 i).mpr hna)
          exact hagreeM i hi64 hbit
        obtain ⟨rfl, hp3⟩ := finish_sparse_key hp2.inv hpackVal (hrep1.mono hp2.ext) hrepV hagV hresV
          (by rw [hp2.ghost.envOrigin hrep1]; exact huV) h
        exact ⟨G2, (hp1.trans hp2).trans hp3, σ', hrepV.mono hp3.ext, hagV, hresV,
          fun k hbk => CEnv.Below.of_restricts hresV hbk, huV⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsbLe)] at h
      obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inr p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases bEmp with
        | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨i2, _, hs⟩ := bind_eq_ok hs
          obtain ⟨i3, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨enNd, _, hs⟩ := bind_eq_ok hs
          by_cases hge : i3 >= enNd.len
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)] at hs
            obtain ⟨⟨f, self2⟩, hfs, hs⟩ := bind_eq_ok hs
            have hpEq := Sum.inr.inj (Result.ok_injective hs)
            rw [← hpEq]
            exact ⟨G, hp1.trans (EnginePost.of_fail_str hp1.inv hfs), FailureIn.of_plain (fail_str_plain hfs)⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hs; cases Result.ok_injective hs
      | inl _ =>
        obtain ⟨_, hlift, h⟩ := bind_eq_ok h
        cases Result.ok_injective hlift
        obtain ⟨enNd, henNd, h⟩ := bind_eq_ok h
        obtain ⟨_, hlift2, h⟩ := bind_eq_ok h
        cases Result.ok_injective hlift2
        have henNdGet := vec_index_usize_eq_ke henNd
        rw [cast_u32_usize_val] at henNdGet
        have hvarsLt : ∀ u ∈ vars.val, u.val < enNd.len.val := by
          intro u hu
          have hneEmp : bEmp = false := by
            unfold alloc.vec.Vec.is_empty at hbEmp
            have h0 := (Result.ok_injective hbEmp).symm
            rw [h0]; simp [List.ne_nil_of_mem hu]
          rw [hneEmp] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨i2, hi2, hs⟩ := bind_eq_ok hs
          obtain ⟨i3, hi3, hs⟩ := bind_eq_ok hs
          obtain ⟨_, hlift3, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hlift3
          obtain ⟨enNd', henNd', hs⟩ := bind_eq_ok hs
          have henNd'Eq : enNd' = enNd := by
            have h4 := vec_index_usize_eq_ke henNd'
            rw [cast_u32_usize_val, henNdGet] at h4; exact Option.some.inj h4.symm
          rw [henNd'Eq] at hs
          have hltLast : i3.val < enNd.len.val := by
            by_contra hge
            have hge' : i3 >= enNd.len := Nat.le_of_not_lt hge
            rw [ite_eq_left_of_eq_true _ _ (eq_true hge')] at hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
          have hi2Val : i2.val = vars.val.length - 1 := usize_pred_val_ke hi2 (List.length_pos_of_mem hu)
          have hi3Get := vec_index_usize_eq_ke hi3
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
          have hlastLt : vars.val.length - 1 < vars.val.length := by omega
          have hi3Eq : vars.val[vars.val.length - 1]'hlastLt = i3 := by
            rw [hi2Val, List.getElem?_eq_getElem hlastLt] at hi3Get; exact Option.some.inj hi3Get
          by_cases heq : k = vars.val.length - 1
          · subst heq; rw [hi3Eq]; exact hltLast
          · have := pairwise_lt_get hvarsEntry.1 (by omega : k < vars.val.length - 1) hk hlastLt
            rw [hi3Eq] at this; omega
        by_cases hlenEq : alloc.vec.Vec.len vars = UScalar.cast .Usize enNd.len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlenEq)] at h
          obtain ⟨⟨r0, self2⟩, hcomp, h⟩ := bind_eq_ok h
          obtain ⟨hp2, hcompErr⟩ := complete_env_spec hp1.inv hcomp
          cases r0 with
          | Err f =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hp1.trans hp2, hcompErr f rfl⟩
          | Ok _ =>
            have hagR : Agree W e σ σ := ⟨rfl, fun _ _ => rfl⟩
            have hresR : σ.Restricts σ := ⟨rfl, fun _ _ hc => hc⟩
            obtain ⟨rfl, hp3⟩ := finish_sparse_key hp2.inv hpackVal (hrep1.mono hp2.ext) (hrep1.mono hp2.ext)
              hagR hresR (.refl _) h
            exact ⟨G, (hp1.trans hp2).trans hp3, σ, (hrep1.mono hp2.ext).mono hp3.ext, hagR, hresR,
              fun _ hb => hb, .refl _⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlenEq)] at h
          obtain ⟨_, hlift5, h⟩ := bind_eq_ok h
          cases Result.ok_injective hlift5
          obtain ⟨node0, hnode0, h⟩ := bind_eq_ok h
          obtain ⟨⟨e1', values1, lookup_err⟩, hloop1, h⟩ := bind_eq_ok h
          have hnode0Get := vec_index_usize_eq_ke hnode0
          rw [cast_u32_usize_val, henNdGet] at hnode0Get
          have hnode0Eq : node0 = enNd := (Option.some.inj hnode0Get).symm
          subst node0
          have hwcEmpty : (alloc.vec.Vec.with_capacity (U32 × nbe.V) vars.len).val = [] := by
            simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
          obtain ⟨he1'Eq, hloopOk⟩ := sparse_key_loop1_spec hp1.inv.envsRead hp1.inv.cache.keyEnv.sparseFrameParent
            hvarsEntry.1 hvarsLt (alloc.vec.Vec.with_capacity (U32 × nbe.V) vars.len) values1
            0#usize 0#u32 env1 enNd e1' lookup_err (Nat.zero_le _) henNdGet (by simp)
            (fun _ _ _ => Nat.zero_le _) (fun j v hc => by simpa using hc)
            (by simp [hwcEmpty]) (fun p hp => by rw [hwcEmpty] at hp; cases hp) hloop1
          subst e1'
          cases lookup_err with
          | some err =>
            obtain ⟨⟨f, self2⟩, hfl, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, hp1.trans (EnginePost.of_fail_lookup hp1.inv hfl), FailureIn.of_plain (fail_lookup_plain hfl)⟩
          | none =>
            obtain ⟨hmapV, hcellsV⟩ := hloopOk rfl
            obtain ⟨_, hlift6, h⟩ := bind_eq_ok h
            cases Result.ok_injective hlift6
            obtain ⟨en1Nd, hen1Nd, h⟩ := bind_eq_ok h
            have hen1NdEq : en1Nd = enNd := by
              have h4 := vec_index_usize_eq_ke hen1Nd
              rw [cast_u32_usize_val, henNdGet] at h4; exact Option.some.inj h4.symm
            subst en1Nd
            obtain ⟨active, mode, h⟩ := bind_eq_ok h
            have hsub0 : (EngineRd self1).SubstOptReads enNd.subst σ.substOpt := by
              obtain ⟨nd0, hnd0, hsub0, _⟩ := hrep1.nodeOpt
              have h1 : (EngineRd self1).envAt env1 = some (Rd.EnvCore.ofNode enNd) := by simp [Rd.envAt, henNdGet]
              rw [h1] at hnd0; cases hnd0; exact hsub0
            have horigAll : UsableBy (G.handles.env env1)
                (LocalOrigin.joinList (values1.val.map (fun p => G.handles.val p.2))) := by
              apply joinList_refines_of_all
              intro o ho
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
              exact hp1.inv.envOrigin env1 σ p.1.val p.2 hrep1 (hcellsV p hp)
            have hsortedV : values1.val.Pairwise (fun a b => a.1.val < b.1.val) := by
              have h1 : (values1.val.map Prod.fst).Pairwise (fun a b => a.val < b.val) := hmapV ▸ hvarsEntry.1
              exact (List.pairwise_map (f := Prod.fst)).mp h1
            obtain ⟨⟨mid, canonical⟩, choose, h⟩ := bind_eq_ok h
            have selected : ∃ G', EnginePost W G Δ self1 mid G' ∧
                SparseEntry G' (EngineRd mid) enNd.subst values1 canonical := by
              split at choose
              · obtain ⟨opt, get, choose⟩ := bind_eq_ok choose
                obtain ⟨found, copy, choose⟩ := bind_eq_ok choose
                obtain ⟨⟨region, found1⟩, search, choose⟩ := bind_eq_ok choose
                have result : region = self1.region ∧
                    ∀ x, found1 = some x → SparseEntry G (EngineRd self1) enNd.subst values1 x := by
                  cases opt with
                  | some x =>
                    cases Result.ok_injective copy
                    cases Result.ok_injective search
                    obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_sparse_env_key⟩ get
                    have key : k = (enNd.subst, values1) := eq
                    rw [key] at mem
                    exact ⟨rfl, fun _ h => by cases h; exact hp1.inv.cache.keyEnv.sparseEnvs _ _ _ mem⟩
                  | none =>
                    cases Result.ok_injective copy
                    cases mode : self1.region with
                    | none =>
                      rw [mode] at search
                      cases Result.ok_injective search
                      exact ⟨rfl, fun _ h => by cases h⟩
                    | some f =>
                      rw [mode] at search
                      obtain ⟨hit, lookup, search⟩ := bind_eq_ok search
                      cases hit with
                      | none =>
                        simp only [bind_ok] at search
                        cases Result.ok_injective search
                        exact ⟨rfl, fun _ h => by cases h⟩
                      | some x =>
                        simp only [bind_ok] at search
                        cases Result.ok_injective search
                        obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_sparse_env_key⟩ lookup
                        have key : k = (enNd.subst, values1) := eq
                        rw [key] at mem
                        exact ⟨rfl, fun _ h => by cases h; exact (hp1.inv.intern f mode).sparseEnvs _ _ _ mem⟩
                obtain ⟨rfl, hit⟩ := result
                cases found1 with
                | some x =>
                  cases Result.ok_injective choose
                  exact ⟨G, .refl hp1.inv, hit _ rfl⟩
                | none =>
                  obtain ⟨⟨c, next⟩, pruned, choose⟩ := bind_eq_ok choose
                  obtain ⟨G', post, entry⟩ := sparse_pruned_entry hp1.inv hrep1 hsub0 hallow hsortedV hcellsV pruned
                  obtain ⟨r, put, choose⟩ := bind_eq_ok choose
                  cases Result.ok_injective choose
                  have extra : EnginePost W G' Δ next { next with region := r } G' := by
                    cases mode : next.region with
                    | none =>
                      rw [mode] at put
                      cases Result.ok_injective put
                      rw [← mode]
                      exact .refl post.inv
                    | some f =>
                      rw [mode] at put
                      obtain ⟨⟨_, hm⟩, insert, put⟩ := bind_eq_ok put
                      cases Result.ok_injective put
                      apply post.inv.of_scratch (by rw [mode]; exact ⟨_, rfl, trivial⟩)
                      intro g hg
                      cases hg
                      have valid := post.inv.intern f mode
                      refine { valid with ready := { (valid).ready with }, sparseEnvs := ?_ }
                      intro s vs c mem
                      rcases hashmap_insert_entries_mem eq_spec_sparse_env_key insert (s, vs) c mem with
                        ⟨key, rfl⟩ | keep
                      · cases key; exact entry
                      · exact valid.sparseEnvs _ _ _ keep
                  exact ⟨G', post.trans extra, entry.mono extra.ext extra.ghost⟩
              · obtain ⟨opt, get, choose⟩ := bind_eq_ok choose
                cases opt with
                | some x =>
                  cases Result.ok_injective choose
                  obtain ⟨k, eq, mem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_sparse_env_key⟩ get
                  have key : k = (enNd.subst, values1) := eq
                  rw [key] at mem
                  exact ⟨G, .refl hp1.inv, hp1.inv.cache.keyEnv.sparseEnvs _ _ _ mem⟩
                | none =>
                  obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                  obtain ⟨_, _, choose⟩ := bind_eq_ok choose
                  obtain ⟨bytes, _, choose⟩ := bind_eq_ok choose
                  obtain ⟨⟨c, next⟩, pruned, choose⟩ := bind_eq_ok choose
                  obtain ⟨⟨_, hm⟩, insert, choose⟩ := bind_eq_ok choose
                  cases Result.ok_injective choose
                  have charged := inv_set_sparse_bytes (sb := bytes) hp1.inv
                  obtain ⟨G', post, entry⟩ := sparse_pruned_entry charged.inv (hrep1.mono charged.ext)
                    (charged.ext.substOpt hsub0) hallow hsortedV
                    (fun p mem => (hcellsV p mem).mono charged.ext) pruned
                  have keep := entry
                  obtain ⟨_, _, sub, rep, eq, cells, allCells, origin⟩ := entry
                  have extra := inv_insert_sparse_env post.inv
                    ((charged.trans post).effect.idle (Region.idle mode (by assumption))) sub rep eq cells allCells origin insert
                  exact ⟨G', (charged.trans post).trans extra, keep.mono extra.ext extra.ghost⟩
            obtain ⟨G2, hp2, entry⟩ := selected
            obtain ⟨fo, σ', hsubC, hrepC, hsubEq, hcellsC, honlyC, huC⟩ := entry
            have hfoEq : fo = σ.substOpt := Rd.SubstOptReads.functional hsubC (hp2.ext.substOpt hsub0)
            have hagC : Agree W e σ' σ := by
              refine ⟨by simp [CEnv.subst, hsubEq, hfoEq], fun i hna => ?_⟩
              obtain ⟨u, hu, rfl⟩ := (hvarsEntry.2 i).mpr hna
              have huMem : u ∈ values1.val.map Prod.fst := hmapV.symm ▸ hu
              obtain ⟨p, hp, hp1Eq⟩ := List.mem_map.mp huMem
              obtain ⟨a1, ha1, hσ'c⟩ := hcellsC p hp
              obtain ⟨a2, hσc, ha2⟩ := (hcellsV p hp).reads hrep1
              have haEq : a1 = a2 := Reads.functional ha1 (ha2.mono hp2.ext)
              rw [← hp1Eq, hσ'c, hσc, haEq]
            have hresC : σ'.Restricts σ := by
              refine ⟨hsubEq.trans hfoEq, fun i a hc => ?_⟩
              obtain ⟨p, hp, hp1Eq, ha⟩ := honlyC i a hc
              obtain ⟨b, hσc, hb⟩ := (hcellsV p hp).reads hrep1
              have hab : a = b := Reads.functional ha (hb.mono hp2.ext)
              rw [← hp1Eq, hσc, hab]
            have huAll : UsableBy (G.handles.env env1) (G2.handles.env canonical) := by
              have origins : values1.val.map (fun p => G2.handles.val p.2) =
                  values1.val.map (fun p => G.handles.val p.2) := by
                apply List.map_congr_left
                intro p mem
                obtain ⟨a, _, ha⟩ := (hcellsV p mem).reads hrep1
                exact hp2.ghost.valOrigin ha
              rw [origins] at huC
              exact huC.trans horigAll
            obtain ⟨rfl, hp3⟩ := finish_sparse_key hp2.inv hpackVal (hrep1.mono hp2.ext)
              hrepC hagC hresC (by rw [hp2.ghost.envOrigin hrep1]; exact huAll) h
            exact ⟨G2, (hp1.trans hp2).trans hp3, σ', hrepC.mono hp3.ext, hagC, hresC,
              fun k hbk => CEnv.Below.of_restricts hresC hbk, huAll⟩

theorem fast_key_env_slow_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.fast_key_env_slow en env1 e = ok (r, en')) :
    FastKeyOk W G Δ en env1 e σ r en' := by
  unfold nbe.Engine.fast_key_env_slow at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨mask, hmask, h⟩ := bind_eq_ok h
  by_cases hneAll : ((mask != scope_backend.ALL_VARIABLES) = true)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hneAll)] at h
    have hne : mask ≠ scope_backend.ALL_VARIABLES := bne_iff_ne.mp hneAll
    have hpm := hinv.world.packedMask vw e p mask hvw hp hmask hne
    obtain ⟨G', hp', hmk⟩ := masked_key_spec hinv hrep hallow h
    cases r with
    | Err f => exact ⟨G', hp', hmk⟩
    | Ok keyEnv =>
      obtain ⟨σ', hrepK, hsubOpt, hresK, hagM, huK⟩ := hmk
      have hag : Agree W e σ' σ := by
        refine ⟨by simp [CEnv.subst, hsubOpt], fun i hna => ?_⟩
        obtain ⟨hi64, htb⟩ := (hpm i).mpr hna
        exact hagM i hi64 htb
      exact ⟨G', hp', σ', hrepK, hag, hresK, fun k hbk => CEnv.Below.of_restricts hresK hbk, huK⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hneAll)] at h
    obtain ⟨loose, _, h⟩ := bind_eq_ok h
    obtain ⟨_, hlift, h⟩ := bind_eq_ok h
    cases Result.ok_injective hlift
    obtain ⟨node, _, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    by_cases hgt : loose > i1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)] at h
      obtain ⟨⟨f, self1⟩, hfs, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨complete, _, h⟩ := bind_eq_ok h
      cases complete with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact sparse_key_spec hinv hrep hallow h
      | true =>
        simp only [↓reduceIte] at h
        by_cases hle128 : node.len <= 128#u32
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hle128)] at h
          obtain ⟨pk, _, h⟩ := bind_eq_ok h
          obtain ⟨b1, _, h⟩ := bind_eq_ok h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            exact sparse_key_spec hinv hrep hallow h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, EnginePost.refl hinv, σ, hrep, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ hc => hc⟩,
              fun _ hb => hb, .refl _⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hle128)] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, σ, hrep, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ hc => hc⟩,
            fun _ hb => hb, .refl _⟩

theorem fast_key_env_inline_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {m : scope_backend.PackedMeta} {σ : CEnv}
    {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hpat : PackedAt en e p)
    (hm : scope_backend.PackedNode.meta p = ok m)
    (h : nbe.Engine.fast_key_env_inline en env1 e m = ok (r, en')) :
    FastKeyOk W G Δ en env1 e σ r en' := by
  have hmEq : m = { u := p.u, flags := p.flags, rng := p.rng } := by
    unfold scope_backend.PackedNode.meta at hm; exact (Result.ok_injective hm).symm
  unfold nbe.Engine.fast_key_env_inline at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  have hsbEq : sb = p.rng := by
    unfold scope_backend.PackedMeta.short_bound at hsb
    rw [hmEq] at hsb; exact (Result.ok_injective hsb).symm
  by_cases hsb0 : sb = 0#u16
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsb0)] at h
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨root, hroot, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw hrep hroot
    obtain ⟨vw0, hvw0, hpAt0⟩ := hpat
    have hvwEq : vw0 = vw := Result.ok_injective (hvw0.symm.trans hvw)
    subst hvwEq
    have hclosed := hinv.world.packedShortBoundZero vw0 e p hvw hpAt0 (by
      unfold scope_backend.PackedNode.short_bound; rw [← hsbEq, hsb0])
    have hag : Agree W e (.mk σ.substOpt []) σ := ⟨rfl, fun i hna => absurd (hclosed i) hna⟩
    have hres : (CEnv.mk σ.substOpt []).Restricts σ :=
      ⟨rfl, fun i a hc => by simp [CEnv.cell, CEnv.cells] at hc⟩
    exact ⟨G, EnginePost.refl hinv, .mk σ.substOpt [], hrootRep, hag, hres,
      fun _ _ => CEnv.Below.root, by rw [hrootOrig]; exact fun _ _ => trivial⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsb0)] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none => exact fast_key_env_slow_spec hinv hrep hallow h
    | some mask32 =>
      obtain ⟨mask64, hcast, h⟩ := bind_eq_ok h
      have hmask64Eq : mask64 = core.convert.num.FromU64U32.from mask32 := by
        simp only [lift] at hcast; exact (Result.ok_injective hcast).symm
      obtain ⟨vw0, hvw0, hpAt0⟩ := hpat
      have him : scope_backend.PackedNode.inline_mask p = ok (some mask32) := by
        unfold scope_backend.PackedMeta.inline_mask at ho
        unfold scope_backend.PackedNode.inline_mask
        rwa [hmEq] at ho
      have hvm : nbe.View.mask vw0 e = ok mask64 := by
        unfold nbe.View.mask
        rw [hpAt0, bind_ok, him, bind_ok, hmask64Eq]
      have hneAll : mask64 ≠ scope_backend.ALL_VARIABLES := by
        intro heq
        have hv1 : mask64.val = mask32.val := by rw [hmask64Eq]; rfl
        have hv2 : mask32.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using mask32.hBounds
        have hv3 : scope_backend.ALL_VARIABLES.val = 2 ^ 64 - 1 := by unfold scope_backend.ALL_VARIABLES; decide
        have := congrArg UScalar.val heq; omega
      have hvmSpec := hinv.world.viewMask vw0 e mask64 hvw0 hvm hneAll
      obtain ⟨G', hp', hmk⟩ := masked_key_spec hinv hrep hallow h
      cases r with
      | Err f => exact ⟨G', hp', hmk⟩
      | Ok keyEnv =>
        obtain ⟨σ', hrepK, hsubOpt, hresK, hagM, huK⟩ := hmk
        have hag : Agree W e σ' σ := by
          refine ⟨by simp [CEnv.subst, hsubOpt], fun i hna => ?_⟩
          obtain ⟨hi64, htb⟩ := (hvmSpec i).mpr hna
          exact hagM i hi64 htb
        exact ⟨G', hp', σ', hrepK, hag, hresK, fun k hbk => CEnv.Below.of_restricts hresK hbk, huK⟩

/-! ### 7. `prune_pushed_spec` and `fast_key_env_spec` -/

private theorem pushArgs_substOpt (σ : CEnv) : ∀ (as_ : List CVal), (pushArgs σ as_).substOpt = σ.substOpt
  | [] => rfl
  | a :: as_ => by
    unfold pushArgs
    rw [List.foldl_cons]
    exact pushArgs_substOpt (σ.push a) as_

private theorem pushArgs_cell (σ : CEnv) : ∀ (as_ : List CVal) (idx : Nat),
    (pushArgs σ as_).cell idx =
      if h : idx < as_.length then some (as_[as_.length - 1 - idx]'(by omega))
      else σ.cell (idx - as_.length)
  | [], idx => by simp [pushArgs]
  | a :: as_, idx => by
    unfold pushArgs
    rw [List.foldl_cons]
    change (pushArgs (σ.push a) as_).cell idx = _
    rw [pushArgs_cell (σ.push a) as_ idx]
    by_cases h1 : idx < as_.length
    · have h2 : idx < (a :: as_).length := by simp; omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (a :: as_).length - 1 - idx = (as_.length - 1 - idx) + 1 := by simp; omega
      have hlen1 : (a :: as_).length - 1 = as_.length := by simp
      simp only [hlen1]
      have hsucc : as_.length - idx = (as_.length - 1 - idx) + 1 := by omega
      simp [hsucc]
    · by_cases h2 : idx = as_.length
      · subst h2
        have hlt : as_.length < (a :: as_).length := by simp
        simp only [lt_irrefl, ↓reduceDIte, hlt, Nat.sub_self, CEnv.push, CEnv.cell, CEnv.cells]
        have h0 : (a :: as_).length - 1 - as_.length = 0 := by simp
        simp
      · have hgt : ¬ (idx < (a :: as_).length) := by simp; omega
        simp only [h1, hgt, ↓reduceDIte]
        have hsub : idx - as_.length = (idx - (a :: as_).length) + 1 := by simp; omega
        rw [hsub]
        simp [CEnv.push, CEnv.cell, CEnv.cells]

private theorem collect_values_pushed_loop0_spec {pushed : Slice nbe.V}
    (hk64 : 64 ≤ pushed.val.length) :
    ∀ (out out' : Slice nbe.V) (count count' : Usize) (bits : U64),
      count.val + (maskIndices 64 bits.val).length ≤ out.val.length →
      out.val.length ≤ 64 →
      nbe.Engine.collect_values_pushed_loop0 pushed out (Slice.len pushed) count bits = ok (out', count') →
      out'.val.length = out.val.length ∧
      count'.val = count.val + (maskIndices 64 bits.val).length ∧
      (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
      (∀ (j : Nat) (hj : j < (maskIndices 64 bits.val).length),
        out'.val[count.val + j]? =
          pushed.val[pushed.val.length - 1 - (maskIndices 64 bits.val)[j]'hj]?) := by
  partial_induct nbe.Engine.collect_values_pushed_loop0
  intro rec ih out out' count count' bits hfit hout64 h
  dsimp only at h
  by_cases hb0 : bits = 0#u64
  · subst hb0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    exact ⟨rfl, by simp [hemp], fun _ _ => rfl, fun j hj => by simp [hemp] at hj⟩
  · have hmt : ((bits != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hb0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨tz, htz, h⟩ := bind_eq_ok h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨count1, hcnt1, h⟩ := bind_eq_ok h
    obtain ⟨bm1, hbm1, h⟩ := bind_eq_ok h
    obtain ⟨bits1, hbits1, h⟩ := bind_eq_ok h
    have hpos : 0 < bits.val := by
      by_contra h0; exact hb0 (UScalar.eq_of_val_eq (by change bits.val = 0; omega))
    have htzVal := u64_trailing_zeros_val htz
    have hbits1Eq : bits1 = bits &&& bm1 := by simp only [lift] at hbits1; exact (Result.ok_injective hbits1).symm
    subst hbits1Eq
    have hbits1Val : (bits &&& bm1).val = bits.val &&& (bits.val - 1) := by
      have h1u64 : (1#u64).val = 1 := by decide
      have hbm1Val : bm1.val = bits.val - 1 := by
        simp only [lift] at hbm1; rw [← Result.ok_injective hbm1]
        change (UScalar.wrapping_sub bits 1#u64).val = bits.val - 1
        rw [uscalar_wrapping_sub_val bits 1#u64 (by omega)]; omega
      rw [UScalar.val_and, hbm1Val]
    have hclear : maskIndices 64 bits.val = StdModel.trailingZeros 64 bits.val :: maskIndices 64 (bits &&& bm1).val := by
      rw [hbits1Val]
      exact maskIndices_clear (by simpa [UScalarTy.U64_numBits_eq] using bits.hBounds) hpos
    have htzLt64 : tz.val < 64 := by
      rw [htzVal]; have hmem : StdModel.trailingZeros 64 bits.val ∈ maskIndices 64 bits.val := by rw [hclear]; exact List.Mem.head _
      exact (maskIndices_mem.mp hmem).1
    have hidxVal : idx.val = tz.val := by simp only [lift] at hidx; rw [← Result.ok_injective hidx]; exact cast_u32_usize_val tz
    have h1us : (1#usize).val = 1 := by decide
    have h64us : (64#usize).val = 64 := by decide
    have hkGe64 : 64 ≤ pushed.val.length := by have : (64#usize).val ≤ (Slice.len pushed).val := hk64; rw [Slice.len_val] at this; omega
    have hi1Val : i1.val = pushed.val.length - 1 := by
      simp only [lift] at hi1; rw [← Result.ok_injective hi1]
      have hplen : (Slice.len pushed).val = pushed.val.length := Slice.len_val pushed
      change (UScalar.wrapping_sub (Slice.len pushed) 1#usize).val = _
      rw [uscalar_wrapping_sub_val (Slice.len pushed) 1#usize (by omega)]; omega
    have hi2Val : i2.val = pushed.val.length - 1 - tz.val := by
      simp only [lift] at hi2; rw [← Result.ok_injective hi2]
      change (UScalar.wrapping_sub i1 idx).val = _
      rw [uscalar_wrapping_sub_val i1 idx (by omega)]; omega
    have hvGet := slice_index_usize_eq_ke hv
    rw [hi2Val] at hvGet
    obtain ⟨hcntLt, hs1Eq⟩ := slice_update_spec_k hs1
    have hs1Len : s1.val.length = out.val.length := by rw [hs1Eq, List.length_set]
    have hcnt1Val : count1.val = count.val + 1 := usize_succ_val_ke hcnt1 hcntLt out.property
    have hfit1 : count1.val + (maskIndices 64 (bits &&& bm1).val).length ≤ s1.val.length := by
      rw [hclear] at hfit; simp only [List.length_cons] at hfit; rw [hs1Len, hcnt1Val]; omega
    obtain ⟨hlen', hcnt', hpre', htail'⟩ := ih s1 out' count1 count' (bits &&& bm1) hfit1 (by omega) h
    refine ⟨hlen'.trans hs1Len, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hcnt', hcnt1Val, hclear]; simp only [List.length_cons]; omega
    · rw [hpre' j (by omega), hs1Eq, List.getElem?_set_ne (by omega)]
    · cases j with
      | zero =>
        rw [Nat.add_zero, hpre' count.val (by omega), hs1Eq, List.getElem?_set_self hcntLt]
        have h0 : (maskIndices 64 bits.val)[0]'hj = tz.val := by
          have := congrArg (·[0]?) hclear
          rw [List.getElem?_eq_getElem hj] at this
          simpa [htzVal] using Option.some.inj this
        rw [h0, ← hvGet]
      | succ j' =>
        have hj' : j' < (maskIndices 64 (bits &&& bm1).val).length := by
          rw [hclear] at hj; simp only [List.length_cons] at hj; omega
        have h1 := htail' j' hj'
        rw [hcnt1Val, show count.val + 1 + j' = count.val + (j' + 1) by omega] at h1
        have hidxEq : (maskIndices 64 bits.val)[j' + 1]'hj = (maskIndices 64 (bits &&& bm1).val)[j']'hj' := by
          have := congrArg (·[j' + 1]?) hclear
          rw [List.getElem?_eq_getElem hj, List.getElem?_cons_succ, List.getElem?_eq_getElem hj'] at this
          exact Option.some.inj this
        rw [hidxEq]; exact h1

private theorem collect_values_pushed_loop1_spec {pushed : Slice nbe.V} :
    ∀ (out out' : Slice nbe.V) (count count' : Usize) (low : U64),
      (∀ i, low.val.testBit i = true → i < pushed.val.length) →
      count.val + (maskIndices 64 low.val).length ≤ out.val.length →
      out.val.length ≤ 64 →
      nbe.Engine.collect_values_pushed_loop1 pushed out (Slice.len pushed) count low = ok (out', count') →
      out'.val.length = out.val.length ∧
      count'.val = count.val + (maskIndices 64 low.val).length ∧
      (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
      (∀ (j : Nat) (hj : j < (maskIndices 64 low.val).length),
        out'.val[count.val + j]? =
          pushed.val[pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hj]?) := by
  partial_induct nbe.Engine.collect_values_pushed_loop1
  intro rec ih out out' count count' low hlowLt hfit hout64 h
  dsimp only at h
  by_cases hb0 : low = 0#u64
  · subst hb0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    exact ⟨rfl, by simp [hemp], fun _ _ => rfl, fun j hj => by simp [hemp] at hj⟩
  · have hmt : ((low != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hb0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨tz, htz, h⟩ := bind_eq_ok h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨count1, hcnt1, h⟩ := bind_eq_ok h
    obtain ⟨bm1, hbm1, h⟩ := bind_eq_ok h
    obtain ⟨low1, hlow1, h⟩ := bind_eq_ok h
    have hpos : 0 < low.val := by
      by_contra h0; exact hb0 (UScalar.eq_of_val_eq (by change low.val = 0; omega))
    have htzVal := u64_trailing_zeros_val htz
    have hlow1Eq : low1 = low &&& bm1 := by simp only [lift] at hlow1; exact (Result.ok_injective hlow1).symm
    subst hlow1Eq
    have hlow1Val : (low &&& bm1).val = low.val &&& (low.val - 1) := by
      have h1u64 : (1#u64).val = 1 := by decide
      have hbm1Val : bm1.val = low.val - 1 := by
        simp only [lift] at hbm1; rw [← Result.ok_injective hbm1]
        change (UScalar.wrapping_sub low 1#u64).val = low.val - 1
        rw [uscalar_wrapping_sub_val low 1#u64 (by omega)]; omega
      rw [UScalar.val_and, hbm1Val]
    have hclear : maskIndices 64 low.val = StdModel.trailingZeros 64 low.val :: maskIndices 64 (low &&& bm1).val := by
      rw [hlow1Val]
      exact maskIndices_clear (by simpa [UScalarTy.U64_numBits_eq] using low.hBounds) hpos
    have htzMem : tz.val ∈ maskIndices 64 low.val := by rw [hclear, htzVal]; exact List.Mem.head _
    have htzLtK : tz.val < pushed.val.length := hlowLt tz.val (maskIndices_mem.mp htzMem).2
    have hidxVal : idx.val = tz.val := by simp only [lift] at hidx; rw [← Result.ok_injective hidx]; exact cast_u32_usize_val tz
    have h1us : (1#usize).val = 1 := by decide
    have hi1Val : i1.val = pushed.val.length - 1 := by
      simp only [lift] at hi1; rw [← Result.ok_injective hi1]
      have hplen : (Slice.len pushed).val = pushed.val.length := Slice.len_val pushed
      change (UScalar.wrapping_sub (Slice.len pushed) 1#usize).val = _
      rw [uscalar_wrapping_sub_val (Slice.len pushed) 1#usize (by omega)]; omega
    have hi2Val : i2.val = pushed.val.length - 1 - tz.val := by
      simp only [lift] at hi2; rw [← Result.ok_injective hi2]
      change (UScalar.wrapping_sub i1 idx).val = _
      rw [uscalar_wrapping_sub_val i1 idx (by omega)]; omega
    have hvGet := slice_index_usize_eq_ke hv
    rw [hi2Val] at hvGet
    obtain ⟨hcntLt, hs1Eq⟩ := slice_update_spec_k hs1
    have hs1Len : s1.val.length = out.val.length := by rw [hs1Eq, List.length_set]
    have hcnt1Val : count1.val = count.val + 1 := usize_succ_val_ke hcnt1 hcntLt out.property
    have hfit1 : count1.val + (maskIndices 64 (low &&& bm1).val).length ≤ s1.val.length := by
      rw [hclear] at hfit; simp only [List.length_cons] at hfit; rw [hs1Len, hcnt1Val]; omega
    have hlow1Lt : ∀ i, (low &&& bm1).val.testBit i = true → i < pushed.val.length := by
      intro i hi; rw [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at hi; exact hlowLt i hi.1
    obtain ⟨hlen', hcnt', hpre', htail'⟩ := ih s1 out' count1 count' (low &&& bm1) hlow1Lt hfit1 (by omega) h
    refine ⟨hlen'.trans hs1Len, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hcnt', hcnt1Val, hclear]; simp only [List.length_cons]; omega
    · rw [hpre' j (by omega), hs1Eq, List.getElem?_set_ne (by omega)]
    · cases j with
      | zero =>
        rw [Nat.add_zero, hpre' count.val (by omega), hs1Eq, List.getElem?_set_self hcntLt]
        have h0 : (maskIndices 64 low.val)[0]'hj = tz.val := by
          have := congrArg (·[0]?) hclear
          rw [List.getElem?_eq_getElem hj] at this
          simpa [htzVal] using Option.some.inj this
        rw [h0, ← hvGet]
      | succ j' =>
        have hj' : j' < (maskIndices 64 (low &&& bm1).val).length := by
          rw [hclear] at hj; simp only [List.length_cons] at hj; omega
        have h1 := htail' j' hj'
        rw [hcnt1Val, show count.val + 1 + j' = count.val + (j' + 1) by omega] at h1
        have hidxEq : (maskIndices 64 low.val)[j' + 1]'hj = (maskIndices 64 (low &&& bm1).val)[j']'hj' := by
          have := congrArg (·[j' + 1]?) hclear
          rw [List.getElem?_eq_getElem hj, List.getElem?_cons_succ, List.getElem?_eq_getElem hj'] at this
          exact Option.some.inj this
        rw [hidxEq]; exact h1

private theorem maskIndices_split_at (m k : Nat) (hm64 : m < 2 ^ 64) (hk : k < 64) :
    maskIndices 64 m =
      maskIndices 64 (m &&& (2 ^ k - 1)) ++ (maskIndices 64 (m >>> k)).map (· + k) := by
  apply eq_of_pairwise_lt_iff (maskIndices_pairwise 64 m)
  · rw [List.pairwise_append]
    refine ⟨maskIndices_pairwise 64 _, List.pairwise_map.mpr (List.Pairwise.imp (by omega) (maskIndices_pairwise 64 _)),
      fun a ha b hb => ?_⟩
    rw [maskIndices_mem, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    omega
  · intro x
    rw [List.mem_append, maskIndices_mem, maskIndices_mem, List.mem_map]
    constructor
    · rintro ⟨hx64, htb⟩
      by_cases hxk : x < k
      · left; rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hx64, htb, hxk⟩
      · right; refine ⟨x - k, ?_, by omega⟩
        rw [maskIndices_mem, Nat.testBit_shiftRight, show k + (x - k) = x by omega]
        exact ⟨by omega, htb⟩
    · rintro (⟨hx64, htb⟩ | ⟨c, hc, rfl⟩)
      · rw [Nat.testBit_and, Bool.and_eq_true] at htb
        exact ⟨hx64, htb.1⟩
      · rw [maskIndices_mem, Nat.testBit_shiftRight] at hc
        obtain ⟨_, hc2⟩ := hc
        have hck : c + k < 64 := by
          by_contra hge
          have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm64 (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k + c)))
          rw [h0] at hc2; cases hc2
        exact ⟨hck, by rwa [Nat.add_comm] at hc2⟩

private theorem collect_values_pushed_spec {W G Δ} {en : nbe.Engine} {base : nbe.EnvId}
    {pushed out out' : Slice nbe.V} {m : U64} {count : Usize} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) base σ)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) pushed.val as_)
    (huBase : UsableBy o (G.handles.env base))
    (huPushed : ∀ u ∈ pushed.val, UsableBy o (G.handles.val u))
    (hout64 : out.val.length ≤ 64)
    (hfit : (maskIndices 64 m.val).length ≤ out.val.length)
    (h : nbe.Engine.collect_values_pushed en base pushed m out = ok (.Ok count, out')) :
    out'.val.length = out.val.length ∧
    count.val = (maskIndices 64 m.val).length ∧
    ∀ (j : Nat) (hj : j < (maskIndices 64 m.val).length),
      ∃ v a, out'.val[j]? = some v ∧
        (pushArgs σ as_).cell ((maskIndices 64 m.val)[j]'hj) = some a ∧
        ReadsVal (EngineRd en) v a ∧ UsableBy o (G.handles.val v) := by
  have hlenEq : pushed.val.length = as_.length := hargs.length_eq
  unfold nbe.Engine.collect_values_pushed at h
  by_cases hk64 : Slice.len pushed >= 64#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk64)] at h
    obtain ⟨⟨out1, cnt1⟩, hloop0, h⟩ := bind_eq_ok h
    have hOkEq := Result.ok_injective h
    have hcntEq : count = cnt1 := (core.result.Result.Ok.inj (congrArg Prod.fst hOkEq)).symm
    have houtEq : out' = out1 := (congrArg Prod.snd hOkEq).symm
    subst hcntEq; subst houtEq
    obtain ⟨hlen', hcnt', _, htail'⟩ := collect_values_pushed_loop0_spec hk64 out out' 0#usize count m
      (by simpa using hfit) hout64 hloop0
    refine ⟨hlen', by simpa using hcnt', fun j hj => ?_⟩
    have hidxLt64 : (maskIndices 64 m.val)[j]'hj < 64 := (maskIndices_mem.mp (List.getElem_mem hj)).1
    have hidxLtK : (maskIndices 64 m.val)[j]'hj < pushed.val.length := by have : 64 ≤ pushed.val.length := hk64; omega
    have hpIdx : pushed.val.length - 1 - (maskIndices 64 m.val)[j]'hj < pushed.val.length := by omega
    have hget := htail' j hj
    rw [show (0#usize).val + j = j by simp, List.getElem?_eq_getElem hpIdx] at hget
    let v := pushed.val[pushed.val.length - 1 - (maskIndices 64 m.val)[j]'hj]'hpIdx
    let a := as_[as_.length - 1 - (maskIndices 64 m.val)[j]'hj]'(by omega)
    refine ⟨v, a, hget, ?_, ?_, huPushed v (List.getElem_mem hpIdx)⟩
    · rw [pushArgs_cell]; simp [show (maskIndices 64 m.val)[j]'hj < as_.length by omega, a]
    · have := List.Forall₂.getElem hargs (pushed.val.length - 1 - (maskIndices 64 m.val)[j]'hj) hpIdx (by omega)
      simpa [v, a, hlenEq] using this
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk64)] at h
    have hkLt64 : pushed.val.length < 64 := by have : ¬ (64 ≤ pushed.val.length) := hk64; omega
    obtain ⟨shl1, hshl1, h⟩ := bind_eq_ok h
    obtain ⟨lowMask, hlm, h⟩ := bind_eq_ok h
    obtain ⟨low, hlow, h⟩ := bind_eq_ok h
    obtain ⟨⟨out1, cnt1⟩, hloop1, h⟩ := bind_eq_ok h
    obtain ⟨high, hhigh, h⟩ := bind_eq_ok h
    have hshlVal : shl1.val = 2 ^ pushed.val.length := by
      simp only [lift] at hshl1; rw [← Result.ok_injective hshl1]
      change ((1#u64).bv <<< ((Slice.len pushed).bv.toNat % 64)).toNat = 2 ^ pushed.val.length
      rw [BitVec.toNat_shiftLeft]
      have hkMod : (Slice.len pushed).bv.toNat % 64 = pushed.val.length := Nat.mod_eq_of_lt hkLt64
      rw [hkMod, show (1#u64).bv.toNat = 1 by rfl, Nat.shiftLeft_eq, Nat.one_mul,
        UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hkLt64)]
    have hlmVal : lowMask.val = 2 ^ pushed.val.length - 1 := by
      simp only [lift] at hlm; rw [← Result.ok_injective hlm]
      have h1u64 : (1#u64).val = 1 := by decide
      have := uscalar_wrapping_sub_val shl1 1#u64 (by rw [hshlVal, h1u64]; exact Nat.one_le_two_pow)
      rw [hshlVal, h1u64] at this; exact this
    have hlowVal : low.val = m.val &&& (2 ^ pushed.val.length - 1) := by
      simp only [lift] at hlow; rw [← Result.ok_injective hlow, UScalar.val_and, hlmVal]
    have hhighVal : high.val = m.val >>> pushed.val.length := by
      simp only [lift] at hhigh; rw [← Result.ok_injective hhigh]
      change (m.bv >>> ((Slice.len pushed).bv.toNat % 64)).toNat = m.val >>> pushed.val.length
      rw [BitVec.toNat_ushiftRight]
      have hkMod : (Slice.len pushed).bv.toNat % 64 = pushed.val.length := Nat.mod_eq_of_lt hkLt64
      rw [hkMod]; rfl
    have hsplit : maskIndices 64 m.val = maskIndices 64 low.val ++ (maskIndices 64 high.val).map (· + pushed.val.length) := by
      rw [hlowVal, hhighVal]
      exact maskIndices_split_at m.val pushed.val.length
        (by simpa [UScalarTy.U64_numBits_eq] using m.hBounds) hkLt64
    have hlowLt : ∀ i, low.val.testBit i = true → i < pushed.val.length := by
      intro i hi; rw [hlowVal, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.2
    have hfitLow : (maskIndices 64 low.val).length ≤ out.val.length := by
      have := congrArg List.length hsplit; simp at this; omega
    obtain ⟨hlen1, hcnt1, _, htail1⟩ := collect_values_pushed_loop1_spec out out1 0#usize cnt1 low
      hlowLt (by simpa using hfitLow) hout64 hloop1
    have hcnt1Val : cnt1.val = (maskIndices 64 low.val).length := by simpa using hcnt1
    by_cases hh0 : ((high != 0#u64) = true)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh0)] at h
      obtain ⟨_, hliftB, h⟩ := bind_eq_ok h
      cases Result.ok_injective hliftB
      obtain ⟨baseNode, hbn, h⟩ := bind_eq_ok h
      obtain ⟨lz, hlz, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      by_cases hgt : i3 > baseNode.len
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)] at h
        obtain ⟨hErr, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hErr
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
        obtain ⟨⟨s, back⟩, hidxMut, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, s1⟩, hcol, h⟩ := bind_eq_ok h
        cases r with
        | Err _ =>
          obtain ⟨hErr, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hErr
        | Ok val =>
          obtain ⟨cnt2, hcnt2, h⟩ := bind_eq_ok h
          have hOkEq := Result.ok_injective h
          have hcnt2Eq : count = cnt2 := (core.result.Result.Ok.inj (congrArg Prod.fst hOkEq)).symm
          have hout2Eq : out' = back s1 := (congrArg Prod.snd hOkEq).symm
          subst hcnt2Eq; subst hout2Eq
          have hbnGet := vec_index_usize_eq_ke hbn
          rw [cast_u32_usize_val] at hbnGet
          have hhighLt : high.val < 2 ^ baseNode.len.val := by
            have hlzEq : lz = core.num.U64.leading_zeros high := by
              simp only [lift] at hlz; exact (Result.ok_injective hlz).symm
            have hi3Eq : i3 = U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros high) := by
              simp only [lift] at hi3; rw [← hlzEq]; exact (Result.ok_injective hi3).symm
            obtain ⟨_, hpow⟩ := u64_leading_zeros_bound high
            have hle : i3.val ≤ baseNode.len.val := by have : ¬ (i3.val > baseNode.len.val) := hgt; omega
            rw [hi3Eq] at hle
            exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by omega) hle)
          have hidxSpec : s.val = out1.val.drop cnt1.val ∧
              (∀ s2 : Slice nbe.V, s2.val.length = out1.val.length - cnt1.val →
                (back s2).val = out1.val.take cnt1.val ++ s2.val) := by
            unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
              core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at hidxMut
            have hle1 : cnt1 ≤ out1.length := by change cnt1.val ≤ out1.val.length; omega
            simp only [hle1, ↓reduceIte] at hidxMut
            obtain ⟨hsEq, hbackEq⟩ := Prod.mk.inj (Result.ok_injective hidxMut)
            refine ⟨by rw [← hsEq]; simp [Slice.drop], fun s2 hs2Len => ?_⟩
            rw [← hbackEq]
            have hfrom : (Slice.from (out1.val.setSlice! cnt1.val s2.val)
                (by rw [List.length_setSlice!]; exact out1.property)).val = out1.val.setSlice! cnt1.val s2.val := by
              simp
            change (Slice.from (out1.val.setSlice! cnt1.val s2.val) _).val = _
            rw [hfrom]
            apply List.ext_getElem?
            intro idx
            by_cases h1 : idx < cnt1.val
            · rw [List.setSlice!_getElem?_prefix _ _ _ _ h1,
                List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt h1]
            · by_cases h2 : idx < out1.val.length
              · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
                  List.getElem?_append_right (by rw [List.length_take]; omega),
                  show (out1.val.take cnt1.val).length = cnt1.val by rw [List.length_take]; omega]
              · rw [List.getElem?_eq_none (by rw [List.length_setSlice!]; omega),
                  List.getElem?_eq_none (by rw [List.length_append, List.length_take]; omega)]
          obtain ⟨hsVal, hbackSpec⟩ := hidxSpec
          have hsLen : s.val.length = out.val.length - cnt1.val := by rw [hsVal, List.length_drop, hlen1]
          have hfitHigh : (maskIndices 64 high.val).length ≤ s.val.length := by
            have := congrArg List.length hsplit; simp at this; omega
          obtain ⟨hs1Len, hvalCnt, hhighCells⟩ :=
            collect_values_slice_spec hinv.cache.envChain hinv.envsRead hbnGet hhighLt (by omega) hfitHigh hcol
          have hout2Val : (back s1).val = out1.val.take cnt1.val ++ s1.val := hbackSpec s1 (by omega)
          have hcnt2Val : count.val = cnt1.val + val.val := by
            simp only [lift] at hcnt2; rw [← Result.ok_injective hcnt2]
            change (cnt1.bv + val.bv).toNat = cnt1.val + val.val
            rw [BitVec.toNat_add]
            have hltU : cnt1.val + val.val < 2 ^ System.Platform.numBits := by
              have h3 : 64 < 2 ^ System.Platform.numBits := by
                rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
              omega
            exact Nat.mod_eq_of_lt hltU
          have htotLen : (maskIndices 64 m.val).length = cnt1.val + val.val := by
            rw [hsplit, List.length_append, List.length_map, hcnt1Val, hvalCnt]
          refine ⟨by rw [hout2Val, List.length_append, List.length_take, hs1Len, hsLen, hlen1]; omega,
            by rw [hcnt2Val, htotLen], fun j hj => ?_⟩
          by_cases hjLow : j < cnt1.val
          · have hjLow' : j < (maskIndices 64 low.val).length := by omega
            have hidxEq : (maskIndices 64 m.val)[j]'hj = (maskIndices 64 low.val)[j]'hjLow' := by
              have := congrArg (·[j]?) hsplit
              rw [List.getElem?_eq_getElem hj, List.getElem?_append_left hjLow', List.getElem?_eq_getElem hjLow'] at this
              exact Option.some.inj this
            have hidxLtK : (maskIndices 64 low.val)[j]'hjLow' < pushed.val.length :=
              hlowLt _ (maskIndices_mem.mp (List.getElem_mem hjLow')).2
            have hpIdx : pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hjLow' < pushed.val.length := by omega
            have hget1 := htail1 j hjLow'
            rw [show (0#usize).val + j = j by simp, List.getElem?_eq_getElem hpIdx] at hget1
            let v := pushed.val[pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hjLow']'hpIdx
            let a := as_[as_.length - 1 - (maskIndices 64 low.val)[j]'hjLow']'(by omega)
            refine ⟨v, a, ?_, ?_, ?_, huPushed v (List.getElem_mem hpIdx)⟩
            · rw [hout2Val, List.getElem?_append_left (by rw [List.length_take, hlen1]; omega),
                List.getElem?_take_of_lt hjLow, hget1]
            · rw [hidxEq, pushArgs_cell]; simp [show (maskIndices 64 low.val)[j]'hjLow' < as_.length by omega, a]
            · have := List.Forall₂.getElem hargs (pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hjLow') hpIdx (by omega)
              simpa [v, a, hlenEq] using this
          · have hjHigh : j - cnt1.val < (maskIndices 64 high.val).length := by omega
            have hidxEq : (maskIndices 64 m.val)[j]'hj = (maskIndices 64 high.val)[j - cnt1.val]'hjHigh + pushed.val.length := by
              have := congrArg (·[j]?) hsplit
              rw [List.getElem?_eq_getElem hj, List.getElem?_append_right (by omega),
                ← hcnt1Val, List.getElem?_map, List.getElem?_eq_getElem hjHigh] at this
              simpa using Option.some.inj this
            obtain ⟨v, hvGet, hcellBase⟩ := hhighCells (j - cnt1.val) hjHigh
            obtain ⟨a, hσc, hva⟩ := hcellBase.reads hrep
            refine ⟨v, a, ?_, ?_, hva, (hinv.envOrigin base σ _ v hrep hcellBase).trans huBase⟩
            · rw [hout2Val, List.getElem?_append_right (by rw [List.length_take, hlen1]; omega),
                show (out1.val.take cnt1.val).length = cnt1.val by rw [List.length_take, hlen1]; omega, hvGet]
            · rw [hidxEq, pushArgs_cell]
              have hgeA : ¬ ((maskIndices 64 high.val)[j - cnt1.val]'hjHigh + pushed.val.length < as_.length) := by omega
              simp only [hgeA, ↓reduceDIte]
              rwa [show (maskIndices 64 high.val)[j - cnt1.val]'hjHigh + pushed.val.length - as_.length =
                (maskIndices 64 high.val)[j - cnt1.val]'hjHigh by omega]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh0)] at h
      have hOkEq := Result.ok_injective h
      have hcnt1Eq : count = cnt1 := (core.result.Result.Ok.inj (congrArg Prod.fst hOkEq)).symm
      have hout1Eq : out' = out1 := (congrArg Prod.snd hOkEq).symm
      subst hcnt1Eq; subst hout1Eq
      have hhigh0 : high.val = 0 := by
        have : high = 0#u64 := by by_contra hne; exact hh0 (bne_iff_ne.mpr hne)
        rw [this]; rfl
      have hmiEq : maskIndices 64 m.val = maskIndices 64 low.val := by
        rw [hsplit, hhigh0]; simp [maskIndices]
      refine ⟨hlen1, by rw [hcnt1Val, hmiEq], fun j hj => ?_⟩
      have hjLow : j < (maskIndices 64 low.val).length := hmiEq ▸ hj
      have hidxEq : (maskIndices 64 m.val)[j]'hj = (maskIndices 64 low.val)[j]'hjLow := by simp [hmiEq]
      have hidxLtK : (maskIndices 64 low.val)[j]'hjLow < pushed.val.length :=
        hlowLt _ (maskIndices_mem.mp (List.getElem_mem hjLow)).2
      have hpIdx : pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hjLow < pushed.val.length := by omega
      have hget1 := htail1 j hjLow
      rw [show (0#usize).val + j = j by simp, List.getElem?_eq_getElem hpIdx] at hget1
      let v := pushed.val[pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hjLow]'hpIdx
      let a := as_[as_.length - 1 - (maskIndices 64 low.val)[j]'hjLow]'(by omega)
      refine ⟨v, a, hget1, ?_, ?_, huPushed v (List.getElem_mem hpIdx)⟩
      · rw [hidxEq, pushArgs_cell]; simp [show (maskIndices 64 low.val)[j]'hjLow < as_.length by omega, a]
      · have := List.Forall₂.getElem hargs (pushed.val.length - 1 - (maskIndices 64 low.val)[j]'hjLow) hpIdx (by omega)
        simpa [v, a, hlenEq] using this

private theorem trailingZeros_two_pow : ∀ (w k : Nat), k < w → StdModel.trailingZeros w (2 ^ k) = k
  | 0, _, h => by omega
  | _ + 1, 0, _ => by simp [StdModel.trailingZeros]
  | w + 1, k + 1, h => by
    unfold StdModel.trailingZeros
    have hmod : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [ite_eq_left hmod, hdiv, trailingZeros_two_pow w k (by omega)]
    omega

theorem prune_pushed_spec {W G Δ} {en en' : nbe.Engine} {base : nbe.EnvId}
    {pushed : Slice nbe.V} {m : U64} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) base σ)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) pushed.val as_)
    (hallow : o.Allows Δ) (huBase : UsableBy o (G.handles.env base))
    (huPushed : ∀ u ∈ pushed.val, UsableBy o (G.handles.val u))
    (h : nbe.Engine.prune_pushed en base pushed m = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok f =>
        ∃ σ', EnvRep (EngineRd en') f σ' ∧
          σ'.substOpt = σ.substOpt ∧ σ'.Restricts (pushArgs σ as_) ∧
          (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = (pushArgs σ as_).cell i) ∧
          UsableBy o (G'.handles.env f) := by
  have hlenEq : pushed.val.length = as_.length := hargs.length_eq
  unfold nbe.Engine.prune_pushed at h
  obtain ⟨_, hlift, h⟩ := bind_eq_ok h
  cases Result.ok_injective hlift
  obtain ⟨enNode, henNode, h⟩ := bind_eq_ok h
  have henNodeGet := vec_index_usize_eq_ke henNode
  rw [cast_u32_usize_val] at henNodeGet
  have hneEnvs : 0 < en.s.envs.val.length := by
    have := (List.getElem?_eq_some_iff.mp henNodeGet).1; omega
  have hsub0 : (EngineRd en).SubstOptReads enNode.subst (pushArgs σ as_).substOpt := by
    rw [pushArgs_substOpt]
    obtain ⟨nd, hnd, hsr, _⟩ := hrep.nodeOpt
    have h1 : (EngineRd en).envAt base = some (Rd.EnvCore.ofNode enNode) := by simp [Rd.envAt, henNodeGet]
    rw [h1] at hnd; cases hnd; exact hsr
  obtain ⟨bPow, hbPow, h⟩ := bind_eq_ok h
  have hbPowIff := u64_is_power_of_two_eq hbPow
  cases bPow with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨idx0, hmPow⟩ := hbPowIff.mp rfl
    have hidx0Lt64 : idx0 < 64 := by
      by_contra hge
      have := hmPow.symm ▸ (show m.val < 2 ^ 64 by simpa [UScalarTy.U64_numBits_eq] using m.hBounds)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hge)
      omega
    obtain ⟨tz, htz, h⟩ := bind_eq_ok h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    have htzVal : tz.val = idx0 := by
      rw [u64_trailing_zeros_val htz, hmPow]
      exact trailingZeros_two_pow 64 idx0 hidx0Lt64
    have hidxVal : idx.val = idx0 := by
      simp only [lift] at hidx; rw [← Result.ok_injective hidx, cast_u32_usize_val, htzVal]
    have hplen : (Slice.len pushed).val = pushed.val.length := Slice.len_val pushed
    have h1us : (1#usize).val = 1 := by decide
    by_cases hltK : idx < Slice.len pushed
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltK)] at h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨⟨ei, self1⟩, hif, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hidxLtP : idx0 < pushed.val.length := by have : idx.val < (Slice.len pushed).val := hltK; omega
      have hi4Val : i4.val = pushed.val.length - 1 := by
        simp only [lift] at hi4; rw [← Result.ok_injective hi4]
        change (UScalar.wrapping_sub (Slice.len pushed) 1#usize).val = _
        rw [uscalar_wrapping_sub_val (Slice.len pushed) 1#usize (by omega)]; omega
      have hi5Val : i5.val = pushed.val.length - 1 - idx0 := by
        simp only [lift] at hi5; rw [← Result.ok_injective hi5]
        change (UScalar.wrapping_sub i4 idx).val = _
        rw [uscalar_wrapping_sub_val i4 idx (by omega)]; omega
      have hvGet := slice_index_usize_eq_ke hv
      have hpIdx : pushed.val.length - 1 - idx0 < pushed.val.length := by omega
      rw [hi5Val, List.getElem?_eq_getElem hpIdx] at hvGet
      have hvEq : pushed.val[pushed.val.length - 1 - idx0]'hpIdx = v := Option.some.inj hvGet
      have hcellP : ∃ a, (pushArgs σ as_).cell idx0 = some a ∧ ReadsVal (EngineRd en) v a := by
        refine ⟨as_[as_.length - 1 - idx0]'(by omega), ?_, ?_⟩
        · rw [pushArgs_cell]; simp [show idx0 < as_.length by omega]
        · have h2 := List.Forall₂.getElem hargs (pushed.val.length - 1 - idx0) hpIdx (by omega)
          rw [← hvEq]; simpa [hlenEq] using h2
      have hvUs : UsableBy o (G.handles.val v) := huPushed v (hvEq ▸ List.getElem_mem hpIdx)
      obtain ⟨G', σ', _, hp', hrep', _, _, _, _, _, hsub', hres', hag', hu', _⟩ :=
        intern_frame_one_spec_gen hinv hneEnvs hallow hsub0 hidx0Lt64 hmPow hcellP hvUs hif
      rw [pushArgs_substOpt] at hsub'
      exact ⟨G', hp', σ', hrep', hsub', hres', hag', hu'⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltK)] at h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
      obtain ⟨⟨r0, self1⟩, hlk, h⟩ := bind_eq_ok h
      have hgeK : pushed.val.length ≤ idx0 := by have : ¬ (idx.val < (Slice.len pushed).val) := hltK; omega
      have hi4Val : i4.val = idx0 - pushed.val.length := by
        simp only [lift] at hi4; rw [← Result.ok_injective hi4]
        change (UScalar.wrapping_sub idx (Slice.len pushed)).val = _
        rw [uscalar_wrapping_sub_val idx (Slice.len pushed) (by omega)]; omega
      have hi5Val : i5.val = idx0 - pushed.val.length := by
        simp only [lift] at hi5; rw [← Result.ok_injective hi5]
        change (BitVec.setWidth 32 i4.bv).toNat = idx0 - pushed.val.length
        rw [BitVec.toNat_setWidth]
        have : i4.bv.toNat = i4.val := rfl
        rw [this, hi4Val, Nat.mod_eq_of_lt (by omega)]
      unfold nbe.Engine.lookup at hlk
      obtain ⟨vwL, hvwL, hlk⟩ := bind_eq_ok hlk
      obtain ⟨rL, hrL, hlk⟩ := bind_eq_ok hlk
      cases rL with
      | Err errL =>
        obtain ⟨⟨fL, selfL⟩, hfl, hlk⟩ := bind_eq_ok hlk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.of_fail_lookup hinv hfl, FailureIn.of_plain (fail_lookup_plain hfl)⟩
      | Ok val =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
        obtain ⟨hcellBase, a, hσc, hva⟩ := view_lookup_spec hvwL hinv.cache.envChain hrep hrL
        obtain ⟨⟨ei, self2⟩, hif, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcellP : ∃ a0, (pushArgs σ as_).cell idx0 = some a0 ∧ ReadsVal (EngineRd en) val a0 := by
          refine ⟨a, ?_, hva⟩
          rw [pushArgs_cell]
          have hgeA : ¬ (idx0 < as_.length) := by omega
          simp only [hgeA, ↓reduceDIte]
          rwa [show idx0 - as_.length = i5.val by omega]
        have hvUs : UsableBy o (G.handles.val val) :=
          (hinv.envOrigin base σ i5.val val hrep hcellBase).trans huBase
        obtain ⟨G', σ', _, hp2, hrep', _, _, _, _, _, hsub', hres', hag', hu', _⟩ :=
          intern_frame_one_spec_gen hinv hneEnvs hallow hsub0 hidx0Lt64 hmPow hcellP hvUs hif
        rw [pushArgs_substOpt] at hsub'
        exact ⟨G', hp2, σ', hrep', hsub', hres', hag', hu'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨cnt, hcnt, h⟩ := bind_eq_ok h
    have hcntVal : cnt.val = (maskIndices 64 m.val).length := u64_count_ones_eq_maskIndices_len hcnt
    have hbranch : ∀ (N : Usize), N.val ≤ 64 → (maskIndices 64 m.val).length ≤ N.val →
        (do
          let stack := Array.repeat N nbe.UNUSED
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut stack)
          let (r0, s1) ← nbe.Engine.collect_values_pushed en base pushed m s
          match r0 with
          | core.result.Result.Ok n =>
            let stack1 := to_slice_mut_back s1
            let s2 ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)) stack1 { «end» := n }
            let (ei, self1) ← nbe.Engine.intern_frame en enNode.subst m s2
            ok (core.result.Result.Ok ei, self1)
          | core.result.Result.Err err =>
            let (f, self1) ← nbe.Engine.fail_lookup en err
            ok (core.result.Result.Err f, self1)) = ok (r, en') →
        ∃ G', EnginePost W G Δ en en' G' ∧
          match (generalizing := false) r with
          | .Err f => FailureIn W G' Δ en' f
          | .Ok f =>
            ∃ σ', EnvRep (EngineRd en') f σ' ∧
              σ'.substOpt = σ.substOpt ∧ σ'.Restricts (pushArgs σ as_) ∧
              (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = (pushArgs σ as_).cell i) ∧
              UsableBy o (G'.handles.env f) := by
      intro N hN64 hfitN hb
      obtain ⟨⟨s, back⟩, htsm, hb⟩ := bind_eq_ok hb
      obtain ⟨⟨r0, s1⟩, hcol, hb⟩ := bind_eq_ok hb
      cases r0 with
      | Err err =>
        obtain ⟨⟨f, self1⟩, hfl, hb⟩ := bind_eq_ok hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
        exact ⟨G, EnginePost.of_fail_lookup hinv hfl, FailureIn.of_plain (fail_lookup_plain hfl)⟩
      | Ok n =>
        obtain ⟨s2, hs2, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨ei, self1⟩, hif, hb⟩ := bind_eq_ok hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
        have htsmSpec : s.val = (Array.repeat N nbe.UNUSED).val ∧
            ∀ s' : Slice nbe.V, s'.val.length = N.val → (back s').val = s'.val := by
          unfold Array.to_slice_mut at htsm
          obtain ⟨hsEq, hbackEq⟩ := Prod.mk.inj (Result.ok_injective htsm)
          refine ⟨by rw [← hsEq]; simp [Array.to_slice], fun s' hs'Len => ?_⟩
          rw [← hbackEq]; exact Array.from_slice_val _ s' hs'Len
        have hsLen : s.val.length = N.val := by rw [htsmSpec.1]; simp [Array.repeat]
        obtain ⟨hs1Len, hnVal, hcellsCol⟩ :=
          collect_values_pushed_spec hinv hrep hargs huBase huPushed (by omega) (by omega) hcol
        have hstack1Val : (back s1).val = s1.val := htsmSpec.2 s1 (by omega)
        have hs2Val : s2.val = s1.val.take n.val := by
          rw [Array.index_SliceIndexRangeToUsizeSlice] at hs2
          unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs2
          have hleN : n.val ≤ (back s1).to_slice.length := by
            have h1 : (back s1).to_slice.length = (back s1).val.length := by simp [Slice.length, Array.to_slice]
            have h2 : (back s1).val.length = s1.val.length := congrArg List.length hstack1Val
            omega
          simp only [hleN, ↓reduceIte] at hs2
          have hEq := (Result.ok_injective hs2).symm
          rw [hEq]
          simp [Array.to_slice, hstack1Val, List.slice]
        have hs2Len : s2.val.length = (maskIndices 64 m.val).length := by
          rw [hs2Val, List.length_take, hs1Len, hsLen, hnVal]; omega
        have hcellsS2 : ∀ (j : Nat) (hj : j < s2.val.length),
            ∃ a, (pushArgs σ as_).cell ((maskIndices 64 m.val)[j]'(hs2Len ▸ hj)) = some a ∧
              ReadsVal (EngineRd en) (s2.val[j]'hj) a ∧ UsableBy o (G.handles.val (s2.val[j]'hj)) := by
          intro j hj
          have hj' : j < (maskIndices 64 m.val).length := hs2Len ▸ hj
          obtain ⟨v, a, hvGet, hσc, hva, huV⟩ := hcellsCol j hj'
          have hs2At : s2.val[j]'hj = v := by
            have h1 : s2.val[j]? = some v := by rw [hs2Val, List.getElem?_take_of_lt (by omega)]; exact hvGet
            rw [List.getElem?_eq_getElem hj] at h1; exact Option.some.inj h1
          exact ⟨a, hσc, hs2At ▸ hva, hs2At ▸ huV⟩
        obtain ⟨G', σ', _, hp', hrep', _, _, _, _, _, hsub', hres', hag', hu', _⟩ :=
          intern_frame_spec_gen hinv hneEnvs hallow hsub0 hs2Len hcellsS2 hif
        rw [pushArgs_substOpt] at hsub'
        exact ⟨G', hp', σ', hrep', hsub', hres', hag', hu'⟩
    by_cases hle8 : cnt <= 8#u32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle8)] at h
      have hfit8 : (maskIndices 64 m.val).length ≤ (8#usize).val := by
        have : cnt.val ≤ 8 := hle8
        have : (8#usize).val = 8 := by decide
        omega
      exact hbranch 8#usize (by decide) hfit8 h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle8)] at h
      have hfit64 : (maskIndices 64 m.val).length ≤ (64#usize).val := by
        rw [maskIndices_length_eq_bitsBelow]
        unfold bitsBelow
        have := List.length_filter_le (fun j => m.val.testBit j) (List.range 64)
        rw [List.length_range] at this
        have : (64#usize).val = 64 := by decide
        omega
      exact hbranch 64#usize (by decide) hfit64 h

/-- Unconditional soundness theorem discharging `FastKeyEnvSpec W`. -/
theorem fast_key_env_spec (W : World) : FastKeyEnvSpec W where
  inline := fun hinv hrep _ hallow hpat hm h => fast_key_env_inline_spec hinv hrep hallow hpat hm h
  prunePushed := fun hinv hrep hargs hallow huBase huPushed h =>
    prune_pushed_spec hinv hrep hargs hallow huBase huPushed h

end Layered.Nbe.Physical
