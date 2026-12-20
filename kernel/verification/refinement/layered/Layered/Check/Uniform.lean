import Layered.Check.Unwind
import Layered.Check.MapSpec
import Layered.Terms.Spine
import LeapRefinement.Levels.Universe
import Layered.Check.Instantiate

/-!
# Uniform Occurrences of a Block's Types

`inductive::uniform` (`inductive.rs:149-205`) walks a written constructor type and checks that the
block's types occur in it only applied to the block's parameters, as the bound variables of the
enclosing parameter binders, and at the block's universe levels; projections of the block's types and
literals whose support names are the block's are refused (lab/ideas/kernel-soundness/inductive-admission.md §3). An
accepted walk is a `Uniform` certificate on the decoded term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- Where the block's types `names` may occur in a term under `d` binders: a maximal application of a
block type to at most `np` arguments is the type applied to exactly the `np` parameters, as the
bound variables of the outermost `np` binders, at the universe levels `levels`. -/
inductive Uniform (names levels : List U32) (np : Nat) (natOK strOK : Prop) : Nat → RawTerm → Prop where
  | hit {d : Nat} {e : RawTerm} {n : U32} {us : List U32} :
      (RawTerm.spine e).1 = .const n us → n ∈ names → (RawTerm.spine e).2.length = np →
      us = levels → np ≤ d →
      (∀ i, i < np → (RawTerm.spine e).2[i]? = some (.bound (d - 1 - i))) →
      Uniform names levels np natOK strOK d e
  | bound {d i : Nat} : Uniform names levels np natOK strOK d (.bound i)
  | free {d : Nat} {v : U32} : Uniform names levels np natOK strOK d (.free v)
  | sort {d : Nat} {l : U32} : Uniform names levels np natOK strOK d (.sort l)
  | const {d : Nat} {n : U32} {us : List U32} : n ∉ names →
      Uniform names levels np natOK strOK d (.const n us)
  | app {d : Nat} {f a : RawTerm} :
      (∀ n us, (RawTerm.spine (.app f a)).1 = .const n us → n ∈ names →
        np < (RawTerm.spine (.app f a)).2.length) →
      Uniform names levels np natOK strOK d f → Uniform names levels np natOK strOK d a →
      Uniform names levels np natOK strOK d (.app f a)
  | lam {d : Nat} {t b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK (d + 1) b → Uniform names levels np natOK strOK d (.lam t b)
  | pi {d : Nat} {t b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK (d + 1) b → Uniform names levels np natOK strOK d (.pi t b)
  | letE {d : Nat} {t v b : RawTerm} : Uniform names levels np natOK strOK d t →
      Uniform names levels np natOK strOK d v → Uniform names levels np natOK strOK (d + 1) b →
      Uniform names levels np natOK strOK d (.letE t v b)
  | proj {d : Nat} {n i : U32} {s : RawTerm} : n ∉ names → Uniform names levels np natOK strOK d s →
      Uniform names levels np natOK strOK d (.proj n i s)
  | natLit {d k : Nat} : natOK → Uniform names levels np natOK strOK d (.natLit k)
  | strLit {d : Nat} {s : String} : strOK → Uniform names levels np natOK strOK d (.strLit s)

/-! ### The seen set -/

theorem lawfulEq_pair_u32 : LawfulEq (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  change Pair.Insts.CoreCmpPartialEqPair.eq _ _ (a1, a2) (b1, b2) = _
  unfold Pair.Insts.CoreCmpPartialEqPair.eq
  rw [Leap.Refinement.Models.eqSpec_u32 a1 b1]
  by_cases h1 : a1 = b1
  · subst h1
    simp only [decide_true, bind_ok, ↓reduceIte]
    by_cases h2 : a2 = b2 <;> simp [liftFun2, core.cmp.impls.PartialEqU32.eq, h2]
  · simp [h1]

/-- Inserting into the seen set reports whether the key was absent, and adds it. -/
theorem seen_insert {seen seen' : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
      alloc.alloc.Global} {k : U32 × U32} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen k = Result.ok (b, seen')) :
    (b = true → ¬ SetMem seen k) ∧ (b = false → SetMem seen k) ∧
      ∀ q, SetMem seen' q ↔ q = k ∨ SetMem seen q :=
  hashset_insert_mem _ _ _ lawfulEq_pair_u32 h

/-! ### The walk -/

private theorem usize_cast_u32 {i : Usize} (h : i.val < 2 ^ 32) : (UScalar.cast .U32 i).val = i.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

theorem slice_u32_ne_false {a b : Slice U32}
    (h : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU32) a b =
      Result.ok false) : a.val = b.val := by
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using Result.ok_injective h
  subst hc'
  unfold core.slice.cmp.PartialEqSlice.eq at hc
  split at hc
  · rename_i hlen
    have hlen' : a.val.length = b.val.length := by simpa [Slice.length] using hlen
    generalize a.val = xs at hc hlen' ⊢
    generalize b.val = ys at hc hlen' ⊢
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen'
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM] at hc
        obtain ⟨c, hc1, hc⟩ := bind_eq_ok hc
        have hc1' : c = decide (x.val = y.val) := by
          simp [liftFun2, core.cmp.impls.PartialEqU32.ne] at hc1
          exact hc1.symm
        subst hc1'
        by_cases hxy : x.val = y.val
        · have hxy' : x = y := UScalar.eq_of_val_eq hxy
          subst hxy'
          simp only [decide_true] at hc
          rw [ih ys hc (by simpa using hlen')]
        · simp [hxy, Pure.pure] at hc
  · simp at hc

private theorem nodeView_ne_bound {n : scope_backend.NodeView} {i : U32} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.NodeView.Insts.CoreCmpPartialEqNodeView
      n (.Bound i) = Result.ok b) (hb : b = false) : n = .Bound i := by
  subst hb
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have hc' : c = true := by simpa using Result.ok_injective h
  subst hc'
  change scope_backend.NodeView.Insts.CoreCmpPartialEqNodeView.eq n (.Bound i) = Result.ok true at hc
  unfold scope_backend.NodeView.Insts.CoreCmpPartialEqNodeView.eq at hc
  cases n <;> simp_all [scope_backend.NodeView.read_discriminant, lift, core.cmp.impls.PartialEqU32.eq]

/-- The argument loop of `uniform` (`inductive.rs:171-176`) checks that the argument at each
remaining position `j` is the bound variable `depth - 1 - j`. -/
private theorem uniform_loop_ok {t : term.Terms} {ev : env.Environment}
    {e : U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {f : U32} {args : small_args.Arguments} {n : U32} {empty : Bool}
    {s : scope_backend.Storage} {n1 : U32} {empty1 levelsMatch : Bool} {sl : Slice U32}
    (hw : ArenaWF t.scope.packed) (hlen : sl.val.length < 2 ^ 32) (hdepth : sl.val.length ≤ depth.val) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.uniform_loop it t ev e np depth seen f args n empty s n1 empty1 levelsMatch sl = Result.ok r → r = .Ok () →
      it.iter.slice = sl → it.count.val = it.iter.i →
      ∀ j (hj : j < sl.val.length), it.iter.i ≤ j → j < depth.val ∧
        ∃ b : U32, b.val = depth.val - 1 - j ∧ termCell t.scope (sl.val[j]).val = some (.Bound b) := by
  partial_induct inductive.uniform_loop
  intro loop ih it r h hr hsl hcnt j hj hij
  beta_reduce at h
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨opt, iter'⟩, hn, hnext⟩ := bind_eq_ok hnext
  change core.slice.iter.IteratorSliceIter.next it.iter = ok (opt, iter') at hn
  unfold core.slice.iter.IteratorSliceIter.next at hn
  split at hn
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
    simp only [Aeneas.Std.uncurry_apply_pair] at hnext
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hc1' : c1.val = it.count.val + 1 := by
      have hadd : UScalar.add it.count 1#usize = ok c1 := hc1
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hadd
      split at hadd
      · cases Result.ok_injective hadd; rfl
      · simp at hadd
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs2
    cases Result.ok_injective hs2
    simp only [lift, bind_ok] at h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hi_lt : it.iter.i < sl.val.length := by
      rw [← hsl]; simpa [Slice.len] using hlt
    split at h
    · unwind h
      cases Result.ok_injective h; cases hr
    · rename_i hbf
      have hbf' : b = false := by simpa using hbf
      have hnode := nodeView_ne_bound hb hbf'
      have hcast : (UScalar.cast .U32 it.count).val = it.iter.i := by
        rw [usize_cast_u32 (by omega)]; exact hcnt
      rcases Nat.lt_or_ge it.iter.i j with hgt | heq
      · exact ih _ _ h hr hsl (by simp; rw [hc1', hcnt]) j hj (by simp; omega)
      · have hji : j = it.iter.i := by omega
        subst hji
        rw [hnode] at hn1
        have hcell := view_node_scalar_cell hw hn1
        let pred := depth.wrapping_sub 1#u32
        have hpred : pred.val = depth.val - 1 :=
          Leap.Refinement.Models.uscalar_wrapping_sub_val depth 1#u32 (by change 1 ≤ depth.val; omega)
        have hle : (UScalar.cast .U32 it.count).val ≤ pred.val := by rw [hpred, hcast]; omega
        refine ⟨by omega, pred.wrapping_sub (UScalar.cast .U32 it.count), ?_, ?_⟩
        · exact (Leap.Refinement.Models.uscalar_wrapping_sub_val pred _ hle).trans (by rw [hpred, hcast])
        · subst hsl; exact hcell
  · rename_i hge
    have : sl.val.length ≤ it.iter.i := by rw [← hsl]; simpa [Slice.len] using hge
    omega
/-- Every pair in the seen set is certified, or is one of the enclosing walks `S`. -/
def SeenOK (N : Nat → Option expr_ast.Node) (P : Nat → RawTerm → Prop)
    (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
    (S : List (U32 × U32)) : Prop :=
  ∀ k, SetMem seen k → (∃ r, RawTermDenotes N k.1 r ∧ P k.2.val r) ∨ k ∈ S

private theorem seenOK_insert {N : Nat → Option expr_ast.Node} {P : Nat → RawTerm → Prop}
    {seen seen1 : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {S : List (U32 × U32)} {k : U32 × U32} (h : SeenOK N P seen S)
    (hm : ∀ q, SetMem seen1 q ↔ q = k ∨ SetMem seen q) : SeenOK N P seen1 (k :: S) := by
  intro q hq
  rcases (hm q).mp hq with rfl | hq
  · exact .inr (.head _)
  · rcases h q hq with h1 | h1
    · exact .inl h1
    · exact .inr (.tail _ h1)

private theorem seenOK_close {N : Nat → Option expr_ast.Node} {P : Nat → RawTerm → Prop}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {S : List (U32 × U32)} {k : U32 × U32} {raw : RawTerm} (h : SeenOK N P seen (k :: S))
    (hr : RawTermDenotes N k.1 raw) (hp : P k.2.val raw) : SeenOK N P seen S := by
  intro q hq
  rcases h q hq with h1 | h1
  · exact .inl h1
  · rcases List.mem_cons.mp h1 with rfl | h1
    · exact .inl ⟨raw, hr, hp⟩
    · exact .inr h1

private theorem forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, List.Forall₂ R xs ys → xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ R x y
  | [], [], _, _, .nil, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hr _, h => by simp at h; subst h; exact ⟨_, rfl, hr⟩
  | _ :: _, _ :: _, i + 1, _, .cons _ hrest, h => by simpa using forall2_getElem? hrest (by simpa using h)

private theorem stack_push {N : Nat → Option expr_ast.Node} {S : List (U32 × U32)} {e d : U32}
    {raw child : RawTerm} (hr : RawTermDenotes N e raw)
    (hS : ∀ k ∈ S, ∀ r, RawTermDenotes N k.1 r → sizeOf raw < sizeOf r) (hc : sizeOf child < sizeOf raw) :
    ∀ k ∈ (e, d) :: S, ∀ r, RawTermDenotes N k.1 r → sizeOf child < sizeOf r := by
  intro k hk r hkr
  rcases List.mem_cons.mp hk with rfl | hk
  · rw [← RawTermDenotes.functional hr hkr]; exact hc
  · exact Nat.lt_trans hc (hS k hk r hkr)

/-- Expression indices on the active uniformity walk. -/
def stackIds (s : List (U32 × U32)) : Finset Nat :=
  (s.map fun k => k.1.val).toFinset

private theorem stackIds_lt {s : List (U32 × U32)} {e : U32}
    (outside : e.val ∉ stackIds s) : (stackIds s).card < 2 ^ 32 := by
  have incl : stackIds s ⊆ Finset.range (2 ^ 32) := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr k.1.hBounds
  have strict : stackIds s ⊂ Finset.range (2 ^ 32) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨incl, fun eq => outside ?_⟩
    rw [eq]
    exact Finset.mem_range.mpr e.hBounds
  simpa using Finset.card_lt_card strict

private theorem stackIds_push {s : List (U32 × U32)} {e d : U32} (outside : e.val ∉ stackIds s) :
    (stackIds ((e, d) :: s)).card = (stackIds s).card + 1 := by
  simp only [stackIds, List.map_cons, List.toFinset_cons]
  exact Finset.card_insert_of_notMem outside

private theorem stackId_absent {N : Nat → Option expr_ast.Node} {s : List (U32 × U32)}
    {e : U32} {raw : RawTerm} (hr : RawTermDenotes N e raw)
    (hS : ∀ k ∈ s, ∀ r, RawTermDenotes N k.1 r → sizeOf raw < sizeOf r) :
    e.val ∉ stackIds s := by
  intro hm
  obtain ⟨k, hk, hval⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have he : k.1 = e := UScalar.eq_of_val_eq hval
  exact Nat.lt_irrefl _ (hS k hk raw (he.symm ▸ hr))

/-- A term whose spine head is not a block type applied to at most `np` arguments. -/
def NotHit (names : List U32) (np : Nat) (e : RawTerm) : Prop :=
  ∀ n us, (RawTerm.spine e).1 = .const n us → n ∈ names → np < (RawTerm.spine e).2.length

#decompose «inductive».uniform UniC.split
  afterLets (branch 0 (letAt 3 (full))) => UniC.head

/-- The head check of `inductive::uniform`: a block type applied to at most `np` arguments is either
certified here or refused; any other head is not a hit. -/
private theorem uniform_head {t : term.Terms} {ev : env.Environment} {names levels : Slice U32} {np : Usize}
    {e depth f : U32} {args : small_args.Arguments} {nf : scope_backend.NodeView}
    {seen1 : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {s1 : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global ⊕
      core.result.Result Unit (error_ast.Error error.Diagnostic) ×
        std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {raw root : RawTerm} {cell : expr_ast.Node}
    (hw : TermStoreWF t.scope) (hnp : np.val < 2 ^ 32) (hargsOK : ArgsOK args)
    (hfargs : List.Forall₂ (RawTermDenotes (termCell t.scope)) (argsVal args) (RawTerm.spine raw).2)
    (hSpine : (RawTerm.spine raw).1 = root) (hfh : RawTermDenotes (termCell t.scope) f root)
    (hcf : termCell t.scope f.val = some cell) (hnf : t.scope.view_node f = ok nf)
    (hs1 : UniC.head t ev e names levels np depth seen1 f args t.scope nf = ok s1) :
    (∃ q, s1 = Sum.inr q ∧ q.2 = seen1 ∧ (q.1 = .Ok () →
      Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
        depth.val raw)) ∨
    (s1 = Sum.inl seen1 ∧ NotHit names.val np.val raw) := by
  have hView := view_node_cell hw.packed hw.extra hnf hcf
  unfold UniC.head at hs1
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at hs1
  have hlen : (argsVal args).length = (RawTerm.spine raw).2.length := hfargs.length_eq
  cases nf with
  | Const n1 empty =>
    obtain ⟨packed, ls, us, hPacked, hLevels, hUS, rfl, hEmpty⟩ := hView
    have hus : UniverseArgs.toList us = ls := universeArgsOfList_toList hUS
    have hsh : (RawTerm.spine raw).1 = .const n1 (UniverseArgs.toList us) := hSpine.trans (raw_inv hcf hfh)
    dsimp only at hs1
    rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at hs1
    by_cases hn1 : n1 ∈ names.val
    · simp only [hn1, decide_true, ↓reduceIte] at hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      have hs2v := args_deref hargsOK hs2
      split at hs1
      · rename_i hle
        have hle' : (RawTerm.spine raw).2.length ≤ np.val := by
          rw [← hlen, ← hs2v]; simpa [Slice.len] using hle
        obtain ⟨levelsMatch, hlevelsMatch, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
        have hs3v := args_deref hargsOK hs3
        split at hs1
        · unwind hs1
          cases Result.ok_injective hs1; exact .inl ⟨_, rfl, rfl, fun h => by cases h⟩
        · rename_i hlenEq
          have hlenEq' : (RawTerm.spine raw).2.length = np.val := by
            have : s3.val.length = np.val := by simpa using hlenEq
            rw [← hlen, ← hs3v]; exact this
          by_cases hmatch : levelsMatch = true
          · simp only [hmatch, ↓reduceIte] at hs1
            have hlv : UniverseArgs.toList us = levels.val := by
              rw [hus]
              rw [hmatch] at hlevelsMatch
              by_cases he : empty = true
              · simp only [he, ↓reduceIte, core.slice.Slice.is_empty] at hlevelsMatch
                rw [hEmpty he]
                have hlen : levels.val.length = 0 := by
                  simpa [Slice.length] using Result.ok_injective hlevelsMatch
                exact (List.length_eq_zero_iff.mp hlen).symm
              · simp only [he] at hlevelsMatch
                obtain ⟨source, hsource, hcmp⟩ := with_const_universe_args_spec hw hPacked hLevels hlevelsMatch
                rw [← hsource]
                apply slice_u32_ne_false
                change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 source levels = Result.ok true at hcmp
                change (do
                  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 source levels
                  Result.ok (!b)) = Result.ok false
                simp only [hcmp, bind_ok, Bool.not_true]
            split at hs1
            · unwind hs1
              cases Result.ok_injective hs1; exact .inl ⟨_, rfl, rfl, fun h => by cases h⟩
            · rename_i hdep
              have hdep' : np.val ≤ depth.val := by
                have : ¬ depth.val < (UScalar.cast .U32 np).val := hdep
                rw [usize_cast_u32 hnp] at this
                omega
              obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
              have hs4v := args_deref hargsOK hs4
              obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
              obtain ⟨iter, hiter, hs1⟩ := bind_eq_ok hs1
              obtain ⟨r, hloop, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              refine .inl ⟨_, rfl, rfl, fun hr0 => ?_⟩
              simp only at hr0
              subst hr0
              have hiter' : iter.iter.slice = s4 ∧ iter.count.val = 0 ∧ iter.iter.i = 0 := by
                simp only [core.slice.Slice.iter] at hi4
                cases Result.ok_injective hi4
                simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
                  core.iter.traits.iterator.Iterator.enumerate.default] at hiter
                cases Result.ok_injective hiter
                exact ⟨rfl, rfl, rfl⟩
              have hslen : s4.val.length < 2 ^ 32 := by rw [hs4v, hlen, hlenEq']; exact hnp
              refine Uniform.hit hsh hn1 hlenEq' hlv hdep' (fun i hi => ?_)
              have hi' : i < s4.val.length := by rw [hs4v, hlen, hlenEq']; exact hi
              obtain ⟨-, bv, hbv, hcell⟩ := uniform_loop_ok hw.packed hslen (by rw [hs4v, hlen, hlenEq']; exact hdep') _ _ hloop rfl hiter'.1
                (by rw [hiter'.2.1, hiter'.2.2]) i hi' (by rw [hiter'.2.2]; omega)
              have hx : (argsVal args)[i]? = some (s4.val[i]'hi') := by
                rw [← hs4v]; exact List.getElem?_eq_getElem hi'
              obtain ⟨y, hy, hry⟩ := forall2_getElem? hfargs hx
              rw [hy]
              cases hry with
              | bound hc => rw [hcell] at hc; cases hc; rw [hbv]
              | _ => rename_i hc; rw [hcell] at hc; cases hc
          · have hfalse : levelsMatch = false := Bool.eq_false_iff.mpr hmatch
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hs1
            unwind hs1
            cases Result.ok_injective hs1; exact .inl ⟨_, rfl, rfl, fun h => by cases h⟩
      · rename_i hgt
        cases Result.ok_injective hs1
        refine .inr ⟨rfl, fun n us' hh hn => ?_⟩
        rw [hsh] at hh
        cases hh
        rw [← hlen, ← hs2v]
        simpa [Slice.len] using hgt
    · simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      refine .inr ⟨rfl, fun n us' hh hn => ?_⟩
      rw [hsh] at hh
      cases hh
      exact absurd hn hn1
  | _ =>
    dsimp only at hs1 hView
    cases Result.ok_injective hs1
    refine .inr ⟨rfl, fun n us' hh _ => ?_⟩
    have hh' : root = .const n us' := hSpine.symm.trans hh
    rw [hh'] at hfh
    cases hfh with
    | const hc =>
      have hConst := Option.some.inj (hcf.symm.trans hc)
      first
      | cases hConst.symm.trans hView
      | obtain ⟨_, hEq⟩ := hView
        cases hConst.symm.trans hEq

/-- `inductive::uniform` (`inductive.rs:149-205`): an accepted walk of `e` under `depth` binders
certifies `Uniform` of its decoded term and keeps every pair of the seen set certified. -/
theorem uniform_sound {t : term.Terms} {ev : env.Environment}
    {names levels : Slice U32} {np : Usize} (hw : TermStoreWF t.scope) (hnp : np.val < 2 ^ 32) :
    ∀ (e depth : U32) (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher
        alloc.alloc.Global) res,
      inductive.uniform t ev e names levels np depth seen = Result.ok res → res.1 = .Ok () →
      ∀ (raw : RawTerm) (S : List (U32 × U32)), RawTermDenotes (termCell t.scope) e raw →
      SeenOK (termCell t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok false)) seen S →
      (∀ k ∈ S, ∀ r, RawTermDenotes (termCell t.scope) k.1 r → sizeOf raw < sizeOf r) →
      depth.val ≤ (stackIds S).card →
      Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok false)
        depth.val raw ∧
      SeenOK (termCell t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok false)) res.2 S := by
  partial_induct inductive.uniform
  intro loop ih e depth seen res h hres raw S hr hseen hS hdepth
  have hpushed := stackIds_push (d := depth) (stackId_absent hr hS)
  have childDepth : ∀ {i child}, RawTermDenotes (termCell t.scope) i child →
      sizeOf child < sizeOf raw → depth.val + 1 < 2 ^ 32 := by
    intro i child hchild hsize
    have room := stackIds_lt (stackId_absent hchild (stack_push (d := depth) hr hS hsize))
    omega
  beta_reduce at h
  simp only [← UniC.head.eq_def] at h
  obtain ⟨⟨b, seen1⟩, hins, h⟩ := bind_eq_ok h
  obtain ⟨hbt, hbf, hmem⟩ := seen_insert hins
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hb
    have hnew : SeenOK (termCell t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false))
        seen1 ((e, depth) :: S) := seenOK_insert hseen hmem
    obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
    obtain ⟨hargsOK, hfh, hfargs⟩ := terms_spine_spec hw.packed hw.extra hr hsp
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨scope, hscope, h⟩ := bind_eq_ok h
    cases Result.ok_injective hscope
    obtain ⟨nf, hnf, h⟩ := bind_eq_ok h
    generalize hSpine : (RawTerm.spine raw).1 = root at hfh
    obtain ⟨cell, hcf⟩ : ∃ cell, termCell t.scope f.val = some cell := by
      cases hfh <;> exact ⟨_, ‹_›⟩
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    have hhead := uniform_head hw hnp hargsOK hfargs hSpine hfh hcf hnf hs1
    rcases hhead with ⟨q, rfl, hq2, hq1⟩ | ⟨rfl, hnh⟩
    · simp only at h
      cases Result.ok_injective h
      have hp := hq1 hres
      refine ⟨hp, ?_⟩
      rw [hq2]
      exact seenOK_close hnew hr hp
    simp only at h
    obtain ⟨ne, hne, h⟩ := bind_eq_ok h
    obtain ⟨cell, hc⟩ : ∃ cell, termCell t.scope e.val = some cell := by
      cases hr <;> exact ⟨_, ‹_›⟩
    have hView := view_node_cell hw.packed hw.extra hne hc
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    cases ne with
    | App a b1 =>
      have hce := hc.trans (congrArg some hView)
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hce hr
      dsimp only at hs2
      obtain ⟨⟨r, seen3⟩, h1, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega)) (by omega)
      dsimp only at hs2
      obtain ⟨⟨r1, seen4⟩, h2, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r1 with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp)) (by omega)
      cases Result.ok_injective hs2
      cases Result.ok_injective h
      have hp := Uniform.app hnh ua ub
      exact ⟨hp, seenOK_close kb hr hp⟩
    | Lam a b1 =>
      have hce := hc.trans (congrArg some hView)
      obtain ⟨ra, rb, hraw, hra, hrb⟩ := raw_inv hce hr
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨r, seen3⟩, h1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega)) (by omega)
      dsimp only at h
      have hd1' : (depth.wrapping_add 1#u32).val = depth.val + 1 :=
        Leap.Refinement.Models.u32_wrapping_add_val depth 1#u32 (childDepth hrb (by simp))
      obtain ⟨⟨r1, seen4⟩, h2, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp)) (by omega)
      cases Result.ok_injective h
      rw [hd1'] at ub
      have hp := Uniform.lam ua ub
      exact ⟨hp, seenOK_close kb hr hp⟩
    | Pi a b1 =>
      have hce := hc.trans (congrArg some hView)
      obtain ⟨ra, rb, hraw, hra, hrb⟩ := raw_inv hce hr
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨⟨r, seen3⟩, h1, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega)) (by omega)
      dsimp only at h
      have hd1' : (depth.wrapping_add 1#u32).val = depth.val + 1 :=
        Leap.Refinement.Models.u32_wrapping_add_val depth 1#u32 (childDepth hrb (by simp))
      obtain ⟨⟨r1, seen4⟩, h2, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      cases r1 with
      | Err _ => cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp)) (by omega)
      cases Result.ok_injective h
      rw [hd1'] at ub
      have hp := Uniform.pi ua ub
      exact ⟨hp, seenOK_close kb hr hp⟩
    | Bound x =>
      have hce := hc.trans (congrArg some hView)
      have hraw : raw = .bound x.val := raw_inv hce hr
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact ⟨Uniform.bound, seenOK_close hnew hr Uniform.bound⟩
    | Free x =>
      have hce := hc.trans (congrArg some hView)
      have hraw : raw = .free x := raw_inv hce hr
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact ⟨Uniform.free, seenOK_close hnew hr Uniform.free⟩
    | «Sort» x =>
      have hce := hc.trans (congrArg some hView)
      have hraw : raw = .sort x := raw_inv hce hr
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact ⟨Uniform.sort, seenOK_close hnew hr Uniform.sort⟩
    | Const n _ =>
      obtain ⟨_, _, us, _, _, _, hEq, _⟩ := hView
      have hce := hc.trans (congrArg some hEq)
      have hraw : raw = .const n (UniverseArgs.toList us) := raw_inv hce hr
      subst hraw
      dsimp only at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      have hp : Uniform names.val levels.val np.val
          (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
          (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
          depth.val (.const n (UniverseArgs.toList us)) :=
        Uniform.const fun hn => by
          have := hnh n (UniverseArgs.toList us) (by simp [RawTerm.spine]) hn
          simp [RawTerm.spine] at this
      exact ⟨hp, seenOK_close hnew hr hp⟩
    | Let a b1 c =>
      have hce := hc.trans (congrArg some hView)
      obtain ⟨ra, rb, rc, rfl, hra, hrb, hrc⟩ := raw_inv hce hr
      dsimp only at hs2
      obtain ⟨⟨r, seen3⟩, h1, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp; omega)) (by omega)
      dsimp only at hs2
      obtain ⟨⟨r1, seen4⟩, h2, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r1 with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨ub, kb⟩ := ih _ _ _ _ h2 rfl rb _ hrb ka (stack_push hr hS (by simp; omega)) (by omega)
      dsimp only at hs2
      have hd1' : (depth.wrapping_add 1#u32).val = depth.val + 1 :=
        Leap.Refinement.Models.u32_wrapping_add_val depth 1#u32 (childDepth hrc (by simp))
      obtain ⟨⟨r2, seen5⟩, h3, hs2⟩ := bind_eq_ok hs2
      simp only [Aeneas.Std.uncurry_apply_pair] at hs2
      cases r2 with
      | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | Ok _ =>
      obtain ⟨uc, kc⟩ := ih _ _ _ _ h3 rfl rc _ hrc kb (stack_push hr hS (by simp)) (by omega)
      cases Result.ok_injective hs2
      cases Result.ok_injective h
      rw [hd1'] at uc
      have hp := Uniform.letE ua ub uc
      exact ⟨hp, seenOK_close kc hr hp⟩
    | Proj n2 i2 a =>
      have hce := hc.trans (congrArg some hView)
      obtain ⟨ra, rfl, hra⟩ := raw_inv hce hr
      dsimp only at hs2
      rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok] at hs2
      by_cases hn2 : n2 ∈ names.val
      · simp only [hn2, decide_true, ↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      · simp only [hn2, decide_false, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain ⟨⟨r, seen3⟩, h1, hs2⟩ := bind_eq_ok hs2
        simp only [Aeneas.Std.uncurry_apply_pair] at hs2
        cases r with
        | Err _ => cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
        | Ok _ =>
        obtain ⟨ua, ka⟩ := ih _ _ _ _ h1 rfl ra _ hra hnew (stack_push hr hS (by simp)) (by omega)
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        have hp := Uniform.proj (i := i2) hn2 ua
        exact ⟨hp, seenOK_close ka hr hp⟩
    | Nat =>
      obtain ⟨k, hEq⟩ := hView
      have hce := hc.trans (congrArg some hEq)
      have hraw : ∃ m, raw = .natLit m := ⟨_, raw_inv hce hr⟩
      obtain ⟨m, rfl⟩ := hraw
      dsimp only at hs2
      obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        have hp := Uniform.natLit (d := depth.val) (k := m) (names := names.val) (levels := levels.val)
          (np := np.val) (strOK := inductive.literal_has_occ ev
            (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false) hb1
        exact ⟨hp, seenOK_close hnew hr hp⟩
    | Str =>
      obtain ⟨k, hEq⟩ := hView
      have hce := hc.trans (congrArg some hEq)
      have hraw : ∃ m, raw = .strLit m := ⟨_, raw_inv hce hr⟩
      obtain ⟨m, rfl⟩ := hraw
      dsimp only at hs2
      obtain ⟨b1, hb1, hs2⟩ := bind_eq_ok hs2
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective h; cases hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
        cases Result.ok_injective h
        have hp := Uniform.strLit (d := depth.val) (s := m) (names := names.val) (levels := levels.val)
          (np := np.val) (natOK := inductive.literal_has_occ ev
            (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false) hb1
        exact ⟨hp, seenOK_close hnew hr hp⟩
  · rename_i hb
    cases Result.ok_injective h
    have hin := hbf (by simpa using hb)
    have hcert : Uniform names.val levels.val np.val
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = ok false)
        depth.val raw := by
      rcases hseen _ hin with ⟨r, hr', hp⟩ | hS'
      · rw [RawTermDenotes.functional hr hr']; exact hp
      · exact absurd (hS _ hS' raw hr) (Nat.lt_irrefl _)
    refine ⟨hcert, fun q hq => ?_⟩
    rcases (hmem q).mp hq with rfl | hq
    · exact hseen _ hin
    · exact hseen q hq
private theorem check_ctor_params_loop_ok {ps names levels : Slice U32} {inp : parse.Input} {np : Usize}
    {unsafe_ : Bool} (hw : TermStoreWF inp.t.scope) (hnp : np.val < 2 ^ 32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor)
      (seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      inductive.check_ctor_params_loop ps names levels iter inp np unsafe_ seen = Result.ok r → r = .Ok () →
      SeenOK (termCell inp.t.scope) (Uniform names.val levels.val np.val
        (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES) names
          = Result.ok false)
        (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
          names = Result.ok false)) seen ([] : List _) →
      (∀ c ∈ iter.slice.val.drop iter.i, ∃ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw) →
      ∀ c ∈ iter.slice.val.drop iter.i, c.d.unsafe_ = unsafe_ ∧ c.d.params.val = ps.val ∧ c.params = np ∧
        ∀ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw →
          Uniform names.val levels.val np.val
            (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
              names = Result.ok false)
            (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
              names = Result.ok false) 0 raw := by
  partial_induct inductive.check_ctor_params_loop
  intro loop ih iter seen r h hr hseen hdec c hc
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · unwind h
      cases Result.ok_injective h; cases hr
    rename_i hun
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · unwind h
      cases Result.ok_injective h; cases hr
    rename_i hbf
    split at h
    · unwind h
      cases Result.ok_injective h; cases hr
    rename_i hnpe
    obtain ⟨⟨r0, seen1⟩, hu, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases r0 with
    | Err _ => cases Result.ok_injective h; cases hr
    | Ok _ =>
    have hparams : (iter.slice[iter.i]'hlt).d.params.val = ps.val := by
      have := (vec_ne_u32 hb).not.mp (by simpa using hbf)
      simpa using this
    have hfacts : ∀ raw, RawTermDenotes (termCell inp.t.scope) (iter.slice[iter.i]'hlt).d.ty raw →
        Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            names = Result.ok false)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            names = Result.ok false) 0 raw := fun raw hraw =>
      (uniform_sound hw hnp _ _ _ _ hu rfl raw ([] : List _) hraw hseen (fun _ hk => by cases hk) (by simp [stackIds])).1
    have hseen1 := fun raw hraw =>
      (uniform_sound hw hnp _ _ _ _ hu rfl raw ([] : List _) hraw hseen
        (fun _ hk => by cases hk) (by simp [stackIds])).2
    rw [hdrop] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have h1 : (iter.slice[iter.i]'hlt).d.unsafe_ = unsafe_ := by simpa using hun
      have h2 : (iter.slice[iter.i]'hlt).params = np :=
        UScalar.eq_of_val_eq (by simpa using hnpe)
      exact ⟨h1, hparams, h2, hfacts⟩
    · have hseen1' : SeenOK (termCell inp.t.scope) (Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            names = Result.ok false)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            names = Result.ok false)) seen1 ([] : List _) := by
        obtain ⟨raw0, hraw0⟩ := hdec _ (by rw [hdrop]; exact .head _)
        exact hseen1 raw0 hraw0
      exact ih _ _ _ h hr hseen1' (fun c' hc' => hdec c' (by rw [hdrop]; exact List.mem_cons_of_mem _ (by simpa using hc')))
        c (by simpa using hc)
  · rename_i hge
    have : iter.slice.val.length ≤ iter.i := by simpa [Slice.len] using hge
    simp [List.drop_eq_nil_of_le this] at hc

/-- `inductive::check_ctor_params` (`inductive.rs:760-780`): every constructor of an accepted block
has the block's safety, universe parameters and parameter count, and its written type is uniform in
the block's types. -/
theorem check_ctor_params_sound {inp : parse.Input} {ctors : Slice inductive.Ctor} {ps names levels : Slice U32}
    {np : Usize} {unsafe_ : Bool} (hw : TermStoreWF inp.t.scope) (hnp : np.val < 2 ^ 32)
    (hdec : ∀ c ∈ ctors.val, ∃ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw)
    (h : inductive.check_ctor_params inp ctors ps np names levels unsafe_ = Result.ok (.Ok ())) :
    ∀ c ∈ ctors.val, c.d.unsafe_ = unsafe_ ∧ c.d.params.val = ps.val ∧ c.params = np ∧
      ∀ raw, RawTermDenotes (termCell inp.t.scope) c.d.ty raw →
        Uniform names.val levels.val np.val
          (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES)
            names = Result.ok false)
          (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
            names = Result.ok false) 0 raw := by
  unfold inductive.check_ctor_params at h
  obtain ⟨seen, hs, h⟩ := bind_eq_ok h
  obtain ⟨iter, hit, h⟩ := bind_eq_ok h
  have hnone : ∀ k, ¬ SetMem seen k := by
    simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hs
    unwind hs
    cases Result.ok_injective hs; simp [SetMem, KernelModel.FiniteMap.empty]
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  have hempty : SeenOK (termCell inp.t.scope) (Uniform names.val levels.val np.val
      (inductive.literal_has_occ inp.env (Array.to_slice term.NAT_LITERAL_NAMES) names
        = Result.ok false)
      (inductive.literal_has_occ inp.env (Array.to_slice term.STRING_LITERAL_NAMES)
        names = Result.ok false)) seen ([] : List _) := fun k hk => absurd hk (hnone k)
  intro c hc
  exact check_ctor_params_loop_ok hw hnp _ _ _ h rfl hempty (by simpa using hdec) c (by simpa using hc)


end Layered.Check
