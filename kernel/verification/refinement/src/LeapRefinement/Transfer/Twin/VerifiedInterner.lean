module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Host.Twin.Bodies.L000_10
public import LeapRefinement.Host.Twin.Bodies.L000_9
public import LeapRefinement.Host.Twin.Bodies.L001_8
public import LeapRefinement.Host.Twin.Bodies.L003_5
public import LeapRefinement.Host.Twin.Bodies.L034_0
public import LeapRefinement.Transfer.Twin.Storage
public import LeapRefinement.Transfer.Twin.Term
public import LeapRefinement.Terms.ArenaWF
public import LeapRefinement.Terms.MapBacking

/-! Transfers for the `verified_interner` sources. `Interner::get` looks in the `tail` map first and, on a
miss, reads through the `base` arena into the `Map` page store; its premise is the `FlatMapOK`-shaped
`hfm` that `Accessors.mapGet_…` takes, which is vacuous for never-flat maps. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Interner::get` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `tail` hash-map lookup, and on a miss the `base` deref and one
`Map::get`. -/
theorem verified_interner.Interner.get_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_10
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_10
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.get level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_10 at h
  unfold verified_interner.Interner.get
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
    subst hm'
    rw [hm, bind_ok]
    exact mapGet_Univ_U32_Blanket_PairUnivU32 hfm hq h
  | some val => exact (body_lift_ok h).1

/-- A returning pure run of `Interner::get` at the `U32`/`U32` instantiation (`TermHints`' interner) gives the
source equation: the `tail` hash-map lookup, and on a miss the `base` deref and one `Map::get`. No flat-base
premise is needed because `PairU32U32` decodes to `.fail .panic`. -/
theorem verified_interner.Interner.get_U32_src
    {self : verified_interner.Interner U32 U32} {key : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Twin.Bodies.L000_9
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Twin.Bodies.L000_9
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i2660750862.LeapRefinement.Host.Twin.Bodies.L000_9 at h
  unfold verified_interner.Interner.get
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
    subst hm'
    rw [hm, bind_ok]
    exact mapGet_U32_EqU32_Blanket_PairU32U32 hq h
  | some val => exact (body_lift_ok h).1

/-- A returning pure run of `Interner::insert` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `private` tail insert, or the `is_empty`/`leases` branches, the
last of which takes the exclusive borrow, inserts through `Map::insert` and puts it back. -/
theorem verified_interner.Interner.insert_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ} {value : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10
        self key value).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10
        self key value).entry q = ok (r, rest)) :
    verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key value = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10 at h
  unfold verified_interner.Interner.insert
  by_cases hp : self.private = true
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    simpa only [hp] using (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e, he, h⟩ := body_bind_lift_ok h
    rw [he, bind_ok]
    by_cases hb : e = true
    · replace h := (body_dite_pos hb).symm.trans h
      by_cases hl : self.leases > 0#usize
      · replace h := (body_dite_pos hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        simpa only [hp] using (body_lift_ok h).1
      · replace h := (body_dite_neg hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        obtain ⟨e1, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok e1 :=
          arc_exclusive_mut_transfer .levelInterner hq hex
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        obtain ⟨e2, mid2, hins, h⟩ := body_bind_ok h
        have hfm' : ∀ fm, (alloc.sync.Arc.deref e1.1).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
          rw [arc_exclusive_mut_fst hex']
          exact hfm
        have hins' : Kernel.storage.Map.insert level_ast.Univ.Insts.CoreHashHash
            level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
            level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
            e1.1 key value = ok e2 :=
          mapInsert_Univ_U32_PairUnivU32 hfm' hq1 hins
        rw [hex', bind_ok]
        change Std.bind (Kernel.storage.Map.insert level_ast.Univ.Insts.CoreHashHash
              level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
              level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
              e1.1 key value)
            (fun m1 => ok ({ base := e1.2 m1, tail := self.tail, «private» := false, leases := self.leases } : verified_interner.Interner level_ast.Univ U32)) = ok r
        rw [hins']
        rw [bind_ok]
        simpa only [hp] using (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simpa only [hp, hb] using (body_lift_ok h).1


/-- A returning pure run of `Interner::insert` at the `U32`/`U32` instantiation (`TermHints`' interner) gives
the source equation: the `private` tail insert, or the `is_empty`/`leases` branches, the last of which
takes the exclusive borrow, inserts through `Map::insert` and puts it back. No flat-base premise is
needed because `PairU32U32` decodes to `.fail .panic`. -/
theorem verified_interner.Interner.insert_U32_src
    {self : verified_interner.Interner U32 U32} {key : U32} {value : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : verified_interner.Interner U32 U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_9
        self key value).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_9
        self key value).entry q = ok (r, rest)) :
    verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self key value = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.insert.i255101086.LeapRefinement.Host.Twin.Bodies.L000_9 at h
  unfold verified_interner.Interner.insert
  by_cases hp : self.private = true
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    simpa only [hp] using (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e, he, h⟩ := body_bind_lift_ok h
    rw [he, bind_ok]
    by_cases hb : e = true
    · replace h := (body_dite_pos hb).symm.trans h
      by_cases hl : self.leases > 0#usize
      · replace h := (body_dite_pos hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        simpa only [hp] using (body_lift_ok h).1
      · replace h := (body_dite_neg hl).symm.trans h
        simp only [hb, hl, ↓reduceIte]
        obtain ⟨e1, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok e1 :=
          arc_exclusive_mut_transfer .hintMap hq hex
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        obtain ⟨e2, mid2, hins, h⟩ := body_bind_ok h
        have hins' : Kernel.storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
            PairU32U32.Insts.Leap_kernelStoragePageRecord e1.1 key value = ok e2 :=
          mapInsert_U32_EqU32_CloneU32_PairU32U32 hq1 hins
        rw [hex', bind_ok]
        change Std.bind (Kernel.storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
              U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
              PairU32U32.Insts.Leap_kernelStoragePageRecord e1.1 key value)
            (fun m1 => ok ({ base := e1.2 m1, tail := self.tail, «private» := false, leases := self.leases } : verified_interner.Interner U32 U32)) = ok r
        rw [hins']
        rw [bind_ok]
        simpa only [hp] using (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simpa only [hp, hb] using (body_lift_ok h).1

/-- A returning pure run of `verified_level_store::intern` on a cursor of legal replies gives the source
equation. -/
theorem verified_level_store.intern_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.intern source hints node).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.intern source hints node).entry q =
        ok (r, rest)) :
    verified_level_store.intern source hints node = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.intern.eq_body] at h
  unfold verified_level_store.intern
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  obtain ⟨a_1, hf, h⟩ := body_bind_lift_ok h
  rw [hf, bind_ok]
  by_cases hc : a_1 = true
  · replace h := (body_dite_pos hc).symm.trans h
    simp only [hc, ↓reduceIte]
    obtain ⟨a_2, mid, hg, h⟩ := body_bind_ok h
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    have hg' := verified_interner.Interner.get_src hfm hq hg
    rw [hg', bind_ok]
    cases a_2 with
    | none =>
      dsimp only at h ⊢
      obtain ⟨a_3, ha3, hk⟩ := body_bind_lift_ok h
      obtain rfl : a_3 = Sum.inl () := (Result.ok_injective ha3).symm
      rw [bind_ok]
      dsimp only at hk ⊢
      by_cases hm : a = Aeneas.Std.core.num.Usize.MAX
      · replace hk := (body_dite_pos hm).symm.trans hk
        simp only [hm, ↓reduceIte]
        obtain ⟨hv, -⟩ := body_lift_ok hk
        exact hv
      · replace hk := (body_dite_neg hm).symm.trans hk
        simp only [hm, ↓reduceIte]
        obtain ⟨a_4, h4, hk⟩ := body_bind_lift_ok hk
        rw [h4, bind_ok]
        by_cases hgt : a > a_4
        · replace hk := (body_dite_pos hgt).symm.trans hk
          simp only [hgt, ↓reduceIte]
          obtain ⟨hv, -⟩ := body_lift_ok hk
          exact hv
        · replace hk := (body_dite_neg hgt).symm.trans hk
          simp only [hgt, ↓reduceIte]
          obtain ⟨a_5, h5, hk⟩ := body_bind_lift_ok hk
          rw [h5, bind_ok]
          obtain ⟨a_6, h6, hk⟩ := body_bind_lift_ok hk
          rw [h6, bind_ok]
          obtain ⟨a_7, mid3, hi, hk⟩ := body_bind_ok hk
          have hi' := verified_interner.Interner.insert_src hfm hq1 hi
          rw [hi', bind_ok]
          obtain ⟨hv, -⟩ := body_lift_ok hk
          exact hv
    | some val =>
      dsimp only at h ⊢
      obtain ⟨x1, midA, hx1, hk⟩ := body_bind_ok h
      obtain ⟨a_3, ha3, hx1⟩ := body_bind_lift_ok hx1
      rw [ha3, bind_ok]
      obtain ⟨a_4, mid2, ht, hx1⟩ := body_bind_ok hx1
      obtain ⟨u2, hu2⟩ := body_prefix _ _ ht
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
      have ht' : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord source a_3
          = ok a_4 :=
        arena_try_get_transfer .Univ hw.base hq1 ht
      rw [ht', bind_ok]
      obtain ⟨hv, hrest⟩ := body_lift_ok hx1
      subst hrest
      rw [hv, bind_ok]
      cases x1 with
      | inl v =>
        dsimp only at hk ⊢
        by_cases hm : a = Aeneas.Std.core.num.Usize.MAX
        · replace hk := (body_dite_pos hm).symm.trans hk
          simp only [hm, ↓reduceIte]
          obtain ⟨hv2, -⟩ := body_lift_ok hk
          exact hv2
        · replace hk := (body_dite_neg hm).symm.trans hk
          simp only [hm, ↓reduceIte]
          obtain ⟨a_5, h5, hk⟩ := body_bind_lift_ok hk
          rw [h5, bind_ok]
          by_cases hgt : a > a_5
          · replace hk := (body_dite_pos hgt).symm.trans hk
            simp only [hgt, ↓reduceIte]
            obtain ⟨hv2, -⟩ := body_lift_ok hk
            exact hv2
          · replace hk := (body_dite_neg hgt).symm.trans hk
            simp only [hgt, ↓reduceIte]
            obtain ⟨a_6, h6, hk⟩ := body_bind_lift_ok hk
            rw [h6, bind_ok]
            obtain ⟨a_7, h7, hk⟩ := body_bind_lift_ok hk
            rw [h7, bind_ok]
            obtain ⟨a_8, mid4, hi, hk⟩ := body_bind_ok hk
            have hi' := verified_interner.Interner.insert_src hfm hq2 hi
            rw [hi', bind_ok]
            obtain ⟨hv2, -⟩ := body_lift_ok hk
            exact hv2
      | inr v =>
        dsimp only at hk ⊢
        obtain ⟨hv2, -⟩ := body_lift_ok hk
        exact hv2
  · replace h := (body_dite_neg hc).symm.trans h
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv

/-- A returning pure run of `verified_level_store::make_max` on a cursor of legal replies gives the source
equation. The three zero/equal cases lift; the general case interns the `Max` node. -/
theorem verified_level_store.make_max_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.make_max source hints a b).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.make_max source hints a b).entry q =
        ok (r, rest)) :
    verified_level_store.make_max source hints a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.make_max.eq_body] at h
  unfold verified_level_store.make_max
  by_cases h1 : a = 0#u32
  · replace h := (body_dite_pos h1).symm.trans h
    simp only [h1, ↓reduceIte]
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv
  · replace h := (body_dite_neg h1).symm.trans h
    simp only [h1, ↓reduceIte]
    by_cases h2 : a = b
    · replace h := (body_dite_pos h2).symm.trans h
      simp only [h2, ↓reduceIte]
      obtain ⟨hv, -⟩ := body_lift_ok h
      exact hv
    · replace h := (body_dite_neg h2).symm.trans h
      simp only [h2, ↓reduceIte]
      by_cases h3 : b = 0#u32
      · replace h := (body_dite_pos h3).symm.trans h
        simp only [h3, ↓reduceIte]
        obtain ⟨hv, -⟩ := body_lift_ok h
        exact hv
      · replace h := (body_dite_neg h3).symm.trans h
        simp only [h3, ↓reduceIte]
        exact verified_level_store.intern_src hw hfm hq h

/-- A returning pure run of `verified_level_store::make_imax` on a cursor of legal replies gives the source
equation. The three trivial cases lift; otherwise the positivity of the right operand picks `make_max` or
a direct `IMax` intern. -/
theorem verified_level_store.make_imax_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option U32 × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax source hints a b).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax source hints a b).entry q =
        ok (r, rest)) :
    verified_level_store.make_imax source hints a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.make_imax.eq_body] at h
  unfold verified_level_store.make_imax
  by_cases h1 : b = 0#u32
  · replace h := (body_dite_pos h1).symm.trans h
    simp only [h1, ↓reduceIte]
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv
  · replace h := (body_dite_neg h1).symm.trans h
    simp only [h1, ↓reduceIte]
    by_cases h2 : a = 0#u32
    · replace h := (body_dite_pos h2).symm.trans h
      simp only [h2, ↓reduceIte]
      obtain ⟨hv, -⟩ := body_lift_ok h
      exact hv
    · replace h := (body_dite_neg h2).symm.trans h
      simp only [h2, ↓reduceIte]
      by_cases h3 : a = b
      · replace h := (body_dite_pos h3).symm.trans h
        simp only [h3, ↓reduceIte]
        obtain ⟨hv, -⟩ := body_lift_ok h
        exact hv
      · replace h := (body_dite_neg h3).symm.trans h
        simp only [h3, ↓reduceIte]
        obtain ⟨a_1, mid, hd, h⟩ := body_bind_ok h
        obtain ⟨u, hu⟩ := body_prefix _ _ hd
        have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
        have hd' := verified_universe.definitely_positive_src hw hq hd
        rw [hd', bind_ok]
        by_cases h4 : a_1 = true
        · replace h := (body_dite_pos h4).symm.trans h
          simp only [h4, ↓reduceIte]
          exact verified_level_store.make_max_src hw hfm hq1 h
        · replace h := (body_dite_neg h4).symm.trans h
          simp only [h4]
          exact verified_level_store.intern_src hw hfm hq1 h

/-- A returning pure run of `term::Universes::imax` on a cursor of legal replies gives the source equation.
One `make_imax` call, then a site-free `Option::expect` and the record rebuild. -/
theorem term.Universes.imax_src
    {self : term.Universes} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.imax self a b).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.imax self a b).entry q = ok (r, rest)) :
    term.Universes.imax self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.imax.eq_body] at h
  unfold term.Universes.imax
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  obtain ⟨u, hu⟩ := body_prefix _ _ hm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  have hm' := verified_level_store.make_imax_src hw hfm hq hm
  rw [hm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `term::Universes::level` on a cursor of legal replies gives the source equation.
One `intern` call, then a site-free `Option::expect` and the record rebuild. -/
theorem term.Universes.level_src
    {self : term.Universes} {n : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.level self n).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.level self n).entry q = ok (r, rest)) :
    term.Universes.level self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.level.eq_body] at h
  unfold term.Universes.level
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  obtain ⟨u, hu⟩ := body_prefix _ _ hm
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  have hm' := verified_level_store.intern_src hw hfm hq hm
  rw [hm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `term::Universes::succ` on a cursor of legal replies gives the source equation.
It is `Universes::level` on the `Succ` node. -/
theorem term.Universes.succ_src
    {self : term.Universes} {a : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.succ self a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.succ self a).entry q = ok (r, rest)) :
    term.Universes.succ self a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.succ.eq_body] at h
  unfold term.Universes.succ
  exact term.Universes.level_src hw hfm hq h

open Aeneas.Std Result Leap.Host in
/-- The default interner's base map has no flat image, so its `FlatBaseOK` premise is vacuous. -/
theorem interner_default_flat {K V : Type} {i : verified_interner.Interner K V}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default K V = ok i) :
    (alloc.sync.Arc.deref i.base).flat = none := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨ht, hh, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.sync.Arc.new at ha
  simp only [lift] at ha
  cases Result.ok_injective ha
  unfold storage.Map.Insts.CoreDefaultDefault.default at hm
  obtain ⟨m1, hm1, hm⟩ := bind_eq_ok hm
  obtain ⟨m2, hm2, hm⟩ := bind_eq_ok hm
  cases Result.ok_injective hm
  simp only [alloc.sync.Arc.deref]

/-- A returning pure run of `Term::Universes::default` on a cursor of legal replies gives the source
equation. It defaults the arena and interner, then interns `Zero` in them; both defaults are well formed
(the arena by `arena_default_wf`, the interner's map having no flat image). -/
theorem term.Universes.Insts.CoreDefaultDefault.default_src {own : Option InputId}
    {q rest : Cursor pureSignature} {r : term.Universes}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default).entry q =
        ok (r, rest)) :
    term.Universes.Insts.CoreDefaultDefault.default = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.Insts.CoreDefaultDefault.default.eq_body] at h
  unfold term.Universes.Insts.CoreDefaultDefault.default
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  obtain ⟨a_1, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨m, mid, hm, h⟩ := body_bind_ok h
  have hw : ArenaWF a := arena_default_wf ha
  have hfm : ∀ fm, (alloc.sync.Arc.deref a_1.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries := by
    intro fm hf
    rw [interner_default_flat h1] at hf
    cases hf
  have hm' := term.Universes.level_src hw hfm hq hm
  rw [hm', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `term::Universes::max` on a cursor of legal replies gives the source equation: the
maximum is built by `verified_level_store::make_max` on the levels arena and the universe interner, and the
representation is checked with `Option::expect`; the record is rebuilt site-free. -/
theorem term.Universes.max_src {self : term.Universes} {a b : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × term.Universes}
    (hw : ArenaWF self.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.max self a b).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.max self a b).entry q = ok (r, rest)) :
    term.Universes.max self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.max.eq_body] at h
  unfold term.Universes.max
  obtain ⟨⟨o, a1, i⟩, mid, hmk, h⟩ := body_bind_ok h
  have hmk' : verified_level_store.make_max self.levels self.map a b = ok (o, a1, i) :=
    verified_level_store.make_max_src hw hfm hq hmk
  rw [hmk', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `verified_arena::Arena::drain_from` on the level arena gives the source
equation. The slow path takes an exclusive borrow of `self.base` and writes back whether or not
`can_rewind` holds, so no arena backing premise is needed. -/
theorem verified_arena.Arena.drain_from.i1000815313_src
    {self : verified_arena.Arena level_ast.Univ} {n : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option (alloc.vec.Vec level_ast.Univ) × verified_arena.Arena level_ast.Univ}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8
        self n).eval
      (Leap.Host.Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8
        self n).entry q = ok (r, rest)) :
    verified_arena.Arena.drain_from self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_arena.Arena.drain_from.i1000815313.LeapRefinement.Host.Twin.Bodies.L001_8.eq_body] at h
  unfold verified_arena.Arena.drain_from
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of hb).trans ?_
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  refine (bind_ok_of hi).trans ?_
  by_cases hge : n >= i
  · rw [ite_eq_left hge]
    exact (body_lift_ok ((body_dite_pos hge).symm.trans h)).1
  · rw [ite_eq_right hge]
    replace h := (body_dite_neg hge).symm.trans h
    by_cases hp : self.private = true
    · rw [ite_eq_left hp]
      exact (body_lift_ok ((body_dite_pos hp).symm.trans h)).1
    · rw [ite_eq_right hp]
      replace h := (body_dite_neg hp).symm.trans h
      obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
      rw [hb1, bind_ok]
      by_cases hemp : b1 = true
      · rw [ite_eq_left hemp]
        replace h := (body_dite_pos hemp).symm.trans h
        by_cases hl : self.leases > 0#usize
        · rw [ite_eq_left hl]
          exact (body_lift_ok ((body_dite_pos hl).symm.trans h)).1
        · rw [ite_eq_right hl]
          replace h := (body_dite_neg hl).symm.trans h
          obtain ⟨a, _, hex, h⟩ := body_bind_ok h
          rw [arc_exclusive_mut_transfer .levelBase hq hex, bind_ok]
          exact (body_lift_ok h).1
      · rw [ite_eq_right hemp]
        exact (body_lift_ok ((body_dite_neg hemp).symm.trans h)).1

/-- A returning pure run of `Interner::remove` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation. -/
theorem verified_interner.Interner.remove.i704839353_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_10
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_10
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.remove level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body] at h
  unfold verified_interner.Interner.remove
  obtain ⟨⟨o, hm⟩, hrm, h⟩ := body_bind_lift_ok h
  rw [hrm, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  dsimp only at h ⊢
  by_cases h1 : core.option.Option.is_some o = true
  · rw [ite_eq_left h1]
    exact (body_lift_ok ((body_dite_pos h1).symm.trans h)).1
  · rw [ite_eq_right h1]
    replace h := (body_dite_neg h1).symm.trans h
    by_cases h2 : self.private = true
    · rw [ite_eq_left h2]
      exact (body_lift_ok ((body_dite_pos h2).symm.trans h)).1
    · rw [ite_eq_right h2]
      replace h := (body_dite_neg h2).symm.trans h
      by_cases h3 : self.leases > 0#usize
      · rw [ite_eq_left h3]
        exact (body_lift_ok ((body_dite_pos h3).symm.trans h)).1
      · rw [ite_eq_right h3]
        replace h := (body_dite_neg h3).symm.trans h
        obtain ⟨⟨m, back⟩, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok (m, back) :=
          arc_exclusive_mut_transfer .levelInterner hq hex
        rw [hex', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at h ⊢
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        have hfm' : ∀ fm, m.flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
          have hfst : m = self.base := arc_exclusive_mut_fst hex'
          rw [hfst]
          exact hfm
        obtain ⟨a2, _, hrem, h⟩ := body_bind_ok h
        have hrem' : storage.Map.remove level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
            level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
            PairUnivU32.Insts.Leap_kernelStoragePageRecord m key = ok a2 :=
          storage.Map.remove.i3869475355_src hfm' hq1 hrem
        rw [hrem', bind_ok]
        exact (body_lift_ok h).1

/-- A returning pure run of `Interner::remove_exact` at the `U32`/`U32` hint-interner instantiation on a
cursor of legal replies gives the source equation. No flat-base premise is needed because `PairU32U32`
decodes to `.fail .panic`. -/
theorem verified_interner.Interner.remove_exact.i1859673287_src
    {self : verified_interner.Interner U32 U32} {key : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × verified_interner.Interner U32 U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_9
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_9
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.remove_exact U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.remove_exact.i1859673287.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body] at h
  unfold verified_interner.Interner.remove_exact
  obtain ⟨s, mid1, hs, h⟩ := body_bind_ok h
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hs
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
  refine (bind_ok_of (a := s) ?_).trans ?_
  · by_cases hp : self.private = true
    · rw [ite_eq_left hp]
      exact (body_lift_ok ((body_dite_pos hp).symm.trans hs)).1
    · rw [ite_eq_right hp]
      replace hs := (body_dite_neg hp).symm.trans hs
      by_cases hl : self.leases = 0#usize
      · rw [ite_eq_left hl]
        replace hs := (body_dite_pos hl).symm.trans hs
        obtain ⟨⟨_, hm⟩, hrm, hs⟩ := body_bind_lift_ok hs
        rw [hrm, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at hs ⊢
        obtain ⟨⟨m, back⟩, mid2, hex, hs⟩ := body_bind_ok hs
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok (m, back) :=
          arc_exclusive_mut_transfer .hintMap hq hex
        rw [hex', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at hs ⊢
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hex
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq)
        obtain ⟨a2, _, hrem, hs⟩ := body_bind_ok hs
        have hrem' : storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
            PairU32U32.Insts.Leap_kernelStoragePageRecord m key = ok a2 :=
          storage.Map.remove.i457470440_src hq2 hrem
        rw [hrem', bind_ok]
        exact (body_lift_ok hs).1
      · rw [ite_eq_right hl]
        exact (body_lift_ok ((body_dite_neg hl).symm.trans hs)).1
  · cases s with
    | inr val => exact (body_lift_ok h).1
    | inl _ =>
      obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
      have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
      subst hm'
      rw [hm, bind_ok]
      obtain ⟨o, _, hget, h⟩ := body_bind_ok h
      rw [mapGet_U32_EqU32_Blanket_PairU32U32 hq1 hget, bind_ok]
      exact (body_lift_ok h).1

/-- A returning pure run of `verified_level_store::rewind_loop` on a cursor of legal replies gives the
source equation. Each iteration removes a drained universe node from the interner while preserving its
flat backing map. -/
theorem verified_level_store.rewind_loop_src
    {hints : verified_interner.Interner level_ast.Univ U32}
    {removed : alloc.vec.Vec level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.rewind_loop hints removed).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.rewind_loop hints removed).entry q =
        ok (r, rest)) :
    verified_level_store.rewind_loop hints removed = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.rewind_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : verified_interner.Interner level_ast.Univ U32 × alloc.vec.Vec level_ast.Univ)
      (q' : Cursor pureSignature) (r' : verified_interner.Interner level_ast.Univ U32) _ =>
      (∀ fm, (alloc.sync.Arc.deref p.1.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) q' →
      verified_level_store.rewind_loop p.1 p.2 = ok r')
    _ ?_ () (hints, removed) q r rest h hfm hq
  intro _ ⟨hints', removed'⟩ _ ih q' r' mid' hrun hfm' hq'
  rw [verified_level_store.rewind_loop.eq_def]
  obtain ⟨b, hb, hrun⟩ := bind_lift_ok hrun
  rw [hb, bind_ok]
  by_cases hemp : b = true
  · rw [ite_eq_left hemp]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos hemp).symm.trans hrun)).1
  · rw [ite_eq_right hemp]
    replace hrun := (evalWith_dite_neg hemp).symm.trans hrun
    obtain ⟨⟨o, removed1⟩, hpop, hrun⟩ := bind_lift_ok hrun
    rw [hpop, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    dsimp only at hrun ⊢
    obtain ⟨node, hunw, hrun⟩ := bind_lift_ok hrun
    rw [hunw, bind_ok]
    obtain ⟨⟨b1, hints1⟩, mid1, hrem, hrun⟩ := bind_body_ok hrun
    have hrem' : verified_interner.Interner.remove level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
        level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
        hints' node = ok (b1, hints1) :=
      verified_interner.Interner.remove.i704839353_src hfm' hq' hrem
    rw [hrem', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    dsimp only at hrun ⊢
    have hflat1 := interner_remove_flat hrem'
    have hfm1 : ∀ fm, (alloc.sync.Arc.deref hints1.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      fun fm hf => hfm' fm (hflat1 ▸ hf)
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hrem
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq')
    exact ih () (hints1, removed1) mid1 r' mid' (MBody.evalWith_call_ok hrun) hfm1 hq1

/-- A returning pure run of `verified_level_store::rewind` on a cursor of legal replies gives the source
equation: it drains the level arena and, when elements were drained, removes them from the universe
interner. -/
theorem verified_level_store.rewind_src
    {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {length : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × verified_arena.Arena level_ast.Univ ×
      verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_level_store.rewind source hints length).eval
      (Leap.Host.Twin.Body.Kernel.verified_level_store.rewind source hints length).entry q =
        ok (r, rest)) :
    verified_level_store.rewind source hints length = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_level_store.rewind.eq_body] at h
  unfold verified_level_store.rewind
  obtain ⟨⟨o, source1⟩, mid1, hdr, h⟩ := body_bind_ok h
  have hdr' : verified_arena.Arena.drain_from source length = ok (o, source1) :=
    verified_arena.Arena.drain_from.i1000815313_src hq hdr
  rw [hdr', bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  dsimp only at h ⊢
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hdr
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
  cases o with
  | none => exact (body_lift_ok h).1
  | some removed =>
    dsimp only
    obtain ⟨hints1, _, hloop, h⟩ := body_bind_ok h
    rw [verified_level_store.rewind_loop_src hfm hq1 hloop, bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `term::Universes::rewind` on a cursor of legal replies gives the source
equation, keeping the `massert` on the rewind status flag. -/
theorem term.Universes.rewind_src {self : term.Universes} {len : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : term.Universes}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.rewind self len).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.rewind self len).entry q = ok (r, rest)) :
    term.Universes.rewind self len = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.rewind.eq_body] at h
  unfold term.Universes.rewind
  obtain ⟨⟨b, a, i⟩, _, hrew, h⟩ := body_bind_ok h
  rw [verified_level_store.rewind_src hfm hq hrew, bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Interner::freeze_loop` at the `U32`/`U32` hint-interner instantiation gives the
source equation. No flat-base premise is needed because `PairU32U32` decodes to `.fail .panic`, so no legal
returning run can reach a `pagesGet` read during `Map::insert`. -/
theorem verified_interner.Interner.freeze_loop.i3348346675_src
    {hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {b : Bool} {i : Usize} {base : storage.Map U32 U32} {remaining : Usize}
    {entries : std.collections.hash.map.Iter U32 U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : storage.Map U32 U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze_loop.i3348346675.LeapRefinement.Host.Twin.Bodies.L003_5
        hm b i base remaining entries).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze_loop.i3348346675.LeapRefinement.Host.Twin.Bodies.L003_5
        hm b i base remaining entries).entry q = ok (r, rest)) :
    verified_interner.Interner.freeze_loop U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord hm b i base remaining entries = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze_loop.i3348346675.LeapRefinement.Host.Twin.Bodies.L003_5.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        Bool × Usize × storage.Map U32 U32 × Usize × std.collections.hash.map.Iter U32 U32)
      (q' : Cursor pureSignature) (r' : storage.Map U32 U32) _ =>
      AllReplies (LegalReply pureClosures own) q' →
      verified_interner.Interner.freeze_loop U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2 = ok r')
    _ ?_ () (hm, b, i, base, remaining, entries) q r rest h hq
  intro _ ⟨hm', b', i', base', rem', ent'⟩ _ ih q' r' mid' hrun hq'
  rw [verified_interner.Interner.freeze_loop.eq_def]
  obtain ⟨s, mid1, hs, hrun⟩ := MBody.evalWith_bind_ok hrun
  dsimp only at hs hrun ⊢
  by_cases hrem : rem' > 0#usize
  · rw [ite_eq_left hrem]
    replace hs := (evalWith_dite_pos hrem).symm.trans hs
    obtain ⟨⟨o, ent1⟩, hnext, hs⟩ := bind_lift_ok hs
    rw [hnext, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    dsimp only at hs ⊢
    cases o with
    | none =>
      have hs' := (MBody.evalWith_lift_ok hs).1
      rw [hs', bind_ok]
      have hsVal : s = Sum.inl () := (Result.ok_injective hs').symm
      subst hsVal
      exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨key, value⟩ := val
      simp only [Aeneas.Std.uncurry_apply_pair]
      dsimp only at hs ⊢
      obtain ⟨t, ht, hs⟩ := bind_lift_ok hs
      rw [ht, bind_ok]
      obtain ⟨base1, mid2, hins, hs⟩ := bind_body_ok hs
      have hins' : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32.cloneInst
          PairU32U32.Insts.Leap_kernelStoragePageRecord base' key t = ok base1 :=
        mapInsert_U32_EqU32_cloneInst_CopyU32_PairU32U32 hq' hins
      rw [hins', bind_ok]
      have hs' := (MBody.evalWith_lift_ok hs).1
      rw [hs', bind_ok]
      obtain ⟨rem1, hsub, hsEq⟩ := bind_eq_ok hs'
      have hsVal : s = Sum.inr (hm', b', i', base1, rem1, ent1) := (Result.ok_injective hsEq).symm
      subst hsVal
      dsimp only at hrun ⊢
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hins
      have hmidEq : mid1 = mid2 := (MBody.evalWith_lift_ok hs).2
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
        rw [hmidEq]
        exact allReplies_suffix (hu2 ▸ hq')
      exact ih () (hm', b', i', base1, rem1, ent1) mid1 r' mid' (MBody.evalWith_call_ok hrun) hq1
  · rw [ite_eq_right hrem]
    replace hs := (evalWith_dite_neg hrem).symm.trans hs
    have hs' := (MBody.evalWith_lift_ok hs).1
    rw [hs', bind_ok]
    have hsVal : s = Sum.inl () := (Result.ok_injective hs').symm
    subst hsVal
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `Interner::freeze` at the `U32`/`U32` hint-interner instantiation gives the source
equation: on a non-empty, non-private, unleased interner it borrows `self.base` exclusively, drains `self.tail`
into it via `freeze_loop`, and restores the base while resetting `tail`. No flat-base premise is needed because
`PairU32U32` decodes to `.fail .panic`. -/
theorem verified_interner.Interner.freeze.i1696678116_src
    {self : verified_interner.Interner U32 U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × verified_interner.Interner U32 U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Twin.Bodies.L003_5
        self).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Twin.Bodies.L003_5
        self).entry q = ok (r, rest)) :
    verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze.i1696678116.LeapRefinement.Host.Twin.Bodies.L003_5.eq_body] at h
  unfold verified_interner.Interner.freeze
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  rw [hb, bind_ok]
  by_cases hemp : b = true
  · rw [ite_eq_left hemp]
    exact (body_lift_ok ((body_dite_pos hemp).symm.trans h)).1
  · rw [ite_eq_right hemp]
    replace h := (body_dite_neg hemp).symm.trans h
    by_cases hp : self.private = true
    · rw [ite_eq_left hp]
      exact (body_lift_ok ((body_dite_pos hp).symm.trans h)).1
    · rw [ite_eq_right hp]
      replace h := (body_dite_neg hp).symm.trans h
      by_cases hl : self.leases > 0#usize
      · rw [ite_eq_left hl]
        exact (body_lift_ok ((body_dite_pos hl).symm.trans h)).1
      · rw [ite_eq_right hl]
        replace h := (body_dite_neg hl).symm.trans h
        obtain ⟨⟨base, back⟩, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok (base, back) :=
          arc_exclusive_mut_transfer .hintMap hq hex
        rw [hex', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at h ⊢
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
        rw [hrem, bind_ok]
        obtain ⟨ent, hent, h⟩ := body_bind_lift_ok h
        rw [hent, bind_ok]
        obtain ⟨base1, _, hloop, h⟩ := body_bind_ok h
        rw [verified_interner.Interner.freeze_loop.i3348346675_src hq1 hloop, bind_ok]
        exact (body_lift_ok h).1

/-- A returning pure run of `term.Terms.succ` on a cursor of legal replies gives the source equation by
delegating to `term.Universes.succ_src` and re-wrapping the updated universe store. -/
theorem term.Terms.succ_src {self : term.Terms} {a : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (hw : ArenaWF self.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.u.map.base).flat = some fm →
      FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.succ self a).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.succ self a).entry q = ok (r, rest)) :
    term.Terms.succ self a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Terms.succ.eq_body] at h
  rw [term.Terms.succ.eq_def]
  obtain ⟨⟨_, _⟩, _, hsucc, h⟩ := body_bind_ok h
  rw [term.Universes.succ_src hw hfm hq hsucc, bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `term.Terms.max` on a cursor of legal replies gives the source equation by
delegating to `term.Universes.max_src` and re-wrapping the updated universe store. -/
theorem term.Terms.max_src {self : term.Terms} {a b : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × term.Terms}
    (hw : ArenaWF self.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.u.map.base).flat = some fm →
      FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Terms.max self a b).eval
      (Leap.Host.Twin.Body.Kernel.term.Terms.max self a b).entry q = ok (r, rest)) :
    term.Terms.max self a b = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Terms.max.eq_body] at h
  rw [term.Terms.max.eq_def]
  obtain ⟨⟨_, _⟩, _, hmax, h⟩ := body_bind_ok h
  rw [term.Universes.max_src hw hfm hq hmax, bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `Interner::freeze_loop` at the `level_ast.Univ`/`U32` level-interner
instantiation gives the source equation. Each iteration inserts one tail entry into `base` and
transports the guarded flat-map invariant via `map_insert_flat`. -/
theorem verified_interner.Interner.freeze_loop.i3739530747_src
    {hm : std.collections.hash.map.HashMap level_ast.Univ U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {b : Bool} {i : Usize} {base : storage.Map level_ast.Univ U32} {rem : Usize}
    {iter : std.collections.hash.map.Iter level_ast.Univ U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : storage.Map level_ast.Univ U32}
    (hfm : ∀ fm, base.flat = some fm →
      FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze_loop.i3739530747.LeapRefinement.Host.Twin.Bodies.L000_10
        hm b i base rem iter).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze_loop.i3739530747.LeapRefinement.Host.Twin.Bodies.L000_10
        hm b i base rem iter).entry q = ok (r, rest)) :
    verified_interner.Interner.freeze_loop level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreMarkerCopy core.clone.CloneU32
      PairUnivU32.Insts.Leap_kernelStoragePageRecord hm b i base rem iter = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze_loop.i3739530747.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body] at h
  let spec : (u : Unit) →
      (std.collections.hash.map.HashMap level_ast.Univ U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        Bool × Usize × storage.Map level_ast.Univ U32 × Usize ×
        std.collections.hash.map.Iter level_ast.Univ U32) →
      Cursor pureSignature → storage.Map level_ast.Univ U32 → Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      (∀ fm, p.2.2.2.1.flat = some fm →
        FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) q →
      verified_interner.Interner.freeze_loop level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
        level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreMarkerCopy core.clone.CloneU32
        PairUnivU32.Insts.Leap_kernelStoragePageRecord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (hm, b, i, base, rem, iter) q r rest h hfm hq
  intro _ ⟨hm', b', i', base', rem', iter'⟩ callCore ih q' w' mid' hrun hfm' hq'
  dsimp only at hrun hfm' ⊢
  rw [verified_interner.Interner.freeze_loop.eq_def]
  obtain ⟨s, midS, hs, hrun⟩ := MBody.evalWith_bind_ok hrun
  by_cases hgt : rem' > 0#usize
  · rw [ite_eq_left hgt]
    replace hs := (evalWith_dite_pos hgt).symm.trans hs
    obtain ⟨⟨o, iter1⟩, hnext, hs⟩ := bind_lift_ok hs
    rw [hnext, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases o with
    | none =>
      dsimp only at hs ⊢
      obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
      have hsVal : s = Sum.inl () := (Result.ok_injective hs').symm
      subst hsVal
      simp only [bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      dsimp only at hs ⊢
      obtain ⟨key, value⟩ := val
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨v1, hv1, hs⟩ := bind_lift_ok hs
      rw [hv1, bind_ok]
      obtain ⟨base1, mid1, hins, hs⟩ := bind_body_ok hs
      have hins' : storage.Map.insert level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
          level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreMarkerCopy.cloneInst
          PairUnivU32.Insts.Leap_kernelStoragePageRecord base' key v1 = ok base1 :=
        mapInsert_Univ_U32_PairUnivU32 hfm' hq' hins
      rw [hins', bind_ok]
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hins
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq')
      have hflat1 : base1.flat = base'.flat := map_insert_flat hins'
      have hfm1 : ∀ fm, base1.flat = some fm →
          FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries := by
        intro fm hf; exact hfm' fm (hflat1 ▸ hf)
      obtain ⟨hs', hmid⟩ := MBody.evalWith_lift_ok hs
      obtain ⟨rem1, hsub, hs'⟩ := bind_eq_ok hs'
      rw [hsub, bind_ok]
      have hsVal : s = Sum.inr (hm', b', i', base1, rem1, iter1) := (Result.ok_injective hs').symm
      subst hsVal
      subst hmid
      simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
      exact ih () (hm', b', i', base1, rem1, iter1) _ _ _ (MBody.evalWith_call_ok hrun) hfm1 hq1
  · rw [ite_eq_right hgt]
    replace hs := (evalWith_dite_neg hgt).symm.trans hs
    obtain ⟨hs', _⟩ := MBody.evalWith_lift_ok hs
    have hsVal : s = Sum.inl () := (Result.ok_injective hs').symm
    subst hsVal
    simp only [bind_ok]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `Interner::freeze` at the `level_ast.Univ`/`U32` level-interner
instantiation gives the source equation. -/
theorem verified_interner.Interner.freeze.i1455831908_src
    {self : verified_interner.Interner level_ast.Univ U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Twin.Bodies.L000_10
        self).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Twin.Bodies.L000_10
        self).entry q = ok (r, rest)) :
    verified_interner.Interner.freeze level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreMarkerCopy core.clone.CloneU32
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.freeze.i1455831908.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body] at h
  unfold verified_interner.Interner.freeze
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  rw [hb, bind_ok]
  by_cases hemp : b = true
  · rw [ite_eq_left hemp]
    exact (body_lift_ok ((body_dite_pos hemp).symm.trans h)).1
  · rw [ite_eq_right hemp]
    replace h := (body_dite_neg hemp).symm.trans h
    by_cases hp : self.private = true
    · rw [ite_eq_left hp]
      exact (body_lift_ok ((body_dite_pos hp).symm.trans h)).1
    · rw [ite_eq_right hp]
      replace h := (body_dite_neg hp).symm.trans h
      by_cases hl : self.leases > 0#usize
      · rw [ite_eq_left hl]
        exact (body_lift_ok ((body_dite_pos hl).symm.trans h)).1
      · rw [ite_eq_right hl]
        replace h := (body_dite_neg hl).symm.trans h
        obtain ⟨⟨base, back⟩, mid1, hex, h⟩ := body_bind_ok h
        have hex' : verified_exclusive.arc_exclusive_mut self.base = ok (base, back) :=
          arc_exclusive_mut_transfer .levelInterner hq hex
        rw [hex', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        dsimp only at h ⊢
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
        have hfm' : ∀ fm, base.flat = some fm →
            FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries := by
          have hfst : base = self.base := arc_exclusive_mut_fst hex'
          rw [hfst]
          exact hfm
        obtain ⟨rem, hrem, h⟩ := body_bind_lift_ok h
        rw [hrem, bind_ok]
        obtain ⟨ent, hent, h⟩ := body_bind_lift_ok h
        rw [hent, bind_ok]
        obtain ⟨base1, _, hloop, h⟩ := body_bind_ok h
        rw [verified_interner.Interner.freeze_loop.i3739530747_src hfm' hq1 hloop, bind_ok]
        exact (body_lift_ok h).1

/-- A returning pure run of `Interner::frozen_map` at the `level_ast.Univ`/`U32` level-interner
instantiation gives the source equation by delegating to `freeze.i1455831908_src`. -/
theorem verified_interner.Interner.frozen_map.i1590978430_src
    {self : verified_interner.Interner level_ast.Univ U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Option (storage.Map level_ast.Univ U32) × verified_interner.Interner level_ast.Univ U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PageRecordKind.PairUnivU32.record (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.frozen_map.i1590978430.LeapRefinement.Host.Twin.Bodies.L034_0
        self).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.frozen_map.i1590978430.LeapRefinement.Host.Twin.Bodies.L034_0
        self).entry q = ok (r, rest)) :
    verified_interner.Interner.frozen_map level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreMarkerCopy core.clone.CloneU32
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.verified_interner.Interner.frozen_map.i1590978430.LeapRefinement.Host.Twin.Bodies.L034_0.eq_body] at h
  unfold verified_interner.Interner.frozen_map
  by_cases hp : self.private = true
  · rw [ite_eq_left hp]
    exact (body_lift_ok ((body_dite_pos hp).symm.trans h)).1
  · rw [ite_eq_right hp]
    replace h := (body_dite_neg hp).symm.trans h
    by_cases hl : self.leases > 0#usize
    · rw [ite_eq_left hl]
      exact (body_lift_ok ((body_dite_pos hl).symm.trans h)).1
    · rw [ite_eq_right hl]
      replace h := (body_dite_neg hl).symm.trans h
      obtain ⟨a, _, hfr, h⟩ := body_bind_ok h
      rw [verified_interner.Interner.freeze.i1455831908_src hfm hq hfr, bind_ok]
      exact (body_lift_ok h).1

end Leap.Host.Transfer
