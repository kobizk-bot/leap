import Layered.Nbe.TableHas
import LeapRefinement.Models.Host

/-!
# Open-Addressing Arena-ID Index (`IdIndex`)

`nbe::env_index::IdIndex<T: NonZeroId>` (`src/nbe/env_index.rs`) stores non-zero arena IDs in
the low bits of open-addressed slots and a hash fingerprint in the high bits. `EnvIndex` and
`NeuIndex` are its instances at `EnvId` and `V`. The specifications here (probe, grow,
match_capacity, insert_at, default, clear) are stated once over an `IdCodec`, the raw-word
reading of a `NonZeroId` instance.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe

/-- A `NonZeroId` instance together with the raw-word reading of its `raw` and `from_raw`. -/
structure IdCodec (I : Type) where
  inst : nbe.env_index.NonZeroId I
  ofRaw : U32 → I
  toRaw : I → U32
  from_raw_ok : ∀ w, inst.from_raw w = ok (ofRaw w)
  raw_ok : ∀ x, inst.raw x = ok (toRaw x)
  round : ∀ x, ofRaw (toRaw x) = x

/-- `EnvId`'s `NonZeroId` instance reads raw words as handles. -/
def envIdCodec : IdCodec nbe.EnvId where
  inst := nbe.EnvId.Insts.Leap_kernelNbeEnv_indexNonZeroId
  ofRaw w := w
  toRaw x := x
  from_raw_ok _ := rfl
  raw_ok _ := rfl
  round _ := rfl

/-- `V`'s `NonZeroId` instance reads raw words as handles. -/
def vCodec : IdCodec nbe.V where
  inst := nbe.V.Insts.Leap_kernelNbeEnv_indexNonZeroId
  ofRaw w := w
  toRaw x := x
  from_raw_ok _ := rfl
  raw_ok _ := rfl
  round _ := rfl

section
variable {I : Type} (c : IdCodec I)

/-- An occupied slot decodes to the handle stored in its low bits. -/
def IdIndexHas (index : nbe.env_index.IdIndex I) (handle : I) : Prop :=
  ∃ word ∈ index.slots.val, word ≠ 0#u32 ∧ c.ofRaw (word &&& index.id_mask) = handle

private theorem indexed_word {slots : alloc.vec.Vec U32} {position word}
    (called : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) slots position = ok word) :
    slots.val[position.val]? = some word := by
  rw [alloc.vec.Vec.index_slice_index] at called
  unfold alloc.vec.Vec.index_usize at called
  split at called
  · simp at called
  · cases Result.ok_injective called
    assumption

/-- The result of a probe is justified by the slot and the executed comparison. -/
def IdProbeResult {T : Type} (predicate : core.ops.function.Fn T I Bool)
    (index : nbe.env_index.IdIndex I) (candidate : T) : table.Probe I → Prop
  | .Found handle => IdIndexHas c index handle ∧ predicate.call candidate handle = ok true
  | .Vacant slot => index.slots.val[slot.val]? = some 0#u32

theorem id_index_probe_loop_spec {T : Type} (predicate : core.ops.function.Fn T I Bool) :
    ∀ index hash candidate mask tag position probe after,
      nbe.env_index.IdIndex.probe_loop c.inst predicate index hash candidate mask tag position = ok (probe, after) →
      after = index ∧ IdProbeResult c predicate index candidate probe := by
  partial_induct nbe.env_index.IdIndex.probe_loop
  intro rec ih index hash candidate mask tag position probe after called
  dsimp only at called
  obtain ⟨word, indexed, called⟩ := bind_eq_ok called
  obtain ⟨s, hs, called⟩ := bind_eq_ok called
  by_cases vacant : word = 0#u32
  · simp only [vacant, ↓reduceIte] at hs
    cases Result.ok_injective hs
    cases Result.ok_injective called
    exact ⟨rfl, by simpa only [IdProbeResult, vacant] using indexed_word indexed⟩
  · simp only [vacant, ↓reduceIte, lift, bind_ok, c.from_raw_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    by_cases tagged : word &&& ~~~index.id_mask = tag
    · simp only [tagged, ↓reduceIte] at hs1
      obtain ⟨agrees, compared, hs1⟩ := bind_eq_ok hs1
      cases agrees with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        exact ih _ _ _ _ _ _ _ _ called
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective called
        exact ⟨rfl, ⟨word, List.mem_of_getElem? (indexed_word indexed), vacant, rfl⟩, compared⟩
    · simp only [tagged, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      exact ih _ _ _ _ _ _ _ _ called

/-- A read-only probe in a region checks the persistent index before reserving
a scratch slot. Every hit has passed the caller's full-key comparison. -/
theorem id_index_get_loop_spec {T : Type} (predicate : core.ops.function.Fn T I Bool) :
    ∀ index hash candidate mask tag position handle,
      nbe.env_index.IdIndex.get_loop c.inst predicate index hash candidate mask tag position = ok (some handle) →
      IdIndexHas c index handle ∧ predicate.call candidate handle = ok true := by
  partial_induct nbe.env_index.IdIndex.get_loop
  intro rec ih index hash candidate mask tag position handle called
  dsimp only at called
  obtain ⟨word, indexed, called⟩ := bind_eq_ok called
  obtain ⟨s, hs, called⟩ := bind_eq_ok called
  by_cases vacant : word = 0#u32
  · simp only [vacant, ↓reduceIte] at hs
    cases Result.ok_injective hs
    cases Result.ok_injective called
  · simp only [vacant, ↓reduceIte, lift, bind_ok, c.from_raw_ok] at hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    by_cases tagged : word &&& ~~~index.id_mask = tag
    · simp only [tagged, ↓reduceIte] at hs1
      obtain ⟨agrees, compared, hs1⟩ := bind_eq_ok hs1
      cases agrees with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        exact ih _ _ _ _ _ _ _ called
      | true =>
        simp only [↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        cases Result.ok_injective called
        exact ⟨⟨word, List.mem_of_getElem? (indexed_word indexed), vacant, rfl⟩, compared⟩
    · simp only [tagged, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      exact ih _ _ _ _ _ _ _ called

theorem id_index_get_spec {T : Type} (predicate : core.ops.function.Fn T I Bool)
    {index hash candidate handle}
    (called : nbe.env_index.IdIndex.get c.inst predicate index hash candidate = ok (some handle)) :
    IdIndexHas c index handle ∧ predicate.call candidate handle = ok true := by
  unfold nbe.env_index.IdIndex.get at called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  split at called
  · cases Result.ok_injective called
  · simp only [lift, bind_ok] at called
    exact id_index_get_loop_spec c predicate _ _ _ _ _ _ _ called

/-- The counter can skip clearing only when all slots are empty. A populated
index already has the initial 24 handle bits before any subsequent growth. -/
structure IdIndexReady (index : nbe.env_index.IdIndex I) : Prop where
  width : ∃ bits, index.id_mask.val = 2 ^ bits - 1
  empty : index.len = 0#usize → ∀ word ∈ index.slots.val, word = 0#u32
  minimum : index.slots.val ≠ [] → 16777215 ≤ index.id_mask.val
  count : index.len.val = index.slots.val.countP (· != 0#u32)
  nonzero : ∀ word ∈ index.slots.val, word ≠ 0#u32 → word &&& index.id_mask ≠ 0#u32

private theorem write_member {slots : alloc.vec.Vec U32} {position old back value word}
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) slots position =
      ok (old, back)) (member : word ∈ (back value).val) :
    word = value ∨ word ∈ slots.val := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at write
  obtain ⟨_, _, write⟩ := bind_eq_ok write
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective write)
  rw [alloc.vec.Vec.set_val_eq] at member
  exact (List.mem_or_eq_of_mem_set member).symm

private theorem find_empty_slot {index : nbe.env_index.IdIndex I} {mask : Usize} :
    ∀ start slot, nbe.env_index.IdIndex.grow_loop0_loop0 index mask start = ok slot →
      index.slots.val[slot.val]? = some 0#u32 := by
  partial_induct nbe.env_index.IdIndex.grow_loop0_loop0
  intro loop ih start slot h
  dsimp only at h
  obtain ⟨word, read, h⟩ := bind_eq_ok h
  simp only [bne_iff_ne] at h
  split at h
  · simp only [lift, bind_ok] at h
    exact ih _ _ h
  · rename_i empty
    cases Result.ok_injective h
    simpa [not_not.mp empty] using vec_index read

/-- Growing copies occupied words from either the old iterator or the new vector. -/
private theorem id_index_grow_loop_spec {T : Type} (hashOf : core.ops.function.Fn T I U32) (candidate : T) (mask : Usize) :
    ∀ iter (index : nbe.env_index.IdIndex I) after,
      nbe.env_index.IdIndex.grow_loop0 c.inst hashOf iter index candidate mask = ok after →
      after.len = index.len ∧ after.id_mask = index.id_mask ∧
        after.slots.val.countP (· != 0#u32) = index.slots.val.countP (· != 0#u32) + iter.val.countP (· != 0#u32) ∧
        ∀ word ∈ after.slots.val, word ≠ 0#u32 → word ∈ iter.val ∨ word ∈ index.slots.val := by
  partial_induct nbe.env_index.IdIndex.grow_loop0
  intro rec ih iter index after called
  dsimp only at called
  obtain ⟨⟨item, next⟩, advanced, called⟩ := bind_eq_ok called
  unfold alloc.vec.into_iter.IteratorIntoIter.next at advanced
  split at advanced
  · rename_i empty
    cases Result.ok_injective advanced
    change ok index = ok after at called
    cases Result.ok_injective called
    exact ⟨rfl, rfl, by rw [empty]; rfl, fun _ member _ => .inr member⟩
  · rename_i first rest remaining
    cases Result.ok_injective advanced
    let tail : alloc.vec.into_iter.IntoIter U32 := alloc.vec.Vec.from rest (by
      have length := iter.property
      rw [remaining] at length
      simpa only [List.length_cons] using Nat.le_of_succ_le length)
    change (if first != 0#u32 then
      do
        let raw ← lift (first &&& index.id_mask)
        let handle ← c.inst.from_raw raw
        let hash ← hashOf.call candidate handle
        let hashAsIndex ← lift (UScalar.cast .Usize hash)
        let position ← lift (hashAsIndex &&& mask)
        let slot ← nbe.env_index.IdIndex.grow_loop0_loop0 index mask position
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) index.slots slot
        rec tail {index with slots := back first}
      else rec tail index) = ok after at called
    by_cases vacant : first = 0#u32
    · simp only [bne_iff_ne, ite_eq_right (not_not_intro vacant)] at called
      obtain ⟨length, bits, count, slots⟩ := ih _ _ _ called
      have tailVal : tail.val = rest := alloc.vec.Vec.from_val _ _
      rw [tailVal] at count
      refine ⟨length, bits, by simpa [remaining, vacant] using count, fun word member occupied => ?_⟩
      rcases slots word member occupied with copied | retained
      · exact .inl (by rw [remaining]; exact List.mem_cons_of_mem _ (by simpa only [tail, alloc.vec.Vec.from_val] using copied))
      · exact .inr retained
    · simp only [bne_iff_ne, ite_eq_left vacant, lift, bind_ok, c.from_raw_ok] at called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      obtain ⟨slot, found, called⟩ := bind_eq_ok called
      obtain ⟨⟨old, back⟩, write, called⟩ := bind_eq_ok called
      have oldZero : old = 0#u32 := Option.some.inj
        ((vec_index_mut_val write).1.symm.trans (find_empty_slot _ _ found))
      have add := vec_index_mut_countP (· != 0#u32) (y := first) write
      simp [oldZero, vacant] at add
      obtain ⟨length, bits, count, slots⟩ := ih _ _ _ called
      have tailVal : tail.val = rest := alloc.vec.Vec.from_val _ _
      change after.slots.val.countP (· != 0#u32) = (back first).val.countP (· != 0#u32) +
        tail.val.countP (· != 0#u32) at count
      rw [add, tailVal] at count
      refine ⟨length, bits, ?_, fun word member occupied => ?_⟩
      · rw [remaining]
        rw [List.countP_cons_of_pos (p := (· != (0#u32 : U32))) (by simpa only [bne_iff_ne] using vacant)]
        rw [count]
        exact (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)
      rcases slots word member occupied with copied | retained
      · exact .inl (by rw [remaining]; exact List.mem_cons_of_mem _ (by simpa only [tail, alloc.vec.Vec.from_val] using copied))
      · rcases write_member write retained with same | old
        · exact .inl (by rw [remaining, same]; exact List.mem_cons_self)
        · exact .inr old

private theorem and_low_bits {value mask : U32}
    (width : ∃ bits, mask.val = 2 ^ bits - 1) (bound : value.val ≤ mask.val) :
    value &&& mask = value := by
  obtain ⟨bits, bitsEq⟩ := width
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, bitsEq]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by have := Nat.two_pow_pos bits; omega)

private theorem initial_mask : ∃ bits, (16777215#u32 : U32).val = 2 ^ bits - 1 :=
  ⟨24, rfl⟩

private theorem or_of_low_bits {lower upper : U32}
    (width : ∃ bits, upper.val = 2 ^ bits - 1) (bound : lower.val ≤ upper.val) :
    upper ||| lower = upper := by
  have low : (lower.bv : BitVec 32) &&& upper.bv = lower.bv :=
    congrArg UScalar.bv (and_low_bits width bound)
  apply UScalar.eq_of_val_eq
  change ((upper.bv : BitVec 32) ||| lower.bv).toNat = upper.bv.toNat
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have fits := BitVec.eq_of_getElem_eq_iff.mp low i hi
  simp only [BitVec.getElem_and] at fits
  simp only [BitVec.getElem_or]
  revert fits
  cases lower.bv[i] <;> cases upper.bv[i] <;> decide

private theorem grow_mask_width {mask : U32} (width : ∃ bits, mask.val = 2 ^ bits - 1) :
    ∃ bits, (mask ||| 16777215#u32).val = 2 ^ bits - 1 := by
  by_cases keeps : (16777215#u32 : U32).val ≤ mask.val
  · rw [or_of_low_bits width keeps]
    exact width
  · have initial := or_of_low_bits initial_mask (Nat.le_of_not_ge keeps)
    have commutes : mask ||| 16777215#u32 = 16777215#u32 ||| mask := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_or, Nat.or_comm]
    rw [commutes, initial]
    exact initial_mask

/-- Rehashing adds no environment handles and leaves the occupied count unchanged. -/
theorem id_index_grow_spec {T : Type} (hashOf : core.ops.function.Fn T I U32)
    {index candidate after} (ready : IdIndexReady index)
    (called : nbe.env_index.IdIndex.grow c.inst hashOf index candidate = ok after) :
    IdIndexReady after ∧ ∀ handle, IdIndexHas c after handle → IdIndexHas c index handle := by
  unfold nbe.env_index.IdIndex.grow at called
  simp only [lift, bind_ok, core.mem.replace, alloc.vec.IntoIteratorVec.into_iter] at called
  obtain ⟨slots, allocated, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  obtain ⟨_, iterating, called⟩ := bind_eq_ok called
  cases Result.ok_injective iterating
  obtain ⟨length, bits, count, members⟩ := id_index_grow_loop_spec c hashOf candidate _ _ _ _ called
  have filled {size} (call : alloc.vec.from_elem core.clone.CloneU32 0#u32 size = ok slots) :
      slots.val = List.replicate size.val 0#u32 := by
    have empty := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 size rfl
    rw [call, WP.spec_ok] at empty
    exact empty.1
  have empty := filled allocated
  have copied : ∀ word ∈ after.slots.val, word ≠ 0#u32 → word ∈ index.slots.val := by
    intro word member occupied
    rcases members word member occupied with original | blank
    · exact original
    · exact (occupied (List.mem_replicate.mp (empty ▸ blank)).2).elim
  have retained : ∀ word ∈ index.slots.val, word ≠ 0#u32 → after.id_mask = index.id_mask := by
    intro word member occupied
    exact bits.trans (or_of_low_bits ready.width (ready.minimum (by intro empty; simp [empty] at member)))
  refine ⟨⟨bits.symm ▸ grow_mask_width ready.width, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro zero word member
    by_contra occupied
    exact occupied (ready.empty (length.symm.trans zero) word (copied word member occupied))
  · intro _
    rw [bits, UScalar.val_or]
    exact Nat.right_le_or
  · rw [length, ready.count, count]
    change _ = slots.val.countP (· != 0#u32) + _
    simp [empty, List.countP_replicate]
  · intro word member occupied
    have old := copied word member occupied
    rw [retained word old occupied]
    exact ready.nonzero word old occupied
  · rintro handle ⟨word, member, occupied, decoded⟩
    have member := copied word member occupied
    exact ⟨word, member, occupied, (retained word member occupied) ▸ decoded⟩

/-- Matching a working index's capacity rehashes only the saved handles. -/
theorem id_index_match_capacity_spec {T : Type} (hashOf : core.ops.function.Fn T I U32)
    (working : nbe.env_index.IdIndex I) (capture : T) : ∀ before after,
    nbe.env_index.IdIndex.match_capacity c.inst hashOf before working capture = ok after →
    IdIndexReady before →
    IdIndexReady after ∧ ∀ handle, IdIndexHas c after handle → IdIndexHas c before handle := by
  simp only [nbe.env_index.IdIndex.match_capacity]
  partial_induct nbe.env_index.IdIndex.match_capacity_loop
  intro loop ih before after called ready
  dsimp only at called
  split at called
  · obtain ⟨grown, grew, called⟩ := bind_eq_ok called
    obtain ⟨grownReady, old⟩ := id_index_grow_spec c _ ready grew
    obtain ⟨afterReady, retained⟩ := ih grown after called grownReady
    exact ⟨afterReady, fun handle found => old handle (retained handle found)⟩
  · cases Result.ok_injective called
    exact ⟨ready, fun _ found => found⟩

/-- A probe makes the optional rehash before it runs the slot scan. -/
theorem id_index_probe_call {T U : Type}
    (predicate : core.ops.function.Fn T I Bool)
    (hashOf : core.ops.function.Fn U I U32)
    {index hash candidate hashSource probe after}
    (called : nbe.env_index.IdIndex.probe c.inst predicate hashOf index hash candidate hashSource =
      ok (probe, after)) :
    (if index.len >= index.limit then nbe.env_index.IdIndex.grow c.inst hashOf index hashSource else ok index) =
      ok after ∧ IdProbeResult c predicate after candidate probe := by
  unfold nbe.env_index.IdIndex.probe at called
  obtain ⟨grown, prepared, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  simp only [lift, bind_ok] at called
  obtain ⟨rfl, hit⟩ := id_index_probe_loop_spec c predicate _ _ _ _ _ _ _ _ called
  exact ⟨prepared, hit⟩

/-- A probe retains the comparison on a hit and observes a zero word on a miss. -/
theorem id_index_probe_spec {T U : Type}
    (predicate : core.ops.function.Fn T I Bool)
    (hashOf : core.ops.function.Fn U I U32)
    {index hash candidate hashSource probe after} (ready : IdIndexReady index)
    (called : nbe.env_index.IdIndex.probe c.inst predicate hashOf index hash candidate hashSource =
      ok (probe, after)) :
    IdIndexReady after ∧ (∀ handle, IdIndexHas c after handle → IdIndexHas c index handle) ∧
      IdProbeResult c predicate after candidate probe := by
  obtain ⟨prepared, hit⟩ := id_index_probe_call c predicate hashOf called
  split at prepared
  · obtain ⟨ready, retained⟩ := id_index_grow_spec c hashOf ready prepared
    exact ⟨ready, retained, hit⟩
  · cases Result.ok_injective prepared
    exact ⟨ready, fun _ hit => hit, hit⟩

private def SlotsWidened (before after : List U32) (start : Nat) (keep : U32) : Prop :=
  ∀ j, after[j]? = before[j]?.map (fun word => if start ≤ j then word &&& keep else word)

private theorem widen_loop_spec (keep : U32) :
    ∀ iter back after, nbe.env_index.IdIndex.widen_loop iter back keep = ok after →
      ∃ updated, after = back updated ∧ SlotsWidened iter.slice.val updated.slice.val iter.i keep := by
  partial_induct nbe.env_index.IdIndex.widen_loop
  intro rec ih iter back after called
  dsimp only at called
  unfold core.slice.iter.IteratorIterMut.next at called
  split at called
  · rename_i inBounds
    simp only [bind_ok, lift] at called
    obtain ⟨updated, returned, slots⟩ := ih _ _ _ called
    simp only at returned slots
    refine ⟨{updated with slice := updated.slice.setAtNat iter.i (iter.slice[iter.i] &&& keep)},
      returned, ?_⟩
    intro j
    have same := slots j
    simp only [Slice.setAtNat, Slice.from_val]
    by_cases index : j = iter.i
    · subst j
      have before : iter.slice.val[iter.i]? = some iter.slice[iter.i] :=
        List.getElem?_eq_getElem inBounds
      have after : iter.i < updated.slice.val.length := by
        have atIndex := slots iter.i
        rw [before] at atIndex
        simp only [Option.map_some, ite_eq_right (Nat.not_succ_le_self _)] at atIndex
        exact (List.getElem?_eq_some_iff.mp atIndex).1
      rw [List.getElem?_set_self after, before]
      simp only [Option.map_some, ite_eq_left (Nat.le_refl _)]
    · rw [List.getElem?_set_ne (Ne.symm index), same]
      have sameSide : iter.i + 1 ≤ j ↔ iter.i ≤ j := by omega
      simp only [sameSide]
  · rename_i atEnd
    simp only [bind_ok] at called
    cases Result.ok_injective called
    refine ⟨iter, rfl, ?_⟩
    intro j
    by_cases taken : iter.i ≤ j
    · have absent : iter.slice.val[j]? = none := List.getElem?_eq_none (by
        change ¬iter.i < iter.slice.val.length at atEnd
        omega)
      simp only [absent, Option.map_none]
    · cases iter.slice.val[j]? <;> simp [taken]

private theorem widen_mask {id : U32} (nonzero : id ≠ 0#u32) :
    let mask := U32.wrapping_shr core.num.U32.MAX (core.num.U32.leading_zeros id)
    (∃ bits, mask.val = 2 ^ bits - 1) ∧ id.val ≤ mask.val := by
  have idNonzero : id.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
  have logBound : Nat.log 2 id.val < 32 := Nat.log_lt_of_lt_pow idNonzero id.bv.isLt
  have zeros : (core.num.U32.leading_zeros id).val = 32 - Nat.log 2 id.val - 1 := by
    unfold core.num.U32.leading_zeros Aeneas.Std.BitVec.leadingZeros
    have different : id.bv ≠ 0#32 := fun zero =>
      idNonzero (congrArg BitVec.toNat zero)
    change (BitVec.ofNat 32 (if id.bv = 0#32 then 32 else 32 - Nat.log 2 id.val - 1)).toNat = _
    rw [ite_eq_right different, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  have shift : (U32.wrapping_shr core.num.U32.MAX (core.num.U32.leading_zeros id)).bv =
      core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val := by
    rw [U32.wrapping_shr_bv_eq, Nat.mod_eq_of_lt (by omega)]
    rfl
  change (∃ bits, (U32.wrapping_shr core.num.U32.MAX (core.num.U32.leading_zeros id)).bv.toNat =
    2 ^ bits - 1) ∧ id.val ≤ (U32.wrapping_shr core.num.U32.MAX (core.num.U32.leading_zeros id)).bv.toNat
  rw [shift]
  let bits := Nat.log 2 id.val + 1
  have atBit :
      ∀ j, (core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val).getLsbD j =
        (2 ^ bits - 1).testBit j := by
    intro j
    change ((BitVec.allOnes 32) >>> (core.num.U32.leading_zeros id).val).getLsbD j = _
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, Nat.testBit_two_pow_sub_one, zeros]
    congr 1
    apply propext
    change 32 - Nat.log 2 id.val - 1 + j < 32 ↔ j < Nat.log 2 id.val + 1
    omega
  have maskValue : (core.num.U32.MAX.bv >>> (core.num.U32.leading_zeros id).val).toNat =
      2 ^ bits - 1 := Nat.eq_of_testBit_eq atBit
  have covers := Nat.lt_pow_succ_log_self (by decide : 1 < 2) id.val
  refine ⟨⟨bits, maskValue⟩, ?_⟩
  rw [maskValue]
  exact Nat.le_sub_one_of_lt covers

private theorem widened_decode {word before after : U32}
    (width : ∃ bits, after.val = 2 ^ bits - 1) (bound : before.val ≤ after.val) :
    (word &&& ~~~(after ^^^ before)) &&& after = word &&& before := by
  have low : (before.bv : BitVec 32) &&& after.bv = before.bv :=
    congrArg UScalar.bv (and_low_bits width bound)
  apply UScalar.eq_of_val_eq
  change (((word.bv : BitVec 32) &&& ~~~(after.bv ^^^ before.bv)) &&& after.bv).toNat =
    (word.bv &&& before.bv).toNat
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have fits := BitVec.eq_of_getElem_eq_iff.mp low i hi
  simp only [BitVec.getElem_and] at fits
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
  revert fits
  cases before.bv[i] <;> cases after.bv[i] <;> cases word.bv[i] <;> decide

private theorem widen_spec {index after id}
    (ready : IdIndexReady index) (larger : index.id_mask.val < id.val)
    (called : nbe.env_index.IdIndex.widen c.inst index id = ok after) :
    IdIndexReady after ∧ id.val ≤ after.id_mask.val ∧
      (∀ j : Nat, index.slots.val[j]? = some 0#u32 → after.slots.val[j]? = some 0#u32) ∧
      ∀ handle, IdIndexHas c after handle → IdIndexHas c index handle := by
  unfold nbe.env_index.IdIndex.widen at called
  simp only [lift, bind_ok] at called
  obtain ⟨⟨iter, rebuild⟩, prepared, called⟩ := bind_eq_ok called
  obtain ⟨output, widened, called⟩ := bind_eq_ok called
  have prepared' : iter.slice.val = index.slots.val ∧ iter.i = 0 ∧
      (∀ updated, (rebuild updated).val = updated.slice.val) := by
    simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      core.slice.Slice.iter_mut, bind_ok] at prepared
    cases Result.ok_injective prepared
    exact ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨updated, returned, slots⟩ := widen_loop_spec _ _ _ _ widened
  rw [returned] at called
  cases Result.ok_injective called
  let mask := U32.wrapping_shr core.num.U32.MAX (core.num.U32.leading_zeros id)
  let narrow := fun word : U32 => word &&& ~~~(mask ^^^ index.id_mask)
  have words : (rebuild updated).val = index.slots.val.map narrow := by
    apply List.ext_getElem?
    intro j
    rw [prepared'.2.2, slots j, prepared'.1, prepared'.2.1, List.getElem?_map]
    simp only [Nat.zero_le, ↓reduceIte]
    rfl
  have nonzero : id ≠ 0#u32 := by intro zero; subst id; exact Nat.not_lt_zero _ larger
  obtain ⟨width, fit⟩ := widen_mask nonzero
  have decode (word : U32) : narrow word &&& mask = word &&& index.id_mask :=
    widened_decode width (Nat.le_trans (Nat.le_of_lt larger) fit)
  have mask_zero (keep : U32) : (0#u32 : U32) &&& keep = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact Nat.zero_and _
  have narrow_zero : narrow 0#u32 = 0#u32 := mask_zero _
  have sameEmpty (word : U32) (member : word ∈ index.slots.val) : narrow word = 0#u32 ↔ word = 0#u32 := by
    refine ⟨fun empty => ?_, fun zero => zero ▸ narrow_zero⟩
    by_contra occupied
    have different := ready.nonzero word member occupied
    rw [← decode, empty, mask_zero] at different
    exact different rfl
  refine ⟨⟨width, ?_, ?_, ?_, ?_⟩, fit, ?_, ?_⟩
  · intro zero word member
    rw [words] at member
    obtain ⟨source, original, rfl⟩ := List.mem_map.mp member
    rw [ready.empty zero source original, narrow_zero]
  · intro populated
    have old : index.slots.val ≠ [] := by intro empty; apply populated; simp [words, empty]
    exact Nat.le_trans (ready.minimum old) (Nat.le_trans (Nat.le_of_lt larger) fit)
  · change index.len.val = (rebuild updated).val.countP (· != 0#u32)
    rw [ready.count, words, List.countP_map]
    apply List.countP_congr
    intro word member
    simp only [Function.comp_apply, bne_iff_ne]
    exact (not_congr (sameEmpty word member)).symm
  · intro word member occupied
    change word &&& mask ≠ 0#u32
    rw [words] at member
    obtain ⟨source, original, rfl⟩ := List.mem_map.mp member
    rw [decode]
    exact ready.nonzero source original (mt (sameEmpty source original).mpr occupied)
  · intro j vacant
    change (rebuild updated).val[j]? = some 0#u32
    rw [words, List.getElem?_map, vacant, Option.map_some, narrow_zero]
  · rintro handle ⟨word, member, occupied, decoded⟩
    rw [words] at member
    obtain ⟨source, original, rfl⟩ := List.mem_map.mp member
    exact ⟨source, original, mt (sameEmpty source original).mpr occupied,
      (congrArg c.ofRaw (decode source)).symm.trans decoded⟩

private theorem inserted_spec {index after : nbe.env_index.IdIndex I}
    {position : Usize} {hash id : U32} {back : U32 → alloc.vec.Vec U32}
    (ready : IdIndexReady index) (minimum : 16777215 ≤ index.id_mask.val)
    (fits : id.val ≤ index.id_mask.val) (nonzero : id ≠ 0#u32)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) index.slots position =
      ok (0#u32, back))
    (returned : { index with
      slots := back (id ||| (hash &&& ~~~index.id_mask))
      len := index.len.wrapping_add 1#usize } = after) :
    IdIndexReady after ∧ ∀ handle, IdIndexHas c after handle → IdIndexHas c index handle ∨ handle = c.ofRaw id := by
  subst after
  let payload := id ||| (hash &&& ~~~index.id_mask)
  have separated : payload &&& index.id_mask = id := by
    have low : (id.bv : BitVec 32) &&& (index.id_mask.bv : BitVec 32) = id.bv :=
      congrArg UScalar.bv (and_low_bits ready.width fits)
    apply UScalar.eq_of_val_eq
    change ((((id.bv : BitVec 32) ||| ((hash.bv : BitVec 32) &&& ~~~(index.id_mask.bv : BitVec 32))) &&&
      (index.id_mask.bv : BitVec 32)).toNat) = id.bv.toNat
    congr 1
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have bit := BitVec.eq_of_getElem_eq_iff.mp low i hi
    simp only [BitVec.getElem_and] at bit
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    revert bit
    cases id.bv[i] <;> cases index.id_mask.bv[i] <;> cases hash.bv[i] <;> decide
  have live : payload ≠ 0#u32 := by
    intro zero
    rw [zero] at separated
    apply nonzero
    rw [← separated]
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact Nat.zero_and _
  have count : (back payload).val.countP (· != 0#u32) = index.slots.val.countP (· != 0#u32) + 1 := by
    rw [vec_index_mut_countP _ write]
    simp [live]
  have cap : (back payload).val.countP (· != 0#u32) ≤ Usize.max :=
    List.countP_le_length.trans (back payload).property
  have bound : index.len.val < Usize.max := by
    have current := ready.count
    omega
  have length := usize_wrapping_succ_val index.len bound (Nat.le_refl _)
  refine ⟨⟨ready.width, ?_, fun _ => minimum, ?_, ?_⟩, ?_⟩
  · intro zero
    change index.len.wrapping_add 1#usize = 0#usize at zero
    rw [zero] at length
    change 0 = index.len.val + 1 at length
    omega
  · change (index.len.wrapping_add 1#usize).val = (back payload).val.countP (· != 0#u32)
    rw [length, count, ready.count]
  · intro word member occupied
    rcases vec_index_mut_mem write _ _ member with rfl | previous
    · rw [separated]
      exact nonzero
    · exact ready.nonzero word previous occupied
  · rintro handle ⟨word, member, occupied, decoded⟩
    rcases vec_index_mut_mem write _ _ member with rfl | previous
    · exact .inr (decoded.symm.trans (congrArg c.ofRaw separated))
    · exact .inl ⟨word, previous, occupied, decoded⟩

/-- A slot write retains existing handle membership or supplies the newly inserted handle. -/
theorem id_index_insert_spec {index after position hash} {id : I}
    (ready : IdIndexReady index) (vacant : index.slots.val[position.val]? = some 0#u32)
    (nonzero : c.toRaw id ≠ 0#u32)
    (called : nbe.env_index.IdIndex.insert_at c.inst index position hash id = ok after) :
    IdIndexReady after ∧ ∀ handle, IdIndexHas c after handle → IdIndexHas c index handle ∨ handle = id := by
  have nonempty : index.slots.val ≠ [] := by intro empty; simp [empty] at vacant
  have minimum := ready.minimum nonempty
  unfold nbe.env_index.IdIndex.insert_at at called
  rw [c.raw_ok, bind_ok] at called
  rw [← c.round id]
  split at called
  · rename_i larger
    simp only [lift, bind_ok] at called
    obtain ⟨wide, widened, called⟩ := bind_eq_ok called
    obtain ⟨⟨old, _⟩, write, called⟩ := bind_eq_ok called
    have large : index.id_mask.val < (c.toRaw id).val := larger
    obtain ⟨wideReady, fits, keepsVacant, retained⟩ := widen_spec c ready large widened
    have oldZero := Option.some.inj ((vec_index_mut_val write).1.symm.trans (keepsVacant _ vacant))
    subst old
    have minWide := Nat.le_trans (Nat.le_trans minimum (Nat.le_of_lt large)) fits
    obtain ⟨consistent, entries⟩ := inserted_spec c wideReady minWide fits nonzero write (Result.ok_injective called)
    exact ⟨consistent, fun handle hit => (entries handle hit).imp (retained handle) (fun same => same)⟩
  · rename_i within
    simp only [lift, bind_ok] at called
    obtain ⟨⟨old, _⟩, write, called⟩ := bind_eq_ok called
    have oldZero := Option.some.inj ((vec_index_mut_val write).1.symm.trans vacant)
    subst old
    exact inserted_spec c ready minimum (Nat.le_of_not_gt within) nonzero write (Result.ok_injective called)

theorem id_index_default_empty {index}
    (called : nbe.env_index.IdIndex.Insts.CoreDefaultDefault.default c.inst = ok index) :
    IdIndexReady index ∧ ∀ handle, ¬ IdIndexHas c index handle := by
  unfold nbe.env_index.IdIndex.Insts.CoreDefaultDefault.default at called
  cases Result.ok_injective called
  exact ⟨⟨⟨0, rfl⟩, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], rfl, by simp [alloc.vec.Vec.new]⟩,
    by simp [IdIndexHas, alloc.vec.Vec.new]⟩

theorem id_index_clear_empty {index after} (ready : IdIndexReady index)
    (called : nbe.env_index.IdIndex.clear c.inst index = ok after) :
    IdIndexReady after ∧ ∀ handle, ¬ IdIndexHas c after handle := by
  unfold nbe.env_index.IdIndex.clear at called
  split at called
  · simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at called
    obtain ⟨slots, filled, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    have blank := core.slice.Slice.fill.spec core.clone.CloneU32 index.slots.slice 0#u32 (by exact (WP.spec_ok _).mpr rfl)
    rw [filled, WP.spec_ok] at blank
    have empty : ∀ word ∈ slots.val, word = 0#u32 := fun _ member =>
      (List.mem_replicate.mp (blank.2 ▸ member)).2
    refine ⟨⟨initial_mask, fun _ => empty, fun _ => by exact Nat.le_refl _, ?_, ?_⟩,
      fun _ ⟨w, member, occupied, _⟩ => occupied (empty w member)⟩
    · change 0 = slots.val.countP (· != 0#u32)
      symm
      apply List.countP_eq_zero.mpr
      intro w hw
      simp [empty w hw]
    · exact fun word member occupied => (occupied (empty word member)).elim
  · rename_i positive
    cases Result.ok_injective called
    have zero : index.len = 0#usize := by scalar_tac
    exact ⟨ready, fun _ ⟨word, member, occupied, _⟩ => occupied (ready.empty zero word member)⟩


end

/-- `EnvIndex = IdIndex<EnvId>` holds an environment handle. -/
abbrev EnvIndexHas := IdIndexHas envIdCodec

/-- `NeuIndex = IdIndex<V>` holds a neutral value handle. -/
abbrev NeuIndexHas := IdIndexHas vCodec

end Layered.Nbe
