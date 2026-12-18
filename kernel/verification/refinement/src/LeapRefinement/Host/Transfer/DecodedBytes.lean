module

public import LeapRefinement.EndStatement.Statement
public import LeapRefinement.Host.Instructions
public import LeapRefinement.Fixpoint

/-!
# `PageRecord::decoded_bytes` returns

`Cache::decode_page` charges every page it decodes with its record's `decoded_bytes` (`storage/page_cache.rs`), and
`pages_get_of_decode` (`Host/Transfer/PageCache.lean`) takes as a hypothesis that this charge returns. On every page
of the thirteen imaged page records, the charge returns by `sizeOfTotal` and `sizeOfUsize`
(`ExtractionAndHostPremises`); `size_of_val` and `String::capacity` are proof devices. `BigUint::bits` returns on a
number whose 64-bit digits hold a bit count that fits `u64`, `ElementFits`, which every decoded element satisfies:
the decoders build each number from `bytes`, at most `u32::MAX` of them.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Host.Generated Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

private theorem exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = Result.ok v := by
  cases hm : m using Result.cases with
  | ret v => exact ⟨v, rfl⟩
  | vis _ _ => rw [hm] at h; simp at h
  | div => rw [hm] at h; simp at h

theorem arc_header_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) :
    ∃ n, snapshot.pages.ARC_HEADER = Result.ok n := by
  rw [snapshot.pages.ARC_HEADER, host.sizeOfUsize, bind_ok]
  exact exists_ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))

/-- The number's 64-bit digits hold a bit count that fits `u64`, so `BigUint::bits` returns. -/
def BitsFit (n : num_bigint.biguint.BigUint) : Prop :=
  ((if n.val = 0 then 0 else n.val.log2 + 1) + 63) / 64 * 64 ≤ U64.max

theorem bits_total (n : num_bigint.biguint.BigUint) (h : BitsFit n) :
    ∃ r, num_bigint.biguint.BigUint.bits n = Result.ok r := by
  simp only [BitsFit] at h
  simp only [num_bigint.biguint.BigUint.bits, h, _root_.dite_true]
  exact ⟨_, rfl⟩

theorem div_ceil_total (x : U64) : ∃ r, core.num.U64.div_ceil x 8#u64 = Result.ok r := by
  unfold core.num.U64.div_ceil
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec x (y := 8#u64) (by decide)
  obtain ⟨r, hr⟩ := exists_ok_of_spec (UScalar.rem_spec x (y := 8#u64) (by decide))
  rw [hq, bind_ok, hr, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · refine exists_ok_of_spec (UScalar.add_spec (x := q) (y := 1#u64) ?_)
    rw [hqv]
    scalar_tac

/-- The page's charge sums its elements' indirect bytes, wrapping. -/
theorem sumLoop_total {T : Type} (fp : snapshot.pages.Footprint T) (s : Slice T)
    (h : ∀ x ∈ s.val, ∃ n, fp.indirect_bytes x = Result.ok n) :
    ∀ k i acc, s.val.length - i = k → ∃ n, StdModel.sumLoop
      (StdModel.mapIterator (core.iter.traits.iterator.IteratorSliceIter T)
        (P.Insts.CoreOpsFunctionFnMutTupleShared0SelfUsize fp)) ⟨⟨s, i⟩, ()⟩ acc = Result.ok n := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    refine ⟨acc, ?_⟩
    rw [StdModel.sumLoop.eq_def]
    have : ¬ i < s.val.length := by omega
    simp [StdModel.mapIterator, StdModel.mapNext, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, this]
  | succ k ih =>
    intro i acc hk
    have hi : i < s.val.length := by omega
    obtain ⟨n, hn⟩ := h (s[i]'hi) (by rw [Slice.getElem_Nat_eq _ _ hi]; exact List.getElem_mem hi)
    obtain ⟨r, hr⟩ := ih (i + 1) (Usize.wrapping_add acc n) (by omega)
    refine ⟨r, ?_⟩
    rw [StdModel.sumLoop.eq_def]
    simp [StdModel.mapIterator, StdModel.mapNext, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, hi,
      P.Insts.CoreOpsFunctionFnMutTupleShared0SelfUsize, P.Insts.CoreOpsFunctionFnMutTupleShared0SelfUsize.call_mut]
    erw [hn, bind_ok]
    simpa [StdModel.mapIterator, core.iter.traits.iterator.IteratorSliceIter,
      P.Insts.CoreOpsFunctionFnMutTupleShared0SelfUsize] using hr

theorem decoded_bytes_total {T : Type} (fp : snapshot.pages.Footprint T) (s : Slice T)
    (h : ∀ x ∈ s.val, ∃ n, fp.indirect_bytes x = Result.ok n) :
    ∃ n, snapshot.pages.decoded_bytes fp s = Result.ok n := by
  obtain ⟨n, hn⟩ := sumLoop_total fp s h _ 0 0#usize rfl
  refine ⟨Usize.wrapping_add 0#usize n, ?_⟩
  simp [snapshot.pages.decoded_bytes.eq_source, snapshot.pages.decoded_bytes.source, core.mem.size_of_val.eq_source, core.mem.size_of_val.source, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.sum,
    Usize.Insts.CoreIterTraitsAccumSumUsize.sum, hn]

private theorem bind_total {α β : Type} {m : Result α} {f : α → Result β} (hm : ∃ a, m = Result.ok a)
    (hf : ∀ a, m = Result.ok a → ∃ b, f a = Result.ok b) : ∃ b, Std.bind m f = Result.ok b := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hf a ha
  exact ⟨b, by rw [ha]; erw [bind_ok]; exact hb⟩

private theorem bind_step {α β : Type} {m : Result α} {a : α} {f : α → Result β} (hm : m = Result.ok a)
    (hf : ∃ b, f a = Result.ok b) : ∃ b, Std.bind m f = Result.ok b :=
  bind_total ⟨a, hm⟩ fun _ h => by rw [hm] at h; cases Result.ok_injective h; exact hf

/-- Close `∃ n, body = ok n` through the binds and branches of an extracted body, from the returning leaves
in context. -/
local macro "returns" : tactic => `(tactic| repeat (first
  | exact ⟨_, rfl⟩
  | assumption
  | rw [alloc.string.String.capacity.eq_source]
  | rw [core.mem.size_of_val.eq_source]
  | (refine bind_step rfl ?_; try beta_reduce)
  | refine bind_total (by assumption) fun _ _ => ?_
  | split))

theorem arcStr_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) (x : alloc.sync.Arc Str) :
    ∃ n, alloc.sync.ArcStr.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = Result.ok n := by
  have := arc_header_total host
  unfold alloc.sync.ArcStr.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  returns

theorem arcString_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) (x : alloc.sync.Arc String) :
    ∃ n, alloc.sync.ArcString.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = Result.ok n := by
  have := arc_header_total host
  have := host.sizeOfTotal String
  unfold alloc.sync.ArcString.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  returns

theorem arcBigUint_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b)
    (x : alloc.sync.Arc num_bigint.biguint.BigUint) (fits : BitsFit (alloc.sync.Arc.deref x)) :
    ∃ n, alloc.sync.ArcBigUint.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = Result.ok n := by
  have := arc_header_total host
  have := host.sizeOfTotal num_bigint.biguint.BigUint
  have := bits_total _ fits
  unfold alloc.sync.ArcBigUint.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  refine bind_total (by assumption) fun _ _ => bind_total (by assumption) fun _ _ =>
    bind_step rfl <| bind_step rfl <| bind_total (by assumption) fun i _ =>
    bind_total (div_ceil_total i) fun _ _ => ?_
  returns

/-- The bit lengths of the numeric name keys fit. -/
def NameKeyFits : env.NameKey → Prop
  | .Num _ n => BitsFit n
  | _ => True

theorem nameKey_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) (x : env.NameKey)
    (fits : NameKeyFits x) :
    ∃ n, env.NameKey.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = Result.ok n := by
  unfold env.NameKey.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  cases x with
  | Root => exact ⟨_, rfl⟩
  | Str _ s => exact arcStr_total host s
  | Num _ n =>
    exact bind_total (bits_total n fits) fun i _ => bind_total (div_ceil_total i) fun _ _ => ⟨_, rfl⟩

theorem decl_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) (x : U32 × alloc.sync.Arc env.Decl) :
    ∃ n, PairU32ArcDecl.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes x = Result.ok n := by
  obtain ⟨_, d⟩ := x
  have := arc_header_total host
  have := host.sizeOfTotal env.Decl
  have := host.sizeOfTotal env.Identity
  unfold PairU32ArcDecl.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes
  simp only [core.mem.size_of_val.eq_source, alloc.string.String.capacity.eq_source]
  refine bind_total (by assumption) fun _ _ => bind_total (by assumption) fun _ _ =>
    bind_step rfl <| bind_step rfl <| bind_step rfl <|
    bind_step rfl <| bind_step rfl <| bind_step rfl <|
    bind_total ?_ fun _ _ => ?_
  · split <;> returns
  · returns

theorem pair_total {T : Type} (fp : snapshot.pages.Footprint T) (x : T × U32)
    (h : ∃ n, fp.indirect_bytes x.1 = Result.ok n) :
    ∃ n, PairTU32.Insts.Leap_kernelSnapshotPagesFootprint.indirect_bytes fp x = Result.ok n := by
  obtain ⟨t, _⟩ := x
  exact h

/-- The bounded values an element of a page holds. -/
def ElementFits : (k : PageRecordKind) → k.Elem → Prop
  | .ArcBigUint, x => BitsFit (alloc.sync.Arc.deref x)
  | .NameKey, x => NameKeyFits x
  | .PairNameKeyU32, x => NameKeyFits x.1
  | _, _ => True

/-- The page records the image backs: every other record's `decoded_bytes` panics, and no page of it is decoded. -/
def Imaged : PageRecordKind → Prop
  | .PairU32U32 | .VecU64 | .PairU32VecU32 | .OptionArcStr | .VecU32 | .PairU32ArcInstalled | .PairU32ArcStr => False
  | _ => True

theorem decodedBytes_total {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) (k : PageRecordKind)
    (hk : Imaged k) (s : Slice k.Elem) (fits : ∀ x ∈ s.val, ElementFits k x) :
    ∃ n, k.record.decoded_bytes s = Result.ok n := by
  have default {T : Type} (x : T) : ∃ n, snapshot.pages.Footprint.indirect_bytes.default x = Result.ok n :=
    ⟨_, rfl⟩
  cases k <;> simp only [Imaged] at hk
  · exact decoded_bytes_total _ s fun x _ => default x
  · exact decoded_bytes_total _ s fun x _ => pair_total alloc.sync.ArcStr.Insts.Leap_kernelSnapshotPagesFootprint x (arcStr_total host x.1)
  · exact decoded_bytes_total _ s fun x hx => pair_total env.NameKey.Insts.Leap_kernelSnapshotPagesFootprint x (nameKey_total host x.1 (fits x hx))
  · exact decoded_bytes_total _ s fun x hx => decl_total host x
  · exact decoded_bytes_total _ s fun x _ => pair_total level_ast.Univ.Insts.Leap_kernelSnapshotPagesFootprint x (default x.1)
  · exact decoded_bytes_total _ s fun x _ => default x
  · exact decoded_bytes_total _ s fun x _ => default x
  · exact decoded_bytes_total _ s fun x hx => arcBigUint_total host x (fits x hx)
  · exact decoded_bytes_total _ s fun x _ => arcStr_total host x
  · exact decoded_bytes_total _ s fun x hx => arcString_total host x
  · exact decoded_bytes_total _ s fun x hx => nameKey_total host x (fits x hx)
  · exact decoded_bytes_total _ s fun x _ => default x
  · exact decoded_bytes_total _ s fun x _ => default x

/-- `bytes` returns at most `len` bytes. -/
theorem bytes_length {image : flat.Image} {lo hi len : U32} {s : Slice U8}
    (h : snapshot.decode.bytes image lo hi len = Result.ok s) : s.val.length ≤ len.val := by
  unfold snapshot.decode.bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨offset, -, h⟩ := bind_eq_ok h
  obtain ⟨bytes, -, h⟩ := bind_eq_ok h
  obtain ⟨i5, h5, h⟩ := bind_eq_ok h
  have hlen : (UScalar.cast UScalarTy.Usize len).val = len.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
  have hi5 : i5.val = offset.val + len.val := by
    simp only [core.option.Option.expect, Result.ofOption] at h5
    split at h5
    · rename_i z hz
      cases Result.ok_injective h5
      have := Usize.checked_add_bv_spec offset (UScalar.cast UScalarTy.Usize len)
      rw [hz] at this
      omega
    · exact absurd h5 (by simp)
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp [List.slice_length]
    omega
  · exact absurd h (by simp)

theorem foldr_lt (l : List U8) : l.foldr (fun b n => b.val + 256 * n) 0 < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    have : b.val ≤ 255 := by scalar_tac
    omega

theorem bitsFit_of_bytes (l : List U8) (hl : l.length < 2 ^ 32) :
    BitsFit ⟨l.foldr (fun b n => b.val + 256 * n) 0⟩ := by
  unfold BitsFit
  have hlt := foldr_lt l
  rw [show (256 : Nat) ^ l.length = 2 ^ (8 * l.length) by rw [pow_mul]; norm_num] at hlt
  generalize l.foldr (fun b n => b.val + 256 * n) 0 = n at hlt ⊢
  dsimp only
  have hbits : (if n = 0 then 0 else n.log2 + 1) ≤ 8 * l.length := by
    split
    · omega
    · rename_i hn
      have := (Nat.log2_lt hn).2 hlt
      omega
  rw [U64.max_eq]
  omega

theorem decode_nat_fits {image : flat.Image} {i : Usize} {x : alloc.sync.Arc num_bigint.biguint.BigUint}
    (h : snapshot.decode.decode_nat image i = Result.ok x) : BitsFit (alloc.sync.Arc.deref x) := by
  unfold snapshot.decode.decode_nat at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases Result.ok_injective hbu
  have := bytes_length hs
  exact bitsFit_of_bytes _ (by scalar_tac)

theorem decode_name_fits {image : flat.Image} {i : Usize} {x : env.NameKey}
    (h : snapshot.decode.decode_name image i = Result.ok x) : NameKeyFits x := by
  unfold snapshot.decode.decode_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; trivial
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; trivial
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨len, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases Result.ok_injective hbu
    have := bytes_length hs
    exact bitsFit_of_bytes _ (by scalar_tac)
  · exact absurd h (by simp)

theorem decode_elementFits (k : PageRecordKind) {image : flat.Image} {idx : Usize} {x : k.Elem}
    (h : k.record.decode image idx = Result.ok x) : ElementFits k x := by
  cases k
  case PairNameKeyU32 =>
    change snapshot.decode.decode_name_entry image idx = Result.ok x at h
    unfold snapshot.decode.decode_name_entry at h
    obtain ⟨nk, hnk, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact decode_name_fits hnk
  case ArcBigUint =>
    change snapshot.decode.decode_nat image idx = Result.ok x at h
    exact decode_nat_fits h
  case NameKey =>
    change snapshot.decode.decode_name image idx = Result.ok x at h
    exact decode_name_fits h
  all_goals trivial

/-- The charge returns on every page of decoded elements, the only pages `Cache::decode_page` charges. -/
theorem decodedBytes_of_decoded {b : Leap.Statement.BuildIdentity} (host : Leap.Statement.StdLibAndImagePremises b) (k : PageRecordKind)
    (hk : Imaged k) (image : flat.Image) (s : Slice k.Elem)
    (hs : ∀ x ∈ s.val, ∃ idx, k.record.decode image idx = Result.ok x) :
    ∃ n, k.record.decoded_bytes s = Result.ok n :=
  decodedBytes_total host k hk s fun x hx => let ⟨_, h⟩ := hs x hx; decode_elementFits k h

end Leap.Host.Transfer
