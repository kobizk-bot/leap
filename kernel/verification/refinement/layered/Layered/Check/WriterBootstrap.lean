import Layered.Check.WriterDecodes

/-!
# Bootstrap Registry Decomposition (`EncodeBootstrapRegistrySpec`)

Decomposes `EncodeBootstrapRegistrySpec` (`Layered.Check.WriterDecodes`) along the layout
`encode_bootstrap_registry_head` and `stream_bootstrap_modules` (`artifact/io/bootstrap.rs`) write:
the header (magic, toolchain, the section identities, zero padding to a 4-byte boundary), the owner
table of every declaration in name order, and per section its module name, direct dependencies and
encoded tables.

- `bootLayout` is that byte layout as a pure function (split into `bootHeadLayout ++ bootModulesLayout`);
- `EncodeBootstrapHeadLayoutSpec`: a returning `encode_bootstrap_registry_head` writes `bootHeadLayout`
  of the sections' identities and of an owner list that is a permutation of every `(name, ordinal, row)`
  declaration triple of the sections sorted by name (`SortUnstableByKeyLaw`);
- `streamBootstrapModules_spec`: a returning `stream_bootstrap_modules` appends `bootModulesLayout`
  for the sections' modules into `BOOTSTRAP`;
- `decodeRegistry_bootLayout`: `decodeRegistry` reads `bootLayout` back;
- `encode_bootstrap_registry_of_parts`: combining head and streamed tail gives `EncodeBootstrapRegistrySpec`.
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Refinement.Models

/-! ### 1. The byte layout -/

/-- One section identity: module id, digest, provenance byte. -/
def encIdentity (i : BootIdentity) : List UInt8 := le32 i.module ++ i.digest ++ [UInt8.ofNat i.provenance]

/-- Magic, toolchain, the counted identities, and zero padding to a 4-byte boundary. -/
def bootHeader (toolchain : List UInt8) (ids : List BootIdentity) : List UInt8 :=
  let h := bootMagic ++ toolchain ++ le32 ids.length ++ ids.flatMap encIdentity
  h ++ List.replicate ((4 - h.length % 4) % 4) 0

/-- The counted owner table: `(ordinal, row)` per declaration. -/
def encOwners (owners : List (Nat × Nat)) : List UInt8 :=
  le32 owners.length ++ owners.flatMap fun p => le32 p.1 ++ le32 p.2

/-- The registry layout `encode_bootstrap_registry_head` + `stream_bootstrap_modules` writes. -/
def bootLayout (toolchain : List UInt8) (ids : List BootIdentity) (owners : List (Nat × Nat))
    (modules : List (List UInt8)) : List UInt8 :=
  bootHeader toolchain ids ++ encOwners owners ++ modules.flatten

/-! ### 2. The encoder writes the layout -/

/-- Declaration `row` of section `ordinal` has name `name` in `input`'s installed artifacts. -/
def OwnerTriple (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (t : Nat × Nat × Nat) : Prop :=
  ∃ (hord : t.2.1 < sections.val.length) (inst : parse.artifact.Installed) (c : Usize) (nm : U32),
    lookupArtifactInMap input.views.artifacts (sections.val[t.2.1]'hord).1 = Result.ok (some inst) ∧
    storage.packed.MappedArtifactRows.declaration_count inst.rows = Result.ok c ∧
    t.2.2 < c.val ∧
    (∀ ix : Usize, ix.val = t.2.2 →
      storage.packed.MappedArtifactRows.declaration inst.rows ix = Result.ok (some nm)) ∧
    nm.val = t.1

/-- A returning `encode_bootstrap_registry_head` writes the header and sorted owner table of
`bootLayout` and validates every section's module name and direct-import lengths. -/
def EncodeBootstrapHeadLayoutSpec : Prop :=
  ∀ (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (toolchain : Array U8 32#usize) (reg : alloc.vec.Vec U8),
    Leap.Statement.SortUnstableByKeyLaw →
    BootstrapViewsOK input sections →
    parse.artifact.io.bootstrap.encode_bootstrap_registry_head input sections toolchain = Result.ok (.Ok reg) →
    ∃ (ids : List BootIdentity) (triples : List (Nat × Nat × Nat)),
      u8ListToUInt8 reg.val = bootHeader (u8ListToUInt8 toolchain.val) ids ++
        encOwners (triples.map fun t => (t.2.1, t.2.2)) ∧
      ids.length = sections.val.length ∧
      (∀ t, t ∈ triples ↔ OwnerTriple input sections t) ∧ triples.Nodup ∧
      triples.Pairwise (fun a b => a.1 ≤ b.1) ∧
      ids.length < 2 ^ 32 ∧ triples.length < 2 ^ 32 ∧
      (∀ t ∈ triples, t.2.1 < 2 ^ 32 ∧ t.2.2 < 2 ^ 32) ∧
      ∀ (ord : Nat) (hord : ord < sections.val.length),
        let p := sections.val[ord]'hord
        ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
          lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
          displayView inst.«name» = some nmStr ∧
          storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
          ids[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩ ∧
          nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32


private theorem u8ListToUInt8_append (a b : List U8) :
    u8ListToUInt8 (a ++ b) = u8ListToUInt8 a ++ u8ListToUInt8 b :=
  List.map_append ..

private theorem u8ListToUInt8_length (a : List U8) : (u8ListToUInt8 a).length = a.length :=
  List.length_map ..

private theorem natOfBytesLE_u8ListToUInt8 :
    ∀ bs : List U8, natOfBytesLE (u8ListToUInt8 bs) = leValue (bs.map U8.bv)
  | [] => rfl
  | b :: bs => by
    simp only [u8ListToUInt8, List.map_cons, natOfBytesLE, leValue, UInt8.toNat_ofNat']
    have hb : b.val % 2 ^ 8 = b.bv.toNat := Nat.mod_eq_of_lt b.bv.isLt
    rw [hb]
    exact congrArg (fun x => b.bv.toNat + 256 * x) (natOfBytesLE_u8ListToUInt8 bs)

private theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem eq_le32_of_natOfBytesLE {bs : List UInt8} {n : Nat}
    (hlen : bs.length = 4) (hv : natOfBytesLE bs = n) : bs = le32 n := by
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [natOfBytesLE] at hv
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [le32, List.cons.injEq, and_true]
  exact ⟨uint8_eq_of_toNat (by simp [UInt8.toNat_ofNat']; omega),
    uint8_eq_of_toNat (by simp [UInt8.toNat_ofNat']; omega),
    uint8_eq_of_toNat (by simp [UInt8.toNat_ofNat']; omega),
    uint8_eq_of_toNat (by simp [UInt8.toNat_ofNat']; omega)⟩

private theorem u8ListToUInt8_le32 (w : U32) :
    u8ListToUInt8 (core.num.U32.to_le_bytes w).val = le32 w.val := by
  apply eq_le32_of_natOfBytesLE
  · rw [u8ListToUInt8_length]; exact (core.num.U32.to_le_bytes w).property
  · rw [natOfBytesLE_u8ListToUInt8]
    have h : (core.num.U32.to_le_bytes w).val.map U8.bv = w.bv.toLEBytes := by
      simp [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    rw [h, leValue_toLEBytes _ _ (by rfl)]
    rfl

private theorem byteArray_toList_eq_boot (bs : ByteArray) : bs.toList = bs.data.toList := by
  have h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r hi ih =>
      rw [ih, List.reverse_cons, List.append_assoc]
      congr 1
      have hi' : i < bs.data.toList.length := by rw [_root_.Array.length_toList]; exact hi
      rw [List.drop_eq_getElem_cons hi']
      simp only [List.singleton_append, List.cons.injEq, and_true, _root_.Array.getElem_toList]
      exact getElem!_pos bs.data i hi
    | case2 i r hi =>
      have hi' : bs.data.toList.length ≤ i := by rw [_root_.Array.length_toList]; exact Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hi', List.append_nil]
  simpa [ByteArray.toList] using h 0 ([])

private theorem u8ListToUInt8_of_displayView {s : Str} {ds : String} (h : displayView s = some ds) :
    u8ListToUInt8 s.val = ds.toUTF8.toList := by
  unfold displayView String.fromUTF8? at h
  split at h
  · rename_i hvalid
    cases Option.some.inj h
    have hto : (String.fromUTF8 { data := (s.val.map (fun b => b.val.toUInt8)).toArray } hvalid).toUTF8 =
        { data := (s.val.map (fun b => b.val.toUInt8)).toArray } := rfl
    rw [hto, byteArray_toList_eq_boot]
    rfl
  · cases h

private theorem u8ListToUInt8_magic :
    u8ListToUInt8 parse.artifact.io.bootstrap.MAGIC.val = bootMagic := by
  unfold parse.artifact.io.bootstrap.MAGIC bootMagic u8ListToUInt8
  simp [Array.to_slice, Array.make_val]

private theorem wire_writer_byte_val {w w' : parse.artifact.wire.Writer} {b : U8}
    (h : parse.artifact.wire.Writer.byte w b = Result.ok w') :
    w'.bytes.val = w.bytes.val ++ [b] := by
  unfold parse.artifact.wire.Writer.byte at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.push at hv
  dsimp only at hv
  split at hv
  · cases Result.ok_injective hv
    rw [alloc.vec.Vec.from_val, List.concat_eq_append]
  · exact (fail_not_ok hv).elim

private theorem wire_writer_u32_val {w w' : parse.artifact.wire.Writer} {x : U32}
    (h : parse.artifact.wire.Writer.u32 w x = Result.ok w') :
    u8ListToUInt8 w'.bytes.val = u8ListToUInt8 w.bytes.val ++ le32 x.val := by
  unfold parse.artifact.wire.Writer.u32 at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hve := vec_extend_from_slice_val (fun _ => rfl) hv
  simp only [Array.to_slice, Slice.from_val] at hve
  rw [hve, u8ListToUInt8_append, u8ListToUInt8_le32]

private theorem index32_ok_val {n : Usize} {v : U32}
    (h : parse.artifact.wire.index32 n = Result.ok (.Ok v)) :
    v.val = n.val ∧ n.val < 2 ^ 32 := by
  unfold parse.artifact.wire.index32 at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n
  rw [hr, WP.spec_ok] at hsp
  cases r with
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | Ok x =>
    unfold core.result.Result.map_err at h
    cases Result.ok_injective h
    by_cases hle : n.val ≤ U32.max
    · obtain ⟨x', hx', hxv⟩ := hsp.1 hle
      cases hx'
      have hvLt : v.val < 2 ^ 32 := v.bv.isLt
      exact ⟨hxv, by omega⟩
    · exact absurd (hsp.2 (by omega)) (by simp)

private theorem wire_writer_count_ok {w w' : parse.artifact.wire.Writer} {n : Usize}
    (h : parse.artifact.wire.Writer.count w n = Result.ok (.Ok (), w')) :
    u8ListToUInt8 w'.bytes.val = u8ListToUInt8 w.bytes.val ++ le32 n.val ∧ n.val < 2 ^ 32 := by
  unfold parse.artifact.wire.Writer.count at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hOk
  | Ok v =>
    obtain ⟨w1, hw1, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hv, hlt⟩ := index32_ok_val hr
    exact ⟨by rw [wire_writer_u32_val hw1, hv], hlt⟩

private def le32U8 (n : Nat) : List U8 :=
  [⟨BitVec.ofNat 8 (n % 256)⟩, ⟨BitVec.ofNat 8 (n / 256 % 256)⟩,
   ⟨BitVec.ofNat 8 (n / 65536 % 256)⟩, ⟨BitVec.ofNat 8 (n / 16777216 % 256)⟩]

private theorem u8ListToUInt8_le32U8 (n : Nat) :
    u8ListToUInt8 (le32U8 n) = le32 n := by
  simp only [le32U8, le32, u8ListToUInt8, List.map_cons, List.map_nil]
  have h8 : ∀ k, (⟨BitVec.ofNat 8 (k % 256)⟩ : U8).val = k % 256 := fun k => by
    change (BitVec.ofNat 8 (k % 256)).toNat = k % 256
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.mod_lt k (by decide))
  simp [h8]

private theorem u8ListToUInt8_inj : Function.Injective u8ListToUInt8 := by
  intro a b h
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp [u8ListToUInt8] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [u8ListToUInt8] at h
    | cons y ys =>
      simp only [u8ListToUInt8, List.map_cons, List.cons.injEq] at h
      have hxy : x = y := by
        apply UScalar.eq_of_val_eq
        have hx := congrArg UInt8.toNat h.1
        rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at hx
        have hxlt : x.val < 2 ^ 8 := x.bv.isLt
        have hylt : y.val < 2 ^ 8 := y.bv.isLt
        rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hx
        exact hx
      exact congrArg₂ List.cons hxy (ih h.2)

private theorem to_le_bytes_eq_le32U8 (w : U32) :
    (core.num.U32.to_le_bytes w).val = le32U8 w.val :=
  u8ListToUInt8_inj ((u8ListToUInt8_le32 w).trans (u8ListToUInt8_le32U8 w.val).symm)

private theorem artifact_map_index_eq
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {k : U32} {inst : alloc.sync.Arc parse.artifact.Installed}
    (h : storage.Map.Insts.CoreOpsIndexIndexShared0QV.index U32.Insts.CoreHashHash
      core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32)
      PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m k = Result.ok inst) :
    lookupArtifactInMap m k = Result.ok (some inst) := by
  unfold storage.Map.Insts.CoreOpsIndexIndexShared0QV.index at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect, ofOption] at h
  | some v =>
    simp only [core.option.Option.expect, ofOption] at h
    cases Result.ok_injective h
    exact ho

private theorem lawfulRustOrd_u32 :
    Leap.Statement.LawfulRustOrd core.cmp.OrdU32 (fun a b : U32 => compare a.val b.val) := by
  refine ⟨⟨fun a => by simp [Ord.compare, compareOfLessAndEq],
    fun a b => by
      simp only [Ord.compare, compareOfLessAndEq]
      split <;> split <;> (try split) <;> simp <;> omega,
    fun a b c hab hbc => by
      simp only [Ord.compare, compareOfLessAndEq] at hab hbc ⊢
      split at hab <;> [skip; (split at hab <;> [skip; exact absurd rfl hab])]
      · split at hbc <;> [skip; (split at hbc <;> [skip; exact absurd rfl hbc])]
        · split <;> [simp; (split <;> [simp; omega])]
        · split <;> [simp; (split <;> [simp; omega])]
      · split at hbc <;> [skip; (split at hbc <;> [skip; exact absurd rfl hbc])]
        · split <;> [simp; (split <;> [simp; omega])]
        · split <;> [simp; (split <;> [simp; omega])]⟩,
    fun a b => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · change Result.ok (core.cmp.impls.PartialOrdU32.lt a b) = Result.ok (compare a.val b.val == .lt)
    congr 1
    unfold core.cmp.impls.PartialOrdU32.lt
    by_cases hlt : a.val < b.val <;> by_cases heq : a.val = b.val <;>
      simp [Ord.compare, compareOfLessAndEq, hlt, heq]
  · change Result.ok (core.cmp.impls.PartialOrdU32.le a b) = Result.ok (compare a.val b.val != .gt)
    congr 1
    unfold core.cmp.impls.PartialOrdU32.le
    by_cases hlt : a.val < b.val
    · simp [Ord.compare, compareOfLessAndEq, hlt, Nat.le_of_lt hlt]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hgt : ¬ a.val ≤ b.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hgt]
  · change Result.ok (core.cmp.impls.PartialOrdU32.gt a b) = Result.ok (compare a.val b.val == .gt)
    congr 1
    unfold core.cmp.impls.PartialOrdU32.gt
    by_cases hlt : a.val < b.val
    · have hngt : ¬ b.val < a.val := by omega
      simp [Ord.compare, compareOfLessAndEq, hlt, hngt]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hgt : b.val < a.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hgt]
  · change Result.ok (core.cmp.impls.PartialOrdU32.ge a b) = Result.ok (compare a.val b.val != .lt)
    congr 1
    unfold core.cmp.impls.PartialOrdU32.ge
    by_cases hlt : a.val < b.val
    · have hnge : ¬ b.val ≤ a.val := by omega
      simp [Ord.compare, compareOfLessAndEq, hlt, hnge]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hge : b.val ≤ a.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hge]

private theorem bootstrap_pad_loop_spec :
    ∀ (w w' : parse.artifact.wire.Writer),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop0 w = Result.ok w' →
      u8ListToUInt8 w'.bytes.val =
        u8ListToUInt8 w.bytes.val ++ List.replicate ((4 - w.bytes.val.length % 4) % 4) 0 := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop0
  intro loop ih w w' hcall
  dsimp only at hcall
  obtain ⟨rem, hrem, hcall⟩ := bind_eq_ok hcall
  have hremVal : rem.val = w.bytes.val.length % 4 := by
    have h4 : (4#usize : Usize).val = 4 := by scalar_tac
    have hsp := Usize.rem_spec (x := alloc.vec.Vec.len w.bytes) (y := 4#usize) (by omega)
    rw [hrem, WP.spec_ok] at hsp
    have hlen : (alloc.vec.Vec.len w.bytes).val = w.bytes.val.length := alloc.vec.Vec.len_val w.bytes
    rw [h4, hlen] at hsp
    exact hsp
  split at hcall
  · rename_i hne
    have hne0 : w.bytes.val.length % 4 ≠ 0 := by
      intro hz
      have : rem = 0#usize := UScalar.eq_of_val_eq (by rw [hremVal, hz]; rfl)
      simp [this] at hne
    obtain ⟨w1, hw1, hcall⟩ := bind_eq_ok hcall
    have hw1b := wire_writer_byte_val hw1
    have hrest := ih w1 w' hcall
    rw [hrest, hw1b, u8ListToUInt8_append, List.append_assoc, List.length_append, List.length_singleton]
    have hstep : (4 - w.bytes.val.length % 4) % 4 = (4 - (w.bytes.val.length + 1) % 4) % 4 + 1 := by omega
    rw [hstep, List.replicate_succ]
    rfl
  · rename_i heq
    cases Result.ok_injective hcall
    have hz : w.bytes.val.length % 4 = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      rw [← hremVal, heq]; rfl
    simp [hz]

private theorem bootstrap_owners_write_loop_spec :
    ∀ (iter : core.slice.iter.Iter (U32 × U32 × U32)) (w w' : parse.artifact.wire.Writer),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop0 iter w = Result.ok w' →
      u8ListToUInt8 w'.bytes.val =
        u8ListToUInt8 w.bytes.val ++
          (iter.slice.val.drop iter.i).flatMap fun t => le32 t.2.1.val ++ le32 t.2.2.val := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop0
  intro loop ih iter w w' hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    obtain ⟨w1, hw1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨w2, hw2, hcall⟩ := bind_eq_ok hcall
    have hrest := ih _ w2 w' hcall
    rw [hrest, wire_writer_u32_val hw2, wire_writer_u32_val hw1, List.drop_eq_getElem_cons hlt',
      List.flatMap_cons]
    simp only [List.append_assoc]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    have hge' : iter.slice.val.length ≤ iter.i := Nat.le_of_not_lt (by simpa [Slice.len] using hge)
    simp [List.drop_eq_nil_of_le hge']

private theorem bootstrap_modules_check_loop_spec (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) (toolchain : Array U8 32#usize)
    (s : Slice U8)
    (hv : BootstrapViewsOK input sections) :
    ∀ (iter : core.slice.iter.Iter (U32 × Array U8 32#usize))
      (w : parse.artifact.wire.Writer) (out : alloc.vec.Vec U8),
      iter.slice = sections →
      iter.i ≤ sections.val.length →
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop1
        iter input toolchain w s = Result.ok (Sum.inl out) →
      out = w.bytes ∧
      ∀ (j : Nat) (hj : iter.i + j < sections.val.length),
        let p := sections.val[iter.i + j]'hj
        ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
          lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
          displayView inst.«name» = some nmStr ∧
          storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
          nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32 := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop1
  intro loop ih iter w out hslice hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < sections.val.length := by rw [← hslice]; simpa [Slice.len] using hlt
    obtain ⟨inst, hinst, hcall⟩ := bind_eq_ok hcall
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
    unfold core.str.Str.as_bytes at hs2
    cases Result.ok_injective hs2
    obtain ⟨r, hr, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
    cases s3 with
    | inl r1 => cases Result.ok_injective hcall
    | inr t =>
      cases r with
      | Err _ => cases Result.ok_injective hs3
      | Ok _ =>
        obtain ⟨r1, hr1, hs3⟩ := bind_eq_ok hs3
        cases r1 with
        | Err _ => cases Result.ok_injective hs3
        | Ok _ =>
          cases Result.ok_injective hs3
          have hlk := artifact_map_index_eq hinst
          simp only [List.get_eq_getElem] at hlk
          have hmodEq : (iter.slice.val[iter.i]'(by simpa [Slice.len] using hlt)).1 =
              (sections.val[iter.i]'hlt').1 := by subst hslice; rfl
          rw [hmodEq] at hlk
          obtain ⟨inst', nmStr, tblBytes, _, _, _, _, hlk', hdv', htbl', _⟩ := hv.modulesOK iter.i hlt'
          rw [hlk'] at hlk
          have hinstEq : inst' = inst := Option.some.inj (Result.ok_injective hlk)
          rw [hinstEq] at hlk' hdv' htbl'
          obtain ⟨-, hnmLt⟩ := index32_ok_val hr
          obtain ⟨-, hdirLt⟩ := index32_ok_val hr1
          have hnmLenS : (Slice.len (inst : parse.artifact.Installed).«name»).val =
              (inst : parse.artifact.Installed).«name».val.length := Slice.len_val _
          have hdirLenV : (alloc.vec.Vec.len (inst : parse.artifact.Installed).direct).val =
              (inst : parse.artifact.Installed).direct.val.length := alloc.vec.Vec.len_val _
          rw [hnmLenS] at hnmLt
          rw [hdirLenV] at hdirLt
          have hdvBytes : u8ListToUInt8 (inst : parse.artifact.Installed).«name».val = nmStr.toUTF8.toList :=
            u8ListToUInt8_of_displayView hdv'
          have hnmLen : nmStr.toUTF8.toList.length < 2 ^ 32 := by
            rw [← hdvBytes, u8ListToUInt8_length]; exact hnmLt
          obtain ⟨hout, hmodsRest⟩ :=
            ih { slice := iter.slice, i := iter.i + 1 } w out hslice (by dsimp only; omega) hcall
          refine ⟨hout, fun j hj => ?_⟩
          cases j with
          | zero =>
            simp only [Nat.add_zero]
            exact ⟨inst, nmStr, tblBytes, hlk', hdv', htbl', hnmLen, hdirLt⟩
          | succ j' =>
            have hj' : iter.i + 1 + j' < sections.val.length := by omega
            have hidx : iter.i + (j' + 1) = iter.i + 1 + j' := by omega
            simp only [hidx]
            exact hmodsRest j' hj'
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    have hge' : sections.val.length ≤ iter.i := by
      rw [← hslice]; exact Nat.le_of_not_lt (by simpa [Slice.len] using hge)
    exact ⟨rfl, fun j hj => by omega⟩

private theorem bootstrap_rows_collect_loop_spec (input : parse.Input)
    (toolchain : Array U8 32#usize) (w : parse.artifact.wire.Writer)
    (ordU : Usize) (modU : U32) (a : Array U8 32#usize)
    (iter1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize)))
    (ordU1 : Usize) (modU1 : U32) (ord32 : U32)
    (inst : alloc.sync.Arc parse.artifact.Installed) (count : Usize) (s : Slice U8) :
    ∀ (iter : core.ops.range.Range Usize) (owners : alloc.vec.Vec (U32 × U32 × U32))
      (inp' : parse.Input) (w' : parse.artifact.wire.Writer) (owners' : alloc.vec.Vec (U32 × U32 × U32)),
      iter.end = count →
      iter.start.val ≤ count.val →
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop2
        iter input toolchain w owners ordU modU a iter1 ordU1 modU1 ord32 inst count s =
        Result.ok (Sum.inl (inp', w', owners')) →
      inp' = input ∧ w' = w ∧
      ∃ added : List (U32 × U32 × U32),
        owners'.val = owners.val ++ added ∧
        added.length = count.val - iter.start.val ∧
        ∀ (j : Nat) (hj : j < added.length),
          (added[j]'hj).2.1 = ord32 ∧
          (added[j]'hj).2.2.val = iter.start.val + j ∧
          ∀ ix : Usize, ix.val = iter.start.val + j →
            storage.packed.MappedArtifactRows.declaration inst.rows ix = Result.ok (some (added[j]'hj).1) := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop2
  intro loop ih iter owners inp' w' owners' hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter2⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize_spec hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst2, hend2⟩ := hstep hlt
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨o1, ho1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨r, hr, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inl r1 => cases Result.ok_injective hcall
    | inr t =>
      cases r with
      | Err _ =>
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
      | Ok nm =>
        obtain ⟨r1, hr1, hs1⟩ := bind_eq_ok hs1
        cases r1 with
        | Err _ => cases Result.ok_injective hs1
        | Ok row32 =>
          obtain ⟨owners1, hpush, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          have ho1Eq : o1 = some nm := by
            cases o1 with
            | none => simp [core.option.Option.ok_or] at hr
            | some x =>
              simp only [core.option.Option.ok_or] at hr
              cases Result.ok_injective hr; rfl
          rw [ho1Eq] at ho1
          obtain ⟨hrowVal, _⟩ := index32_ok_val hr1
          have hpushVal : owners1.val = owners.val ++ [(nm, ord32, row32)] := by
            unfold alloc.vec.Vec.push at hpush
            dsimp only at hpush
            split at hpush
            · cases Result.ok_injective hpush
              rw [alloc.vec.Vec.from_val, List.concat_eq_append]
            · exact (fail_not_ok hpush).elim
          obtain ⟨hi2Eq, hw1Eq, addedRest, hown', hlenRest, haddedRest⟩ :=
            ih iter2 owners1 inp' w' owners' (hend2.trans hend) (by rw [hst2, hend] at *; omega) hcall
          refine ⟨hi2Eq, hw1Eq, (nm, ord32, row32) :: addedRest,
            by rw [hown', hpushVal, List.append_assoc]; rfl,
            by rw [List.length_cons, hlenRest, hst2]; rw [hend] at hlt; omega, fun j hj => ?_⟩
          cases j with
          | zero =>
            refine ⟨rfl, by simp [hrowVal], fun ix hix => ?_⟩
            have hixEq : ix = iter.start := UScalar.eq_of_val_eq (by simpa using hix)
            rw [hixEq]; exact ho1
          | succ j' =>
            have hj' : j' < addedRest.length := by simpa using hj
            obtain ⟨ho', hr', hd'⟩ := haddedRest j' hj'
            simp only [List.getElem_cons_succ]
            refine ⟨ho', by rw [hr', hst2]; omega, fun ix hix => hd' ix (by rw [hst2]; omega)⟩
  · obtain ⟨hoNone, _⟩ := hdone (by omega)
    rw [hoNone] at hcall
    have hinj := Sum.inl.inj (Result.ok_injective hcall)
    obtain ⟨h1, h23⟩ := Prod.mk.inj hinj
    obtain ⟨h2, h3⟩ := Prod.mk.inj h23
    refine ⟨h1.symm, h2.symm, [], by simp [h3], by simp only [List.length_nil]; rw [← hend]; omega, fun j hj => by simp at hj⟩

private def toNatTriple (t : U32 × U32 × U32) : Nat × Nat × Nat := (t.1.val, t.2.1.val, t.2.2.val)

private theorem bootstrap_owners_collect_and_write_spec (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) (toolchain : Array U8 32#usize) (s : Slice U8)
    (hkl : Leap.Statement.SortUnstableByKeyLaw) (hv : BootstrapViewsOK input sections) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize)))
      (w : parse.artifact.wire.Writer) (owners : alloc.vec.Vec (U32 × U32 × U32)) (out : alloc.vec.Vec U8),
      iter.iter.slice = sections →
      iter.count.val = iter.iter.i →
      iter.iter.i ≤ sections.val.length →
      (owners.val.map toNatTriple).Nodup →
      (∀ t, t ∈ owners.val.map toNatTriple ↔ OwnerTriple input sections t ∧ t.2.1 < iter.iter.i) →
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1
        sections iter input toolchain w owners s = Result.ok (Sum.inl out) →
      ∃ (triples : List (Nat × Nat × Nat)),
        u8ListToUInt8 out.val =
          u8ListToUInt8 w.bytes.val ++ encOwners (triples.map fun t => (t.2.1, t.2.2)) ∧
        (∀ t, t ∈ triples ↔ OwnerTriple input sections t) ∧ triples.Nodup ∧
        triples.Pairwise (fun a b => a.1 ≤ b.1) ∧
        triples.length < 2 ^ 32 ∧
        (∀ t ∈ triples, t.2.1 < 2 ^ 32 ∧ t.2.2 < 2 ^ 32) ∧
        ∀ (ord : Nat) (hord : ord < sections.val.length),
          let p := sections.val[ord]'hord
          ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
            lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
            displayView inst.«name» = some nmStr ∧
            storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
            nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32 := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1
  intro loop ih iter w owners out hslice hcnt hle hnd hmem hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  unfold core.iter.traits.iterator.IteratorSliceIter at hnext0
  dsimp only at hnext0
  unfold core.slice.iter.IteratorSliceIter.next at hnext0
  split at hnext0
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext0)
    obtain ⟨cnt1, hcnt1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.iter.i < sections.val.length := by rw [← hslice]; simpa [Slice.len] using hlt
    have hcnt1Val : cnt1.val = iter.iter.i + 1 := by
      have hsp := Usize.add_spec (x := iter.count) (y := 1#usize)
      have h1 : (1#usize : Usize).val = 1 := by scalar_tac
      have hmax := sections.property
      have hok := hsp (by omega)
      rw [hcnt1, WP.spec_ok] at hok; omega
    obtain ⟨r, hr, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inl r1 => cases Result.ok_injective hcall
    | inr t =>
      cases r with
      | Err _ => cases Result.ok_injective hs1
      | Ok ord32 =>
        obtain ⟨hord32Val, _⟩ := index32_ok_val hr
        rw [hcnt] at hord32Val
        obtain ⟨inst, hinst, hs1⟩ := bind_eq_ok hs1
        simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hs1
        obtain ⟨count, hcount, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inr r1 => cases Result.ok_injective hs1
        | inl triple =>
          rcases triple with ⟨i2, w1, owners1⟩
          cases Result.ok_injective hs1
          have hlk := artifact_map_index_eq hinst
          simp only [List.get_eq_getElem] at hlk
          have hmodEq : (iter.iter.slice.val[iter.iter.i]'(by simpa [Slice.len] using hlt)).1 =
              (sections.val[iter.iter.i]'hlt').1 := by subst hslice; rfl
          rw [hmodEq] at hlk
          obtain ⟨hi2Eq, hw1Eq, added, hown1, haddedLen, haddedAt⟩ :=
            bootstrap_rows_collect_loop_spec input toolchain w iter.count _ _ _ iter.count _ ord32 inst count s
              _ owners i2 w1 owners1 rfl (Nat.zero_le _) hs2
          rw [hi2Eq, hw1Eq] at hcall
          have h0U : (0#usize : Usize).val = 0 := by scalar_tac
          simp only [h0U, Nat.sub_zero, Nat.zero_add] at haddedLen haddedAt
          have haddedNd : (added.map toNatTriple).Nodup := by
            rw [List.nodup_iff_injective_getElem]
            intro a b hEq
            have ha : a.val < added.length := by simpa using a.isLt
            have hb : b.val < added.length := by simpa using b.isLt
            simp only [List.getElem_map, toNatTriple, Prod.mk.injEq] at hEq
            have hja := (haddedAt a.val ha).2.1
            have hjb := (haddedAt b.val hb).2.1
            exact Fin.ext (by omega)
          have haddedDisj : ∀ x ∈ owners.val.map toNatTriple, x ∉ added.map toNatTriple := by
            intro x hx hxa
            have hxLt := ((hmem x).mp hx).2
            rw [List.mem_map] at hxa
            obtain ⟨y, hy, rfl⟩ := hxa
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
            have hyOrd := (haddedAt j hj).1
            simp only [toNatTriple, hyOrd, hord32Val] at hxLt
            omega
          have hnd1 : (owners1.val.map toNatTriple).Nodup := by
            rw [hown1, List.map_append]
            exact List.nodup_append.mpr ⟨hnd, haddedNd, fun a ha b hb hEq => haddedDisj a ha (hEq ▸ hb)⟩
          have hmem1 : ∀ x, x ∈ owners1.val.map toNatTriple ↔
              OwnerTriple input sections x ∧ x.2.1 < iter.iter.i + 1 := by
            intro x
            rw [hown1, List.map_append, List.mem_append, hmem]
            constructor
            · rintro (⟨hOT, hltI⟩ | hxA)
              · exact ⟨hOT, by omega⟩
              · rw [List.mem_map] at hxA
                obtain ⟨y, hy, rfl⟩ := hxA
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
                obtain ⟨ho', hr', hd'⟩ := haddedAt j hj
                refine ⟨⟨by simp [toNatTriple, ho', hord32Val]; exact hlt', inst, count, (added[j]'hj).1,
                  by simp [toNatTriple, ho', hord32Val]; exact hlk,
                  hcount, by simp [toNatTriple, hr']; omega,
                  fun ix hix => by simp only [toNatTriple, hr'] at hix; exact hd' ix hix, rfl⟩,
                  by simp [toNatTriple, ho', hord32Val]⟩
            · rintro ⟨hOT, hlt1⟩
              by_cases hltI : x.2.1 < iter.iter.i
              · exact Or.inl ⟨hOT, hltI⟩
              · right
                have hordEq : x.2.1 = iter.iter.i := by omega
                obtain ⟨hord', inst', c', nm', hlk', hc', hltC', hd', hnm'⟩ := hOT
                simp only [hordEq] at hlk'
                rw [hlk] at hlk'
                cases Option.some.inj (Result.ok_injective hlk')
                rw [hcount] at hc'
                cases Result.ok_injective hc'
                have hjLt : x.2.2 < added.length := by omega
                obtain ⟨ho', hr', hdA⟩ := haddedAt x.2.2 hjLt
                have hixU : ∃ ix : Usize, ix.val = x.2.2 :=
                  ⟨Usize.ofNatCore x.2.2 (by have := count.hBounds; omega), by simp [Usize.ofNatCore]⟩
                obtain ⟨ix, hix⟩ := hixU
                have hd1 := hd' ix hix
                have hd2 := hdA ix hix
                rw [hd1] at hd2
                have hnmEq : nm' = (added[x.2.2]'hjLt).1 := Option.some.inj (Result.ok_injective hd2)
                refine List.mem_map.mpr ⟨added[x.2.2]'hjLt, List.getElem_mem hjLt, ?_⟩
                rcases x with ⟨x1, x21, x22⟩
                simp only [toNatTriple, ho', hord32Val, hr', ← hnmEq, hnm']
                simp only at hordEq
                rw [hordEq]
          exact ih { iter := { slice := iter.iter.slice, i := iter.iter.i + 1 }, count := cnt1 }
            w owners1 out hslice hcnt1Val (by dsimp only; omega) hnd1 hmem1 hcall
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hge' : sections.val.length ≤ iter.iter.i := by
      rw [← hslice]; exact Nat.le_of_not_lt (by simpa [Slice.len] using hge)
    have hiEq : iter.iter.i = sections.val.length := by omega
    simp only [lift, alloc.vec.Vec.deref_mut, Std.bind_ok] at hcall
    obtain ⟨s2, hsort, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨rCnt, w1⟩, hcntW, hcall⟩ := bind_eq_ok hcall
    cases rCnt with
    | Err _ => cases Result.ok_injective hcall
    | Ok _ =>
      obtain ⟨it2, hit2, hcall⟩ := bind_eq_ok hcall
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hit2
      cases Result.ok_injective hit2
      obtain ⟨w2, hw2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, -, hcall⟩ := bind_eq_ok hcall
      obtain ⟨it3, hit3, hcall⟩ := bind_eq_ok hcall
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit3
      cases Result.ok_injective hit3
      obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
      cases s3 with
      | inr r1 => cases Result.ok_injective hcall
      | inl outV =>
        cases Result.ok_injective hcall
        have ⟨hpermS, hpwS⟩ := hkl
          parse.artifact.io.bootstrap.encode_bootstrap_registry_head.closure.Insts.CoreOpsFunctionFnMutTupleShared0TupleU32U32U32U32
          core.cmp.OrdU32 (fun a b : U32 => compare a.val b.val) (fun t : U32 × U32 × U32 => t.1)
          () (alloc.vec.Vec.slice owners) s2 lawfulRustOrd_u32 (fun _ => rfl) hsort
        have hderefVal : (alloc.vec.Vec.slice owners).val = owners.val := rfl
        rw [hderefVal] at hpermS
        obtain ⟨hw1, hownLenLt⟩ := wire_writer_count_ok hcntW
        have hlenS2 : (alloc.vec.Vec.len ({ slice := s2 } : alloc.vec.Vec (U32 × U32 × U32))).val = s2.val.length :=
          Slice.len_val s2
        rw [hlenS2] at hw1 hownLenLt
        have hw2Bytes := bootstrap_owners_write_loop_spec _ w1 w2 hw2
        simp only [List.drop_zero] at hw2Bytes
        obtain ⟨houtEq, hmodsAt⟩ :=
          bootstrap_modules_check_loop_spec input sections toolchain s hv
            _ w2 out rfl (Nat.zero_le _) hs3
        simp only [Nat.zero_add] at hmodsAt
        let triples : List (Nat × Nat × Nat) := s2.val.map toNatTriple
        have hpermT : triples.Perm (owners.val.map toNatTriple) := hpermS.map toNatTriple
        refine ⟨triples, ?_, ?_, hpermT.nodup_iff.mpr hnd, ?_,
          by simp [triples]; exact hownLenLt, ?_, hmodsAt⟩
        · rw [houtEq, hw2Bytes, hw1]
          simp only [encOwners, triples, List.map_map, List.flatMap_map, Function.comp_def, toNatTriple,
            List.length_map, List.append_assoc]
        · intro t
          rw [hpermT.mem_iff, hmem, hiEq]
          exact ⟨fun h => h.1, fun h => ⟨h, h.choose⟩⟩
        · have hpwMap : (s2.val.map toNatTriple).Pairwise (fun a b => a.1 ≤ b.1) := by
            rw [List.pairwise_map]
            refine hpwS.imp (fun {a b} hng => ?_)
            simp only [Ord.compare, compareOfLessAndEq] at hng
            simp only [toNatTriple]
            split at hng
            · omega
            · split at hng <;> [omega; exact absurd rfl hng]
          exact hpwMap
        · intro t ht
          rw [List.mem_map] at ht
          obtain ⟨y, _, rfl⟩ := ht
          exact ⟨y.2.1.bv.isLt, y.2.2.bv.isLt⟩

private theorem bootstrap_identities_loop_spec (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) (toolchain : Array U8 32#usize) (s : Slice U8)
    (hkl : Leap.Statement.SortUnstableByKeyLaw) (hv : BootstrapViewsOK input sections)
    (prefixBytes : List UInt8) :
    ∀ (iter : core.slice.iter.Iter (U32 × Array U8 32#usize))
      (w : parse.artifact.wire.Writer) (out : alloc.vec.Vec U8)
      (idsAcc : List BootIdentity),
      iter.slice = sections →
      (hle : iter.i ≤ sections.val.length) →
      idsAcc.length = iter.i →
      u8ListToUInt8 w.bytes.val = prefixBytes ++ idsAcc.flatMap encIdentity →
      (∀ (ord : Nat) (hord : ord < iter.i),
        let p := sections.val[ord]'(Nat.lt_of_lt_of_le hord hle)
        ∃ inst : parse.artifact.Installed,
          lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
          idsAcc[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩) →
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0
        sections iter input toolchain w s = Result.ok (Sum.inl out) →
      ∃ (ids : List BootIdentity) (triples : List (Nat × Nat × Nat)),
        u8ListToUInt8 out.val =
          ((let h := prefixBytes ++ ids.flatMap encIdentity
            h ++ List.replicate ((4 - h.length % 4) % 4) 0) ++
            encOwners (triples.map fun t => (t.2.1, t.2.2))) ∧
        ids.length = sections.val.length ∧
        (∀ t, t ∈ triples ↔ OwnerTriple input sections t) ∧ triples.Nodup ∧
        triples.Pairwise (fun a b => a.1 ≤ b.1) ∧
        triples.length < 2 ^ 32 ∧
        (∀ t ∈ triples, t.2.1 < 2 ^ 32 ∧ t.2.2 < 2 ^ 32) ∧
        ∀ (ord : Nat) (hord : ord < sections.val.length),
          let p := sections.val[ord]'hord
          ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
            lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
            displayView inst.«name» = some nmStr ∧
            storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
            ids[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩ ∧
            nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32 := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0
  intro loop ih iter w out idsAcc hslice hle hidsLen hwBytes hidsAt hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < sections.val.length := by rw [← hslice]; simpa [Slice.len] using hlt
    obtain ⟨inst, hinst, hcall⟩ := bind_eq_ok hcall
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨b, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inl _ =>
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
    | inr t =>
      cases b with
      | true => cases Result.ok_injective hs1
      | false =>
        obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
        cases b1 with
        | true => cases Result.ok_injective hs1
        | false =>
          obtain ⟨w1, hw1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨v, hvExt, hs1⟩ := bind_eq_ok hs1
          obtain ⟨pByte, hpByte, hs1⟩ := bind_eq_ok hs1
          obtain ⟨w2, hw2, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          have hlk := artifact_map_index_eq hinst
          simp only [List.get_eq_getElem] at hlk hw1 hvExt
          have hpEq : iter.slice.val[iter.i]'(by simpa [Slice.len] using hlt) =
              sections.val[iter.i]'hlt' := by subst hslice; rfl
          rw [hpEq] at hlk hw1 hvExt
          have hpByteVal : UInt8.ofNat pByte.val = UInt8.ofNat (provenanceByte inst.provenance) := by
            cases hp : inst.provenance <;>
              (rw [hp] at hpByte; cases Result.ok_injective hpByte; rfl)
          let idCur : BootIdentity :=
            ⟨(sections.val[iter.i]'hlt').1.val,
              u8ListToUInt8 (sections.val[iter.i]'hlt').2.val,
              provenanceByte inst.provenance⟩
          have hw2Bytes : u8ListToUInt8 w2.bytes.val =
              prefixBytes ++ (idsAcc ++ [idCur]).flatMap encIdentity := by
            have hve := vec_extend_from_slice_val (fun _ => rfl) hvExt
            have hts : (Array.to_slice (sections.val[iter.i]'hlt').2).val = (sections.val[iter.i]'hlt').2.val :=
              Slice.from_val _ _
            rw [hts] at hve
            rw [wire_writer_byte_val hw2, u8ListToUInt8_append, hve, u8ListToUInt8_append,
              wire_writer_u32_val hw1, hwBytes, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            simp only [idCur, encIdentity, u8ListToUInt8, List.map_cons, List.map_nil, hpByteVal,
              List.append_assoc]
          refine ih { slice := iter.slice, i := iter.i + 1 } w2 out (idsAcc ++ [idCur]) hslice
            (by dsimp only; omega) (by simp [hidsLen]) hw2Bytes (fun ord hord => ?_) hcall
          by_cases hltOld : ord < iter.i
          · obtain ⟨instO, hlkO, hidO⟩ := hidsAt ord hltOld
            refine ⟨instO, hlkO, ?_⟩
            rw [List.getElem?_append_left (by omega)]
            exact hidO
          · have hordEq : ord = iter.i := by dsimp only at hord; omega
            subst hordEq
            refine ⟨inst, hlk, ?_⟩
            rw [List.getElem?_append_right (by omega), hidsLen, Nat.sub_self]
            rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hge' : sections.val.length ≤ iter.i := by
      rw [← hslice]; exact Nat.le_of_not_lt (by simpa [Slice.len] using hge)
    have hiEq : iter.i = sections.val.length := by omega
    obtain ⟨wPad, hwPad, hcall⟩ := bind_eq_ok hcall
    obtain ⟨m, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨lenD, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨itSec, hitSec, hcall⟩ := bind_eq_ok hcall
    unfold core.slice.Slice.iter at hitSec
    cases Result.ok_injective hitSec
    obtain ⟨itEnum, hitEnum, hcall⟩ := bind_eq_ok hcall
    unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hitEnum
    cases Result.ok_injective hitEnum
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inr s2 =>
      cases s2 with
      | inl _ => cases Result.ok_injective hcall
      | inr _ => cases Result.ok_injective hcall
    | inl outV =>
      cases Result.ok_injective hcall
      have hwPadBytes := bootstrap_pad_loop_spec w wPad hwPad
      rw [hwBytes, ← u8ListToUInt8_length w.bytes.val, hwBytes] at hwPadBytes
      have hwithCap : (alloc.vec.Vec.with_capacity (U32 × U32 × U32) lenD).val = [] := rfl
      obtain ⟨triples, houtBytes, htriM, htriN, htriS, htriB, htriE, hmodsAt⟩ :=
        bootstrap_owners_collect_and_write_spec input sections toolchain s hkl hv
          _ wPad (alloc.vec.Vec.with_capacity (U32 × U32 × U32) lenD) out
          rfl rfl (Nat.zero_le _) (by simp [hwithCap]) (by simp [hwithCap]) hs1
      refine ⟨idsAcc, triples, by rw [houtBytes, hwPadBytes],
        hidsLen.trans hiEq, htriM, htriN, htriS, htriB, htriE, fun ord hord => ?_⟩
      obtain ⟨instM, nmStr, tblBytes, hlkM, hdvM, htblM, hnmLt, hdirLt⟩ := hmodsAt ord hord
      obtain ⟨instI, hlkI, hidAt⟩ := hidsAt ord (by omega)
      rw [hlkM] at hlkI
      cases Option.some.inj (Result.ok_injective hlkI)
      exact ⟨instM, nmStr, tblBytes, hlkM, hdvM, htblM, hidAt, hnmLt, hdirLt⟩

private theorem bootstrap_loop1_loop1_inr_ne_ok :
    ∀ (iter : core.slice.iter.Iter (U32 × Array U8 32#usize))
      (input : parse.Input) (toolchain : Array U8 32#usize)
      (w : parse.artifact.wire.Writer) (s : Slice U8)
      (v : alloc.vec.Vec U8),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop1
        iter input toolchain w s = Result.ok (Sum.inr (.Ok v)) → False := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop1
  intro loop ih iter input toolchain w s v hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, _, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases Result.ok_injective hcall
  | some p =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨r, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
    cases s3 with
    | inl r1 =>
      cases Result.ok_injective hcall
      cases r with
      | Err _ => cases Result.ok_injective hs3
      | Ok _ =>
        obtain ⟨r1', _, hs3⟩ := bind_eq_ok hs3
        cases r1' with
        | Err _ => cases Result.ok_injective hs3
        | Ok _ => cases Result.ok_injective hs3
    | inr t => exact ih _ _ _ _ _ v hcall

private theorem bootstrap_loop1_loop2_inr_ne_ok :
    ∀ (iter : core.ops.range.Range Usize) (input : parse.Input) (toolchain : Array U8 32#usize)
      (w : parse.artifact.wire.Writer) (owners : alloc.vec.Vec (U32 × U32 × U32))
      (ordU : Usize) (modU : U32) (a : Array U8 32#usize)
      (iter1 : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize)))
      (ordU1 : Usize) (modU1 : U32) (ord32 : U32)
      (inst : alloc.sync.Arc parse.artifact.Installed) (count : Usize) (s : Slice U8)
      (v : alloc.vec.Vec U8),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop2
        iter input toolchain w owners ordU modU a iter1 ordU1 modU1 ord32 inst count s =
        Result.ok (Sum.inr (.Ok v)) → False := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1_loop2
  intro loop ih iter input toolchain w owners ordU modU a iter1 ordU1 modU1 ord32 inst count s v hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter2⟩, _, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases Result.ok_injective hcall
  | some row =>
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨r, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inl r1 =>
      cases Result.ok_injective hcall
      cases r with
      | Err _ =>
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
      | Ok _ =>
        obtain ⟨r1', _, hs1⟩ := bind_eq_ok hs1
        cases r1' with
        | Err _ => cases Result.ok_injective hs1
        | Ok _ =>
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
    | inr t => exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v hcall

private theorem bootstrap_loop1_inr_ne_ok (sections : Slice (U32 × Array U8 32#usize)) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize)))
      (input : parse.Input) (toolchain : Array U8 32#usize)
      (w : parse.artifact.wire.Writer) (owners : alloc.vec.Vec (U32 × U32 × U32)) (s : Slice U8)
      (res : _root_.Sum (alloc.vec.Vec U8) (_root_.Sum (core.result.Result (alloc.vec.Vec U8)
        (error_ast.Error error.Diagnostic)) (core.result.Result (alloc.vec.Vec U8)
        (error_ast.Error error.Diagnostic)))),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1
        sections iter input toolchain w owners s = Result.ok res →
      (∀ v, res = Sum.inr (Sum.inl (.Ok v)) → False) ∧
      (∀ v, res = Sum.inr (Sum.inr (.Ok v)) → False) := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0_loop1
  intro loop ih iter input toolchain w owners s res hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, _, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none =>
    simp only [lift, alloc.vec.Vec.deref_mut, Std.bind_ok] at hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨rCnt, _⟩, _, hcall⟩ := bind_eq_ok hcall
    cases rCnt with
    | Err _ =>
      cases Result.ok_injective hcall
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | Ok _ =>
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
      cases s3 with
      | inl _ =>
        cases Result.ok_injective hcall
        exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
      | inr r1 =>
        cases Result.ok_injective hcall
        refine ⟨fun v hv => ?_, fun _ h => (by cases h)⟩
        cases hv
        exact bootstrap_loop1_loop1_inr_ne_ok _ _ _ _ _ v hs3
  | some p =>
    obtain ⟨r, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inl r1 =>
      cases Result.ok_injective hcall
      refine ⟨fun v hv => ?_, fun _ h => (by cases h)⟩
      cases hv
      cases r with
      | Err _ => cases Result.ok_injective hs1
      | Ok _ =>
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hs1
        obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
        cases s2 with
        | inl _ => cases Result.ok_injective hs1
        | inr r2 =>
          cases Result.ok_injective hs1
          exact bootstrap_loop1_loop2_inr_ne_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v hs2
    | inr t => exact ih _ _ _ _ _ _ res hcall

private theorem bootstrap_loop0_inr_ne_ok (sections : Slice (U32 × Array U8 32#usize)) :
    ∀ (iter : core.slice.iter.Iter (U32 × Array U8 32#usize))
      (input : parse.Input) (toolchain : Array U8 32#usize)
      (w : parse.artifact.wire.Writer) (s : Slice U8) (v : alloc.vec.Vec U8),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0
        sections iter input toolchain w s = Result.ok (Sum.inr (.Ok v)) → False := by
  partial_induct parse.artifact.io.bootstrap.encode_bootstrap_registry_head_loop0
  intro loop ih iter input toolchain w s v hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, _, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    have ⟨h1, h2⟩ := bootstrap_loop1_inr_ne_ok sections _ _ _ _ _ _ s1 hs1
    cases s1 with
    | inl _ => cases Result.ok_injective hcall
    | inr s2 =>
      cases s2 with
      | inl r => cases Result.ok_injective hcall; exact h1 v rfl
      | inr r => cases Result.ok_injective hcall; exact h2 v rfl
  | some p =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s1, _, hcall⟩ := bind_eq_ok hcall
    cases s1 with
    | inl _ =>
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
    | inr t => exact ih _ _ _ _ _ v hcall

theorem encodeBootstrapHeadLayoutSpec : EncodeBootstrapHeadLayoutSpec := by
  intro input sections toolchain reg hkl hv hcall
  unfold parse.artifact.io.bootstrap.encode_bootstrap_registry_head at hcall
  obtain ⟨b, _, hcall⟩ := bind_eq_ok hcall
  cases b with
  | false =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
  | true =>
    obtain ⟨w0, hw0, hcall⟩ := bind_eq_ok hcall
    unfold parse.artifact.wire.Writer.Insts.CoreDefaultDefault.default
      alloc.vec.Vec.Insts.CoreDefaultDefault.default at hw0
    simp only [Std.bind_ok] at hw0
    cases Result.ok_injective hw0
    obtain ⟨v0, hv0, hcall⟩ := bind_eq_ok hcall
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨rCnt, w1⟩, hcntW, hcall⟩ := bind_eq_ok hcall
    cases rCnt with
    | Err _ => cases Result.ok_injective hcall
    | Ok _ =>
      obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
      cases Result.ok_injective hit
      obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
      cases s1 with
      | inr r1 =>
        cases Result.ok_injective hcall
        exact (bootstrap_loop0_inr_ne_ok sections _ _ _ _ _ reg hs1).elim
      | inl outV =>
        cases Result.ok_injective hcall
        have hv0Val := vec_extend_from_slice_val (fun _ => rfl) hv0
        have hv1Val := vec_extend_from_slice_val (fun _ => rfl) hv1
        have hnew0 : (alloc.vec.Vec.new U8).val = [] := rfl
        have htsTc : (Array.to_slice toolchain).val = toolchain.val := Slice.from_val _ _
        simp only [hnew0, htsTc, List.nil_append] at hv0Val hv1Val
        obtain ⟨hw1, hsecLenLt⟩ := wire_writer_count_ok hcntW
        have hsecLen : (Slice.len sections).val = sections.val.length := Slice.len_val sections
        rw [hsecLen] at hw1 hsecLenLt
        have hw1Bytes : u8ListToUInt8 w1.bytes.val =
            (bootMagic ++ u8ListToUInt8 toolchain.val ++ le32 sections.val.length) ++
              ([] : List BootIdentity).flatMap encIdentity := by
          rw [hw1, hv1Val, hv0Val, u8ListToUInt8_append, u8ListToUInt8_magic]
          simp [List.append_assoc]
        obtain ⟨ids, triples, hout, hidsL, htriM, htriN, htriS, htriB, htriE, hsec⟩ :=
          bootstrap_identities_loop_spec input sections toolchain parse.artifact.io.bootstrap.MAGIC hkl hv
            (bootMagic ++ u8ListToUInt8 toolchain.val ++ le32 sections.val.length)
            { slice := sections, i := 0 } w1 reg ([]) rfl (Nat.zero_le _) rfl hw1Bytes (fun _ h => by simp at h) hs1
        refine ⟨ids, triples, ?_, hidsL, htriM, htriN, htriS,
          by rw [hidsL]; exact hsecLenLt, htriB, htriE, hsec⟩
        rw [hout, ← hidsL]
        rfl

/-! ### 2b. Streamed per-module tail (`stream_bootstrap_modules`) -/

private theorem try_from_u32_expect_val {n : Usize} {msg : Str} {v : U32}
    {r : core.result.Result U32 core.num.error.TryFromIntError}
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = Result.ok r)
    (he : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = Result.ok v) :
    v.val = n.val := by
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n
  rw [hr, WP.spec_ok] at hsp
  cases r with
  | Err _ => simp [core.result.Result.expect] at he
  | Ok x =>
    simp only [core.result.Result.expect] at he
    cases Result.ok_injective he
    by_cases hle : n.val ≤ U32.max
    · obtain ⟨x', hx', hxv⟩ := hsp.1 hle
      cases hx'
      exact hxv
    · exact absurd (hsp.2 (by omega)) (by simp)

private theorem stream_direct_loop_spec {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W} {abs : W → FileSink}
    (hs : SinkFollows wi si abs)
    {input : parse.Input} {module : U32} {a : Array U8 32#usize}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)} {module1 : U32}
    {installed : alloc.sync.Arc parse.artifact.Installed}
    {nm : Slice U8} {nameLen directLen : U32} {i1 : parse.artifact.Installed}
    {s : Str} {i2 i3 : Usize} {s1 : Str} {a1 : alloc.sync.Arc Str}
    {a2 a3 : Array U8 32#usize} {p : parse.artifact.manifest.Provenance}
    {v : alloc.vec.Vec U32} {ir : parse.artifact.InstalledRows} {s2 : Str}
    {tblBytes : Slice U8}
    (htbl : storage.packed.MappedArtifactRows.encoded_tables (installed : parse.artifact.Installed).rows =
      Result.ok tblBytes) :
    ∀ (iter1 : core.slice.iter.Iter U32) (out : flat.writer.Writer W) (buf : alloc.vec.Vec U8)
      (out' : flat.writer.Writer W) (inp' : parse.Input) (buf' : alloc.vec.Vec U8)
      (d0 : List (List U8)) (c0 : List U8),
      WriterAt abs out d0 c0 →
      parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si out input buf
        module a iter module1 installed nm nameLen directLen i1 iter1 s i2 i3 s1 a1 a2 a3 p v ir s2 =
        Result.ok (Sum.inr (out', inp', buf')) →
      inp' = input ∧ buf'.val = [] ∧
      ∃ dF cF, WriterAt abs out' dF cF ∧
        ∀ j, secView dF cF j =
          if j = flat.BOOTSTRAP.val - 1 then
            secView d0 c0 j ++ (buf.val ++
              ((iter1.slice.val.drop iter1.i).flatMap fun id => le32U8 id.val) ++ tblBytes.val)
          else secView d0 c0 j := by
  partial_induct parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0
  intro loop ih iter1 out buf out' inp' buf' d0 c0 hx0 hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter2⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter1.i < iter1.slice.val.length := by simpa [Slice.len] using hlt
    obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
    cases s3 with
    | inl _ => cases Result.ok_injective hcall
    | inr s4 =>
      cases s4 with
      | inr _ =>
        simp only [lift, Std.bind_ok] at hs3
        obtain ⟨buf1, hbuf1, hs3⟩ := bind_eq_ok hs3
        obtain ⟨ch, hch, hs3⟩ := bind_eq_ok hs3
        split at hs3
        · obtain ⟨⟨r, out1⟩, hput, hs3⟩ := bind_eq_ok hs3
          cases r with
          | Err _ => cases Result.ok_injective hs3
          | Ok _ =>
            obtain ⟨buf2, hbuf2, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
        · cases Result.ok_injective hs3
      | inl t =>
        simp only [lift, Std.bind_ok] at hs3
        obtain ⟨buf1, hbuf1, hs3⟩ := bind_eq_ok hs3
        obtain ⟨ch, hch, hs3⟩ := bind_eq_ok hs3
        have hbuf1Val : buf1.val = buf.val ++ le32U8 (iter1.slice.val[iter1.i]'hlt').val := by
          have hve := vec_extend_from_slice_val (fun _ => rfl) hbuf1
          change buf1.val = buf.val ++ (Array.to_slice (core.num.U32.to_le_bytes (iter1.slice.val[iter1.i]'hlt'))).val at hve
          have hts : (Array.to_slice (core.num.U32.to_le_bytes (iter1.slice.val[iter1.i]'hlt'))).val =
              (core.num.U32.to_le_bytes (iter1.slice.val[iter1.i]'hlt')).val := Slice.from_val _ _
          rw [hts, to_le_bytes_eq_le32U8] at hve
          exact hve
        split at hs3
        · obtain ⟨⟨r, out1⟩, hput, hs3⟩ := bind_eq_ok hs3
          cases r with
          | Err _ => cases Result.ok_injective hs3
          | Ok _ =>
            obtain ⟨buf2, hbuf2, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            have hbuf2Val : buf2.val = [] := by
              unfold alloc.vec.Vec.clear at hbuf2
              cases Result.ok_injective hbuf2; rfl
            obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx0 hput
            obtain ⟨hinp, hbufF, dF, cF, hxF, hvF⟩ := ih _ out1 buf2 out' inp' buf' d1 c1 hx1 hcall
            refine ⟨hinp, hbufF, dF, cF, hxF, fun j => ?_⟩
            rw [hvF j, hv1 j]
            split
            · simp only [hbuf2Val, alloc.vec.Vec.deref, Slice.from_val, hbuf1Val,
                List.drop_eq_getElem_cons hlt', List.flatMap_cons, List.nil_append, List.append_assoc]
            · rfl
        · cases Result.ok_injective hs3
          obtain ⟨hinp, hbufF, dF, cF, hxF, hvF⟩ := ih _ out buf1 out' inp' buf' d0 c0 hx0 hcall
          refine ⟨hinp, hbufF, dF, cF, hxF, fun j => ?_⟩
          rw [hvF j]
          split
          · simp only [hbuf1Val, List.drop_eq_getElem_cons hlt', List.flatMap_cons, List.append_assoc]
          · rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hge' : iter1.slice.val.length ≤ iter1.i := Nat.le_of_not_lt (by simpa [Slice.len] using hge)
    obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
    cases s3 with
    | inl _ => cases Result.ok_injective hcall
    | inr s4 =>
      cases s4 with
      | inl _ =>
        obtain ⟨b, hb, hs3⟩ := bind_eq_ok hs3
        obtain ⟨s4', hs4', hs3⟩ := bind_eq_ok hs3
        cases s4' with
        | inr _ => cases Result.ok_injective hs3
        | inl p1 =>
          simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hs3
          obtain ⟨tbl', htbl', hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨r, out2⟩, hput2, hs3⟩ := bind_eq_ok hs3
          cases r with
          | Err _ => cases Result.ok_injective hs3
          | Ok _ => cases Result.ok_injective hs3
      | inr t =>
        cases Result.ok_injective hcall
        obtain ⟨b, hb, hs3⟩ := bind_eq_ok hs3
        obtain ⟨s4', hs4', hs3⟩ := bind_eq_ok hs3
        cases s4' with
        | inr _ => cases Result.ok_injective hs3
        | inl p1 =>
          rcases p1 with ⟨out1, buf1⟩
          simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hs3
          obtain ⟨tbl', htbl', hs3⟩ := bind_eq_ok hs3
          rw [htbl] at htbl'
          cases Result.ok_injective htbl'
          obtain ⟨⟨r2, out2⟩, hput2, hs3⟩ := bind_eq_ok hs3
          cases r2 with
          | Err _ => cases Result.ok_injective hs3
          | Ok _ =>
            have hstep1 : buf1.val = [] ∧ ∃ d1 c1, WriterAt abs out1 d1 c1 ∧
                ∀ j, secView d1 c1 j =
                  if j = flat.BOOTSTRAP.val - 1 then secView d0 c0 j ++ buf.val else secView d0 c0 j := by
              cases b with
              | true =>
                simp only [↓reduceIte] at hs4'
                cases Result.ok_injective hs4'
                have hnil : buf.val = [] := by
                  unfold alloc.vec.Vec.is_empty at hb
                  cases hbv : buf.val with
                  | nil => rfl
                  | cons _ _ =>
                    simp only [hbv, List.isEmpty_cons] at hb
                    cases Result.ok_injective hb
                exact ⟨hnil, d0, c0, hx0, fun j => by rw [hnil]; split <;> simp⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs4'
                obtain ⟨⟨r1, out1'⟩, hput1, hs4'⟩ := bind_eq_ok hs4'
                cases r1 with
                | Err _ => cases Result.ok_injective hs4'
                | Ok _ =>
                  obtain ⟨buf1', hbuf1', hs4'⟩ := bind_eq_ok hs4'
                  cases Result.ok_injective hs4'
                  have hnil : buf1.val = [] := by
                    unfold alloc.vec.Vec.clear at hbuf1'
                    cases Result.ok_injective hbuf1'; rfl
                  obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx0 hput1
                  exact ⟨hnil, d1, c1, hx1, fun j => by simpa [alloc.vec.Vec.deref] using hv1 j⟩
            cases Result.ok_injective hs3
            obtain ⟨hbuf1Nil, d1, c1, hx1, hv1⟩ := hstep1
            obtain ⟨dF, cF, hxF, -, -, hv2⟩ := put_view hs hx1 hput2
            refine ⟨rfl, hbuf1Nil, dF, cF, hxF, fun j => ?_⟩
            rw [hv2 j, hv1 j]
            split
            · simp [List.drop_eq_nil_of_le hge', List.append_assoc]
            · rfl

private theorem stream_direct_loop_inl_ne_ok {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {input : parse.Input} {module : U32} {a : Array U8 32#usize}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)} {module1 : U32}
    {installed : alloc.sync.Arc parse.artifact.Installed}
    {nm : Slice U8} {nameLen directLen : U32} {i1 : parse.artifact.Installed}
    {s : Str} {i2 i3 : Usize} {s1 : Str} {a1 : alloc.sync.Arc Str}
    {a2 a3 : Array U8 32#usize} {p : parse.artifact.manifest.Provenance}
    {v : alloc.vec.Vec U32} {ir : parse.artifact.InstalledRows} {s2 : Str} :
    ∀ (iter1 : core.slice.iter.Iter U32) (out : flat.writer.Writer W) (buf : alloc.vec.Vec U8)
      (out' : flat.writer.Writer W),
      parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si out input buf
        module a iter module1 installed nm nameLen directLen i1 iter1 s i2 i3 s1 a1 a2 a3 p v ir s2 =
        Result.ok (Sum.inl (.Ok (), out')) → False := by
  partial_induct parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0
  intro loop ih iter1 out buf out' hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter2⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
  cases s3 with
  | inr s4 =>
    cases s4 with
    | inr _ => cases Result.ok_injective hcall
    | inl t =>
      cases o with
      | none =>
        obtain ⟨b, _, hs3⟩ := bind_eq_ok hs3
        obtain ⟨s4', hs4', hs3⟩ := bind_eq_ok hs3
        cases s4' with
        | inr _ => cases Result.ok_injective hs3
        | inl _ =>
          simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hs3
          obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨r, _⟩, _, hs3⟩ := bind_eq_ok hs3
          cases r with
          | Err _ => cases Result.ok_injective hs3
          | Ok _ => cases Result.ok_injective hs3
      | some _ =>
        simp only [lift, Std.bind_ok] at hs3
        obtain ⟨buf1, _, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        split at hs3
        · obtain ⟨⟨r, _⟩, _, hs3⟩ := bind_eq_ok hs3
          cases r with
          | Err _ => cases Result.ok_injective hs3
          | Ok _ =>
            obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3
            exact ih _ _ _ out' hcall
        · cases Result.ok_injective hs3
          exact ih _ _ _ out' hcall
  | inl p1 =>
    cases Result.ok_injective hcall
    cases o with
    | none =>
      obtain ⟨b, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨s4', hs4', hs3⟩ := bind_eq_ok hs3
      cases s4' with
      | inr p2 =>
        cases Result.ok_injective hs3
        cases b with
        | true => simp only [↓reduceIte] at hs4'; cases Result.ok_injective hs4'
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4'
          obtain ⟨⟨r1, _⟩, _, hs4'⟩ := bind_eq_ok hs4'
          cases r1 with
          | Err _ => cases Result.ok_injective hs4'
          | Ok _ =>
            obtain ⟨_, _, hs4'⟩ := bind_eq_ok hs4'
            cases Result.ok_injective hs4'
      | inl _ =>
        simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hs3
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r2, _⟩, _, hs3⟩ := bind_eq_ok hs3
        cases r2 with
        | Err _ => cases Result.ok_injective hs3
        | Ok _ => cases Result.ok_injective hs3
    | some _ =>
      simp only [lift, Std.bind_ok] at hs3
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      split at hs3
      · obtain ⟨⟨r, _⟩, _, hs3⟩ := bind_eq_ok hs3
        cases r with
        | Err _ => cases Result.ok_injective hs3
        | Ok _ =>
          obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3
      · cases Result.ok_injective hs3

private theorem stream_modules_loop_spec {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W} {abs : W → FileSink}
    (hs : SinkFollows wi si abs) (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize))
    (hv : BootstrapViewsOK input sections)
    (modChunk : ∀ (ord : Nat), ord < sections.val.length → List U8)
    (hmodChunk : ∀ (ord : Nat) (hord : ord < sections.val.length) (inst : parse.artifact.Installed)
      (tblBytes : Slice U8),
      lookupArtifactInMap input.views.artifacts (sections.val[ord]'hord).1 = Result.ok (some inst) →
      storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes →
      modChunk ord hord =
        le32U8 inst.«name».val.length ++ inst.«name».val ++
        le32U8 inst.direct.val.length ++ (inst.direct.val.flatMap fun id => le32U8 id.val) ++
        tblBytes.val) :
    ∀ (iter : core.slice.iter.Iter (U32 × Array U8 32#usize))
      (out : flat.writer.Writer W) (buf : alloc.vec.Vec U8) (out' : flat.writer.Writer W)
      (d0 : List (List U8)) (c0 : List U8),
      iter.slice = sections →
      iter.i ≤ sections.val.length →
      buf.val = [] →
      WriterAt abs out d0 c0 →
      parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0 wi si iter out input buf =
        Result.ok (.Ok (), out') →
      ∃ dF cF, WriterAt abs out' dF cF ∧
        ∀ j, secView dF cF j =
          if j = flat.BOOTSTRAP.val - 1 then
            secView d0 c0 j ++
              (List.ofFn (n := sections.val.length - iter.i) fun k =>
                modChunk (iter.i + k.val) (by omega)).flatten
          else secView d0 c0 j := by
  partial_induct parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0
  intro loop ih iter out buf out' d0 c0 hslice hle hbufNil hx0 hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < sections.val.length := by rw [← hslice]; simpa [Slice.len] using hlt
    obtain ⟨inst, hinst, hcall⟩ := bind_eq_ok hcall
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
    obtain ⟨nm, hnm, hcall⟩ := bind_eq_ok hcall
    unfold core.str.Str.as_bytes at hnm
    cases Result.ok_injective hnm
    obtain ⟨rNm, hrNm, hcall⟩ := bind_eq_ok hcall
    obtain ⟨nameLen, hnameLen, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r1, out1⟩, hput1, hcall⟩ := bind_eq_ok hcall
    cases r1 with
    | Err _ =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall); cases hOk
    | Ok _ =>
      obtain ⟨⟨r2, out2⟩, hput2, hcall⟩ := bind_eq_ok hcall
      cases r2 with
      | Err _ =>
        obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall); cases hOk
      | Ok _ =>
        obtain ⟨rDir, hrDir, hcall⟩ := bind_eq_ok hcall
        obtain ⟨directLen, hdirectLen, hcall⟩ := bind_eq_ok hcall
        obtain ⟨buf1, hbuf1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨iter2, hiter2, hcall⟩ := bind_eq_ok hcall
        unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter2
        cases Result.ok_injective hiter2
        obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
        cases s3 with
        | inl p1 =>
          have hp1 : p1 = (.Ok (), out') := Result.ok_injective hcall
          subst hp1
          exact (stream_direct_loop_inl_ne_ok _ out2 buf1 out' hs3).elim
        | inr t =>
          rcases t with ⟨out3, inp3, buf3⟩
          have hlk := artifact_map_index_eq hinst
          simp only [List.get_eq_getElem] at hlk
          have hmodEq : (iter.slice.val[iter.i]'(by simpa [Slice.len] using hlt)).1 =
              (sections.val[iter.i]'hlt').1 := by subst hslice; rfl
          rw [hmodEq] at hlk
          obtain ⟨inst', _, tblBytes, _, _, _, _, hlk', _, htbl', _⟩ := hv.modulesOK iter.i hlt'
          rw [hlk'] at hlk
          have hinstEq : inst' = inst := Option.some.inj (Result.ok_injective hlk)
          rw [hinstEq] at hlk' htbl'
          obtain ⟨d1, c1, hx1, -, -, hv1⟩ := put_view hs hx0 hput1
          obtain ⟨d2, c2, hx2, -, -, hv2⟩ := put_view hs hx1 hput2
          obtain ⟨hinp3, hbuf3Nil, d3, c3, hx3, hv3⟩ :=
            stream_direct_loop_spec hs htbl' _ out2 buf1 out3 inp3 buf3 d2 c2 hx2 hs3
          rw [hinp3] at hcall
          obtain ⟨dF, cF, hxF, hvF⟩ :=
            ih { slice := iter.slice, i := iter.i + 1 } out3 buf3 out' d3 c3 hslice (by dsimp only; omega) hbuf3Nil hx3 hcall
          have hnmVal : nameLen.val = (inst : parse.artifact.Installed).«name».val.length :=
            (try_from_u32_expect_val hrNm hnameLen).trans (Slice.len_val _)
          have hdirVal : directLen.val = (inst : parse.artifact.Installed).direct.val.length :=
            (try_from_u32_expect_val hrDir hdirectLen).trans (alloc.vec.Vec.len_val _)
          have hbuf1Val : buf1.val = le32U8 (inst : parse.artifact.Installed).direct.val.length := by
            have hve := vec_extend_from_slice_val (fun _ => rfl) hbuf1
            have hts : (Array.to_slice (core.num.U32.to_le_bytes directLen)).val =
                (core.num.U32.to_le_bytes directLen).val := Slice.from_val _ _
            rw [hbufNil, List.nil_append, hts, to_le_bytes_eq_le32U8, hdirVal] at hve
            exact hve
          have hnmTs : (Array.to_slice (core.num.U32.to_le_bytes nameLen)).val =
              le32U8 (inst : parse.artifact.Installed).«name».val.length := by
            have hts : (Array.to_slice (core.num.U32.to_le_bytes nameLen)).val =
                (core.num.U32.to_le_bytes nameLen).val := Slice.from_val _ _
            rw [hts, to_le_bytes_eq_le32U8, hnmVal]
          have hchunk := hmodChunk iter.i hlt' inst tblBytes hlk' htbl'
          refine ⟨dF, cF, hxF, fun j => ?_⟩
          rw [hvF j, hv3 j, hv2 j, hv1 j]
          split
          · have hsplit : (List.ofFn (n := sections.val.length - iter.i) fun k =>
                modChunk (iter.i + k.val) (by omega)) =
                modChunk iter.i hlt' ::
                List.ofFn (n := sections.val.length - (iter.i + 1)) fun k =>
                  modChunk (iter.i + 1 + k.val) (by omega) := by
              refine List.ext_getElem ?_ ?_
              · simp only [List.length_ofFn, List.length_cons]; omega
              · intro k hk1 hk2
                cases k with
                | zero => simp only [List.getElem_ofFn, List.getElem_cons_zero, Nat.add_zero]
                | succ k' =>
                  simp only [List.getElem_ofFn, List.getElem_cons_succ]
                  congr 1; omega
            have hdirSlice : (inst : parse.artifact.Installed).direct.slice.val =
                (inst : parse.artifact.Installed).direct.val := rfl
            rw [hsplit, List.flatten_cons, hchunk, hbuf1Val, hnmTs]
            simp only [List.drop_zero, hdirSlice, List.append_assoc]
          · rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have hge' : sections.val.length ≤ iter.i := by
      rw [← hslice]; exact Nat.le_of_not_lt (by simpa [Slice.len] using hge)
    have hnil : (List.ofFn (n := sections.val.length - iter.i) fun k => modChunk (iter.i + k.val) (by omega)) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; omega)
    refine ⟨d0, c0, hx0, fun j => ?_⟩
    rw [hnil]
    split <;> simp

theorem encodeBootstrapLayout_of_head_and_tail
    {input : parse.Input} {sections : Slice (U32 × Array U8 32#usize)}
    {toolchain : Array U8 32#usize} {reg : alloc.vec.Vec U8} {tailBytes : List U8}
    (hkl : Leap.Statement.SortUnstableByKeyLaw) (hv : BootstrapViewsOK input sections)
    (henc : parse.artifact.io.bootstrap.encode_bootstrap_registry_head input sections toolchain = Result.ok (.Ok reg))
    (htail : StreamModulesTail input sections tailBytes) :
    ∃ (ids : List BootIdentity) (triples : List (Nat × Nat × Nat)) (modules : List (List UInt8)),
      u8ListToUInt8 (reg.val ++ tailBytes) = bootLayout (u8ListToUInt8 toolchain.val) ids
        (triples.map fun t => (t.2.1, t.2.2)) modules ∧
      ids.length = sections.val.length ∧ modules.length = sections.val.length ∧
      (∀ t, t ∈ triples ↔ OwnerTriple input sections t) ∧ triples.Nodup ∧
      triples.Pairwise (fun a b => a.1 ≤ b.1) ∧
      ids.length < 2 ^ 32 ∧ triples.length < 2 ^ 32 ∧
      (∀ t ∈ triples, t.2.1 < 2 ^ 32 ∧ t.2.2 < 2 ^ 32) ∧
      ∀ (ord : Nat) (hord : ord < sections.val.length),
        let p := sections.val[ord]'hord
        ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
          lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
          displayView inst.«name» = some nmStr ∧
          storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
          ids[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩ ∧
          modules[ord]? = some (encModule nmStr.toUTF8.toList (inst.direct.val.map (·.val))
            (u8ListToUInt8 tblBytes.val)) ∧
          nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32 := by
  obtain ⟨ids, triples, hregHead, hidsL, htriM, htriN, htriS, hidsB, htriB, htriE, hsec⟩ :=
    encodeBootstrapHeadLayoutSpec input sections toolchain reg hkl hv henc
  obtain ⟨modules, htailFlat, hmodL, hmodSec⟩ := htail
  refine ⟨ids, triples, modules, by rw [u8ListToUInt8_append, hregHead, htailFlat]; rfl,
    hidsL, hmodL, htriM, htriN, htriS, hidsB, htriB, htriE, fun ord hord => ?_⟩
  obtain ⟨i1, s1, t1, hl1, hd1, ht1, hid, hsl, hdl⟩ := hsec ord hord
  obtain ⟨i2, s2, t2, hl2, hd2, ht2, hmo⟩ := hmodSec ord hord
  rw [hl1] at hl2
  cases Option.some.inj (Result.ok_injective hl2)
  rw [hd1] at hd2
  cases Option.some.inj hd2
  rw [ht1] at ht2
  cases Result.ok_injective ht2
  exact ⟨i1, s1, t1, hl1, hd1, ht1, hid, hmo, hsl, hdl⟩

theorem streamBootstrapModules_spec {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W} {abs : W → FileSink}
    {input : parse.Input} {sections : Slice (U32 × Array U8 32#usize)}
    (hs : SinkFollows wi si abs) (hv : BootstrapViewsOK input sections) :
    ∃ tailBytes : List U8,
      StreamModulesTail input sections tailBytes ∧
      ∀ (x19 x20 : flat.writer.Writer W) (d19 : List (List U8)) (c19 : List U8),
        WriterAt abs x19 d19 c19 →
        parse.artifact.io.bootstrap.stream_bootstrap_modules wi si x19 input sections = Result.ok (.Ok (), x20) →
        ∃ dF cF, WriterAt abs x20 dF cF ∧
          ∀ j, secView dF cF j =
            if j = flat.BOOTSTRAP.val - 1 then secView d19 c19 j ++ tailBytes else secView d19 c19 j := by
  have hm := hv.modulesOK
  simp only at hm
  choose inst nmStr tbl _ _ _ _ hlk hdv het _ using hm
  let modChunk : ∀ (ord : Nat), ord < sections.val.length → List U8 := fun ord hord =>
    le32U8 (inst ord hord).«name».val.length ++ (inst ord hord).«name».val ++
    le32U8 (inst ord hord).direct.val.length ++
    ((inst ord hord).direct.val.flatMap fun id => le32U8 id.val) ++ (tbl ord hord).val
  let tailBytes : List U8 := (List.ofFn (n := sections.val.length) fun k => modChunk k.val k.isLt).flatten
  refine ⟨tailBytes, ?_, ?_⟩
  · let mods : List (List UInt8) := List.ofFn (n := sections.val.length) fun k =>
      encModule (nmStr k.val k.isLt).toUTF8.toList ((inst k.val k.isLt).direct.val.map (·.val))
        (u8ListToUInt8 (tbl k.val k.isLt).val)
    have hchunkU8 : ∀ (ord : Nat) (hord : ord < sections.val.length),
        u8ListToUInt8 (modChunk ord hord) =
          encModule (nmStr ord hord).toUTF8.toList ((inst ord hord).direct.val.map (·.val))
            (u8ListToUInt8 (tbl ord hord).val) := by
      intro ord hord
      have hdvB : u8ListToUInt8 (inst ord hord).«name».val = (nmStr ord hord).toUTF8.toList :=
        u8ListToUInt8_of_displayView (hdv ord hord)
      have hfm : ∀ xs : List U32,
          u8ListToUInt8 (xs.flatMap fun id => le32U8 id.val) = (xs.map (·.val)).flatMap le32 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.map_cons, u8ListToUInt8_append, u8ListToUInt8_le32U8, ih]
      simp only [modChunk, encModule, encBlob, encU32Table, u8ListToUInt8_append, u8ListToUInt8_le32U8,
        hdvB, hfm, List.length_map, List.append_assoc]
      rw [← hdvB, u8ListToUInt8_length]
    refine ⟨mods, ?_, by simp [mods], fun ord hord => ?_⟩
    · simp only [tailBytes, mods, u8ListToUInt8, List.map_flatten, List.map_ofFn]
      congr 1
      exact congrArg List.ofFn (funext fun k => hchunkU8 k.val k.isLt)
    · exact ⟨inst ord hord, nmStr ord hord, tbl ord hord, hlk ord hord, hdv ord hord, het ord hord,
        by rw [List.getElem?_eq_getElem (by simp [mods]; exact hord)]; simp [mods]⟩
  · intro x19 x20 d19 c19 hx19 hcall
    unfold parse.artifact.io.bootstrap.stream_bootstrap_modules at hcall
    obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
    cases Result.ok_injective hit
    have hmc : ∀ (ord : Nat) (hord : ord < sections.val.length) (inst' : parse.artifact.Installed)
        (tblBytes : Slice U8),
        lookupArtifactInMap input.views.artifacts (sections.val[ord]'hord).1 = Result.ok (some inst') →
        storage.packed.MappedArtifactRows.encoded_tables inst'.rows = Result.ok tblBytes →
        modChunk ord hord =
          le32U8 inst'.«name».val.length ++ inst'.«name».val ++
          le32U8 inst'.direct.val.length ++ (inst'.direct.val.flatMap fun id => le32U8 id.val) ++
          tblBytes.val := by
      intro ord hord inst' tblBytes hlk' htbl'
      rw [hlk ord hord] at hlk'
      cases Option.some.inj (Result.ok_injective hlk')
      rw [het ord hord] at htbl'
      cases Result.ok_injective htbl'
      rfl
    obtain ⟨dF, cF, hxF, hvF⟩ :=
      stream_modules_loop_spec hs input sections hv modChunk hmc _ x19 (alloc.vec.Vec.new U8) x20 d19 c19
        rfl (Nat.zero_le _) rfl hx19 hcall
    refine ⟨dF, cF, hxF, fun j => ?_⟩
    simpa [tailBytes] using hvF j
/-! ### Cursor reads -/

/-- A cursor whose run on a prefix carries over to every extension of it. -/
def CursorExt {α : Type} (p : Cursor α) : Prop :=
  ∀ s r v s', p s = some (v, s') → p (s ++ r) = some (v, s' ++ r)

theorem cursor_bind_apply {α β : Type} (p : Cursor α) (f : α → Cursor β) (s : List UInt8) :
    (p >>= f) s = (p s).bind (fun x => f x.1 x.2) := by
  change (do let (a, s) ← p s; f a s) = _
  cases p s <;> rfl

theorem cursor_bind_some {α β : Type} {p : Cursor α} {f : α → Cursor β} {s s' : List UInt8} {a : α}
    (h : p s = some (a, s')) : (p >>= f) s = f a s' := by
  rw [cursor_bind_apply, h]; rfl

theorem cursorExt_bind {α β : Type} {p : Cursor α} {f : α → Cursor β} (hp : CursorExt p)
    (hf : ∀ a, CursorExt (f a)) : CursorExt (p >>= f) := by
  intro s r v s' h
  rw [cursor_bind_apply] at h
  obtain ⟨⟨a, s₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  rw [cursor_bind_some (hp s r a s₁ h₁)]
  exact hf a s₁ r v s' h

theorem cursorExt_pure {α : Type} (a : α) : CursorExt (pure a : Cursor α) := by
  intro s r v s' h
  cases h; rfl

theorem cursorExt_failure {α : Type} : CursorExt (failure : Cursor α) := by
  intro s r v s' h; cases h

theorem cursorExt_ite {α : Type} {c : Prop} [Decidable c] {p q : Cursor α} (hp : CursorExt p)
    (hq : CursorExt q) : CursorExt (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem take_apply (n : Nat) (s : List UInt8) :
    take n s = if n ≤ s.length then some (s.take n, s.drop n) else none := rfl

theorem cursorExt_take (n : Nat) : CursorExt (take n) := by
  intro s r v s' h
  rw [take_apply] at h ⊢
  split at h
  · rename_i hn
    cases h
    rw [ite_eq_left (by simp; omega), List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
  · cases h

theorem take_append (l rest : List UInt8) : take l.length (l ++ rest) = some (l, rest) := by
  rw [take_apply, ite_eq_left (by simp)]
  simp

theorem cursorExt_readU32 : CursorExt readU32 :=
  cursorExt_bind (cursorExt_take 4) fun _ => cursorExt_pure _

theorem cursorExt_readByte : CursorExt readByte := by
  unfold readByte
  refine cursorExt_bind (cursorExt_take 1) fun bs => ?_
  split
  · exact cursorExt_pure _
  · exact cursorExt_failure

theorem cursorExt_readCount (w : Nat) : CursorExt (readCount w) := by
  intro s r v s' h
  unfold readCount at h ⊢
  rw [cursor_bind_apply] at h
  obtain ⟨⟨n, s₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  rw [cursor_bind_some (cursorExt_readU32 s r n s₁ h₁)]
  have hg : ∀ t : List UInt8, (get : Cursor (List UInt8)) t = some (t, t) := fun _ => rfl
  rw [cursor_bind_some (hg s₁)] at h
  rw [cursor_bind_some (hg (s₁ ++ r))]
  split at h
  · rw [cursor_bind_apply] at h; cases h
  · rename_i hc
    cases h
    split
    · rename_i hc'
      exfalso; apply hc
      simp only [List.length_append] at hc'
      exact lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hc'
    · rfl

theorem cursorExt_mapM {α β : Type} {f : α → Cursor β} (hf : ∀ a, CursorExt (f a)) :
    ∀ l : List α, CursorExt (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact cursorExt_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact cursorExt_bind (hf a) fun _ => cursorExt_bind (cursorExt_mapM hf l) fun _ => cursorExt_pure _

theorem cursorExt_readId (bound : Nat) : CursorExt (readId bound) := by
  unfold readId
  refine cursorExt_bind cursorExt_readU32 fun id => ?_
  change CursorExt (if id ≥ bound then (failure >>= fun _ => pure id) else pure id)
  exact cursorExt_ite (cursorExt_bind cursorExt_failure fun _ => cursorExt_pure _) (cursorExt_pure _)

theorem cursorExt_readRow (nb : Nat) : CursorExt (readRow nb) := by
  unfold readRow
  exact cursorExt_bind (cursorExt_readId nb) fun _ => cursorExt_bind (cursorExt_readId nb) fun _ =>
    cursorExt_bind (cursorExt_take 32) fun _ => cursorExt_bind cursorExt_readU32 fun _ => cursorExt_pure _

theorem cursorExt_readU32Table : CursorExt readU32Table := by
  unfold readU32Table
  exact cursorExt_bind (cursorExt_readCount 4) fun n => cursorExt_mapM (fun _ => cursorExt_readU32) _

theorem cursorExt_readLevelTable : CursorExt readLevelTable := by
  unfold readLevelTable
  exact cursorExt_bind (cursorExt_readCount 5) fun n => cursorExt_mapM (fun _ =>
    cursorExt_bind cursorExt_readU32 fun _ => cursorExt_bind cursorExt_readByte fun _ => cursorExt_pure _) _

/-- The table tail of `readModule`, which `decodeArtifactTables` runs to the end of its bytes. -/
def tablesGo (nb : Nat) : Cursor (List Nat × List (Nat × Nat) × List Nat × List BootRow) := do
  let names ← readU32Table
  let levels ← readLevelTable
  let terms ← readU32Table
  let n ← readCount 44
  let rows ← (List.range n).mapM fun _ => readRow nb
  pure (names, levels, terms, rows)

theorem cursorExt_tablesGo (nb : Nat) : CursorExt (tablesGo nb) := by
  unfold tablesGo
  exact cursorExt_bind cursorExt_readU32Table fun _ => cursorExt_bind cursorExt_readLevelTable fun _ =>
    cursorExt_bind cursorExt_readU32Table fun _ => cursorExt_bind (cursorExt_readCount 44) fun n =>
      cursorExt_bind (cursorExt_mapM (fun _ => cursorExt_readRow nb) _) fun _ => cursorExt_pure _

theorem decodeArtifactTables_go {nb : Nat} {t : List UInt8}
    {X : List Nat × List (Nat × Nat) × List Nat × List BootRow} (h : decodeArtifactTables nb t = some X)
    (rest : List UInt8) : tablesGo nb (t ++ rest) = some (X, rest) := by
  have h' : (tablesGo nb t).bind (fun x => if x.2 = [] then some x.1 else none) = some X := h
  obtain ⟨⟨v, r⟩, hv, h'⟩ := Option.bind_eq_some_iff.mp h'
  simp only at h'
  split at h'
  · rename_i hr
    cases h'; subst hr
    simpa using cursorExt_tablesGo nb t rest X ([] : List UInt8) hv
  · cases h'

theorem readModule_eq (nb : Nat) : readModule nb =
    readText >>= fun nm => readU32Table >>= fun dr => tablesGo nb >>= fun tb =>
      pure (BootModule.mk nm dr tb.1 tb.2.1 tb.2.2.1 tb.2.2.2) := by
  unfold readModule tablesGo
  simp only [bind_assoc, pure_bind]

theorem le32_length (n : Nat) : (le32 n).length = 4 := rfl

theorem u32LE_le32 {n : Nat} (h : n < 2 ^ 32) : u32LE (le32 n) = n := by
  simp only [u32LE, le32, natOfBytesLE, UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem readU32_le32 {n : Nat} (h : n < 2 ^ 32) (rest : List UInt8) :
    readU32 (le32 n ++ rest) = some (n, rest) := by
  unfold readU32
  rw [cursor_bind_some (by simpa [le32_length] using take_append (le32 n) rest)]
  change some (u32LE (le32 n), rest) = _
  rw [u32LE_le32 h]

theorem readByte_cons (b : UInt8) (rest : List UInt8) : readByte (b :: rest) = some (b.toNat, rest) := by
  unfold readByte
  rw [cursor_bind_some (by simpa using take_append [b] rest)]
  rfl

theorem readCount_le32 {w n : Nat} (h : n < 2 ^ 32) {rest : List UInt8} (hn : n ≤ rest.length / w) :
    readCount w (le32 n ++ rest) = some (n, rest) := by
  unfold readCount
  rw [cursor_bind_some (readU32_le32 h rest)]
  have hg : (get : Cursor (List UInt8)) rest = some (rest, rest) := rfl
  rw [cursor_bind_some hg]
  split
  · rename_i hc; omega
  · rfl

/-- Reading `l.length` items off their concatenated encodings, one chunk each. -/
theorem mapM_read_chunks {β γ : Type} {p : Cursor γ} :
    ∀ (l : List β) (chunks : List (List UInt8)) (ys : List γ),
      l.length = chunks.length → ys.length = chunks.length →
      (∀ k (hk : k < chunks.length) (hy : k < ys.length) r, p (chunks[k] ++ r) = some (ys[k], r)) →
      ∀ rest, l.mapM (fun _ => p) (chunks.flatten ++ rest) = some (ys, rest)
  | [], [], [], _, _, _, rest => rfl
  | _ :: l, c :: cs, y :: ys, hl, hy, h, rest => by
    have h0 := h 0 (by simp) (by simp) (cs.flatten ++ rest)
    simp only [List.getElem_cons_zero] at h0
    rw [List.mapM_cons, List.flatten_cons, List.append_assoc, cursor_bind_some h0]
    rw [cursor_bind_some (mapM_read_chunks l cs ys (by simpa using hl) (by simpa using hy)
      (fun k hk hy' r => h (k + 1) (by simpa using hk) (by simpa using hy') r) rest)]
    rfl
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | _, [], _ :: _, _, hy, _, _ => by simp at hy
  | _, _ :: _, [], _, hy, _, _ => by simp at hy

theorem readU32Table_enc {xs : List Nat} (hx : ∀ x ∈ xs, x < 2 ^ 32) (hlen : xs.length < 2 ^ 32)
    (rest : List UInt8) : readU32Table (encU32Table xs ++ rest) = some (xs, rest) := by
  unfold readU32Table encU32Table
  have hfl : xs.flatMap le32 = (xs.map le32).flatten := by simp [List.flatMap]
  have hflen : (xs.flatMap le32).length = 4 * xs.length := by
    clear hx hlen hfl
    induction xs with
    | nil => rfl
    | cons y ys ih => simp only [List.flatMap_cons, List.length_append, le32_length, ih, List.length_cons]; omega
  rw [List.append_assoc, cursor_bind_some (readCount_le32 hlen (by simp [hflen]; omega))]
  rw [hfl]
  exact mapM_read_chunks _ _ _ (by simp) (by simp)
    (fun k hk hy r => by simpa using readU32_le32 (hx _ (List.getElem_mem hy)) r) rest

theorem readText_enc {n : List UInt8} {s : String} (hu : utf8 n = some s) (hn : n.length < 2 ^ 32)
    (rest : List UInt8) : readText (encBlob n ++ rest) = some (s, rest) := by
  unfold readText encBlob
  rw [List.append_assoc, cursor_bind_some (readCount_le32 hn (by simp)),
    cursor_bind_some (take_append n rest)]
  simp only [hu]
  rfl

theorem readIdentity_enc {i : BootIdentity} (hm : i.module < 2 ^ 32) (hd : i.digest.length = 32)
    (hp : i.provenance ≤ 2) (rest : List UInt8) :
    readIdentity (encIdentity i ++ rest) = some (i, rest) := by
  unfold readIdentity encIdentity
  simp only [List.append_assoc, List.singleton_append]
  rw [cursor_bind_some (readU32_le32 hm _)]
  have ht := take_append i.digest (UInt8.ofNat i.provenance :: rest)
  rw [hd] at ht
  rw [cursor_bind_some ht, cursor_bind_some (readByte_cons _ rest)]
  have hpv : (UInt8.ofNat i.provenance).toNat = i.provenance := by
    simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega
  rw [hpv]
  split
  · omega
  · rfl

theorem readPair_enc {o r : Nat} (ho : o < 2 ^ 32) (hr : r < 2 ^ 32) (rest : List UInt8) :
    (do let a ← readU32; let b ← readU32; pure (a, b) : Cursor (Nat × Nat)) (le32 o ++ le32 r ++ rest) =
      some ((o, r), rest) := by
  rw [List.append_assoc, cursor_bind_some (readU32_le32 ho _), cursor_bind_some (readU32_le32 hr _)]
  rfl

theorem readModule_enc {nb : Nat} {n t : List UInt8} {d : List Nat} {s : String}
    {X : List Nat × List (Nat × Nat) × List Nat × List BootRow}
    (hu : utf8 n = some s) (hn : n.length < 2 ^ 32) (hd : ∀ x ∈ d, x < 2 ^ 32) (hdl : d.length < 2 ^ 32)
    (ht : decodeArtifactTables nb t = some X) (rest : List UInt8) :
    readModule nb (encBlob n ++ encU32Table d ++ t ++ rest) =
      some (BootModule.mk s d X.1 X.2.1 X.2.2.1 X.2.2.2, rest) := by
  rw [readModule_eq]
  simp only [List.append_assoc]
  rw [cursor_bind_some (readText_enc hu hn _), cursor_bind_some (readU32Table_enc hd hdl _),
    cursor_bind_some (decodeArtifactTables_go ht rest)]
  rfl

theorem remaining_apply (s : List UInt8) : remaining s = some (s.length, s) := rfl

theorem flatMap_encIdentity_length {ids : List BootIdentity} (h : ∀ i ∈ ids, i.digest.length = 32) :
    (ids.flatMap encIdentity).length = 37 * ids.length := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encIdentity, le32_length,
      List.length_nil, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    omega

theorem flatMap_pair_length (owners : List (Nat × Nat)) :
    (owners.flatMap fun p => le32 p.1 ++ le32 p.2).length = 8 * owners.length := by
  induction owners with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, le32_length, ih]
    omega

theorem take_append_of_length {l : List UInt8} {n : Nat} (h : l.length = n) (rest : List UInt8) :
    take n (l ++ rest) = some (l, rest) := by
  subst h; exact take_append l rest

theorem take_pad (a b c d rest : List UInt8) :
    take ((4 - ((a ++ (b ++ (c ++ (d ++ (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++
        rest))))).length - (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++ rest).length) % 4) % 4)
      (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++ rest) =
    some (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0, rest) := by
  have e : (a ++ (b ++ (c ++ (d ++ (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++
      rest))))).length - (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++ rest).length =
      (a ++ (b ++ (c ++ d))).length := by
    simp only [List.length_append]; omega
  rw [e]
  exact take_append_of_length (by simp) rest

/-! ### 3. The decoder reads the layout back -/

/-- `decodeRegistry` reads `bootLayout` back: a 32-byte toolchain, identities with 32-byte digests
and provenance at most 2, as many owners as declarations, and modules whose tables decode. -/
theorem decodeRegistry_bootLayout (toolchain : List UInt8) (ids : List BootIdentity)
    (owners : List (Nat × Nat)) (names : List (List UInt8)) (directs : List (List Nat))
    (tables : List (List UInt8)) (mods : List BootModule) (declCount nameBound : Nat)
    (htc : toolchain.length = 32)
    (hids : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32)
    (hown : owners.length = declCount ∧ ∀ p ∈ owners, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32)
    (hlen : names.length = ids.length ∧ directs.length = ids.length ∧ tables.length = ids.length ∧
      mods.length = ids.length)
    (hmods : ∀ k (hk : k < mods.length),
      ∃ (hn : k < names.length) (hd : k < directs.length) (ht : k < tables.length),
        utf8 (names[k]'hn) = some (mods[k]'hk).name ∧ (directs[k]'hd) = (mods[k]'hk).direct ∧
        (∀ x ∈ directs[k]'hd, x < 2 ^ 32) ∧
        decodeArtifactTables nameBound (tables[k]'ht) =
          some ((mods[k]'hk).names, (mods[k]'hk).levels, (mods[k]'hk).terms, (mods[k]'hk).rows))
    (hsmall : ids.length < 2 ^ 32 ∧ declCount < 2 ^ 32 ∧ (∀ n ∈ names, n.length < 2 ^ 32) ∧
      (∀ d ∈ directs, d.length < 2 ^ 32)) :
    decodeRegistry
        (bootLayout toolchain ids owners
          ((List.range ids.length).filterMap fun k => do
            let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
            pure (encBlob n ++ encU32Table d ++ t)))
        declCount nameBound =
      some ⟨toolchain, ids, owners, mods⟩ := by
  obtain ⟨hnl, hdl, htl, hml⟩ := hlen
  obtain ⟨hidl, hdc, hnamesS, hdirsS⟩ := hsmall
  have hfm : ((List.range ids.length).filterMap fun k => do
        let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
        pure (encBlob n ++ encU32Table d ++ t)) =
      (List.range ids.length).map fun k =>
        encBlob (names.getD k List.nil) ++ encU32Table (directs.getD k List.nil) ++ tables.getD k List.nil := by
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < names.length by omega),
      List.getElem?_eq_getElem (show k < directs.length by omega),
      List.getElem?_eq_getElem (show k < tables.length by omega)]
  have hidFM : ids.flatMap encIdentity = (ids.map encIdentity).flatten := by simp [List.flatMap]
  have hownFM : (owners.flatMap fun p => le32 p.1 ++ le32 p.2) =
      (owners.map fun p => le32 p.1 ++ le32 p.2).flatten := by simp [List.flatMap]
  have hdig : ∀ i ∈ ids, i.digest.length = 32 := fun i hi => (hids i hi).1
  have hidLen := flatMap_encIdentity_length hdig
  have hownLen := flatMap_pair_length owners
  rw [hfm]
  unfold decodeRegistry decodeRegistry.go
  simp only [bootLayout, bootHeader, encOwners, List.append_assoc, StateT.run]
  rw [cursor_bind_some (take_append bootMagic _)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [cursor_bind_some (take_append_of_length htc _)]
  rw [cursor_bind_some (readCount_le32 hidl ?h37)]
  case h37 => simp only [List.length_append, hidLen]; omega
  rw [hidFM]
  rw [cursor_bind_some (mapM_read_chunks (List.range ids.length) (ids.map encIdentity) ids (by simp) (by simp)
    (fun k hk hy r => by
      simp only [List.getElem_map]
      exact readIdentity_enc (hids _ (List.getElem_mem hy)).2.2 (hids _ (List.getElem_mem hy)).1
        (hids _ (List.getElem_mem hy)).2.1 r) _)]
  rw [cursor_bind_some (remaining_apply _)]
  rw [← hidFM, cursor_bind_some (take_pad _ _ _ _ _)]
  rw [ite_eq_right (by simp)]
  have hol : owners.length < 2 ^ 32 := by rw [hown.1]; exact hdc
  rw [cursor_bind_some (readCount_le32 hol ?h8)]
  case h8 => simp only [List.length_append, hownLen]; omega
  rw [ite_eq_right (by simp [hown.1])]
  rw [hownFM, cursor_bind_some (mapM_read_chunks (List.range owners.length)
    (owners.map fun p => le32 p.1 ++ le32 p.2) owners (by simp) (by simp)
    (fun k hk hy r => by
      simp only [List.getElem_map]
      exact readPair_enc (hown.2 _ (List.getElem_mem hy)).1 (hown.2 _ (List.getElem_mem hy)).2 r) _)]
  have hmodsRead := mapM_read_chunks (p := readModule nameBound) (rest := List.nil) ids
    ((List.range ids.length).map fun k =>
      encBlob (names.getD k List.nil) ++ (encU32Table (directs.getD k List.nil) ++ tables.getD k List.nil))
    mods (by simp) (by simp; omega) (fun k hk hy r => by
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨hn, hd, ht, hu, hdir, hdx, hdec⟩ := hmods k hy
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hd,
        List.getElem?_eq_getElem ht, Option.getD_some]
      have h := readModule_enc hu (hnamesS _ (List.getElem_mem hn)) hdx (hdirsS _ (List.getElem_mem hd)) hdec r
      have hm : BootModule.mk mods[k].name directs[k] mods[k].names mods[k].levels mods[k].terms
          mods[k].rows = mods[k] := by rw [hdir]
      rw [← hm]
      simpa [List.append_assoc] using h)
  rw [List.append_nil] at hmodsRead
  rw [cursor_bind_some hmodsRead]
  rfl

/-! ### Assembly helpers -/

theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r hi ih =>
      rw [ih, List.reverse_cons, List.append_assoc]
      congr 1
      have hi' : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
      rw [List.drop_eq_getElem_cons hi']
      simp only [List.singleton_append, List.cons.injEq, and_true, Array.getElem_toList]
      exact getElem!_pos bs.data i hi
    | case2 i r hi =>
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hi), List.append_nil]
  unfold ByteArray.toList
  rw [h 0 List.nil]
  simp

theorem utf8_toUTF8 (s : String) : utf8 s.toUTF8.toList = some s := by
  unfold utf8
  have hb : ByteArray.mk s.toUTF8.toList.toArray = s.toByteArray := by
    rw [byteArray_toList_eq, String.toUTF8_eq_toByteArray]
  rw [hb]
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  rfl


/-- A level the arena marks closed is closed in a projection whose levels are the arena's. -/
theorem levelClosed_of_arena {levels : verified_arena.Arena level_ast.Univ} {Vl : Array (LevelView Nat)}
    (hbelow : ∀ (i : Nat) (u : level_ast.Univ), arenaCell levels i = some u → i < arenaLen levels)
    (hrows : (arenaList levels).map (·.map levelView) = Vl.toList.map some) {l : U32}
    (h : Layered.Terms.LevelClosedA (arenaCell levels) l) : LevelClosed Vl l.val := by
  have hget : ∀ (i : Nat) (u : level_ast.Univ), arenaCell levels i = some u →
      Vl[i]? = some (levelView u) := by
    intro i u hu
    have hi : i < arenaLen levels := hbelow i u hu
    have e := congrArg (fun l => l[i]?) hrows
    simp only [arenaList, List.getElem?_map, List.getElem?_range hi, Option.map_some, hu,
      Array.getElem?_toList] at e
    cases hv : Vl[i]? with
    | none => rw [hv] at e; cases e
    | some v => rw [hv] at e; cases Option.some.inj e; rfl
  induction h with
  | zero hz => exact .zero (by rw [hget _ _ hz]; rfl)
  | succ hs _ ih => exact .succ (by rw [hget _ _ hs]; rfl) ih
  | max hm _ _ iha ihb => exact .max (by rw [hget _ _ hm]; rfl) iha ihb
  | imax hm _ _ iha ihb => exact .imax (by rw [hget _ _ hm]; rfl) iha ihb

/-- Two strictly increasing lists with the same elements are equal. -/
theorem eq_of_strictMono_mem : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).mp (by simp)) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, hm => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp (by simp)) with h | h
      · exact h
      rcases List.mem_cons.mp ((hm b).mpr (by simp)) with h' | h'
      · exact h'.symm
      have := h₂.1 a h; have := h₁.1 b h'; omega
    subst hab
    congr 1
    refine eq_of_strictMono_mem h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with h | h
      · have := h₁.1 x hx; omega
      · exact h
    · rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with h | h
      · have := h₂.1 x hx; omega
      · exact h

/-- `EncodeBootstrapRegistrySpec`'s conclusion for one encoder run, over the level range bound and the
`declK` premise on `V`. -/
theorem encode_bootstrap_registry_core (hlayout : EncodeBootstrapHeadLayoutSpec) (hkl : Leap.Statement.SortUnstableByKeyLaw)
    {input : parse.Input} {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize}
    {reg : alloc.vec.Vec U8} {tailBytes : List U8} (hv : BootstrapViewsOK input sections)
    (hbelow : ∀ (i : Nat) (u : level_ast.Univ), arenaCell input.t.u.levels i = some u →
      i < arenaLen input.t.u.levels)
    (henc : parse.artifact.io.bootstrap.encode_bootstrap_registry_head input sections toolchain =
      Result.ok (.Ok reg))
    (htail : StreamModulesTail input sections tailBytes)
    {declCount : Nat}
    (hds : ∃ ds : List U32, ds.Nodup ∧ ds.length = declCount ∧
        ∀ k : U32, k ∈ ds ↔ ∃ d, lookupDeclInMap input.env.decls k = Result.ok (some d)) :
    ∃ R : RegistryProjection,
      decodeRegistry (u8ListToUInt8 (reg.val ++ tailBytes)) declCount (arenaLen input.env.names) = some R ∧
      BootstrapRegistryOf input sections toolchain R ∧
      ∀ V : ImageProjection,
        WriterRowsWith input (some R) V.rows →
        V.decls.toList.Pairwise (fun a b => a.name < b.name) →
        (∀ row ∈ V.decls, row.name < 2 ^ 32) →
        (∀ row ∈ V.decls, (declK row).isSome) →
        RegistryOwnership V R ∧ RegistryLevelsClosed V R := by
  obtain ⟨ids, triples, hregHead, hidsL, htriM, htriN, htriS, hidsB, htriB, htriE, hsec⟩ :=
    hlayout input sections toolchain reg hkl hv henc
  obtain ⟨modules, htailFlat, hmodL, hmodSec⟩ := htail
  have hreg : u8ListToUInt8 (reg.val ++ tailBytes) =
      bootLayout (u8ListToUInt8 toolchain.val) ids (triples.map fun t => (t.2.1, t.2.2)) modules := by
    rw [u8ListToUInt8_append, hregHead, htailFlat]; rfl
  have hm := hv.modulesOK
  simp only at hm
  choose inst nmStr tbl nms lvs tms rws hlk hdv het hdec hcnt hdn hlc using hm
  -- The layout spec's section data are the chosen views
  have hsec' : ∀ ord (hord : ord < sections.val.length),
      ids[ord]? = some ⟨(sections.val[ord]'hord).1.val, u8ListToUInt8 (sections.val[ord]'hord).2.val,
        provenanceByte (inst ord hord).provenance⟩ ∧
      modules[ord]? = some (encModule (nmStr ord hord).toUTF8.toList
        ((inst ord hord).direct.val.map (·.val)) (u8ListToUInt8 (tbl ord hord).val)) ∧
      (nmStr ord hord).toUTF8.toList.length < 2 ^ 32 ∧ (inst ord hord).direct.val.length < 2 ^ 32 := by
    intro ord hord
    obtain ⟨i', s', t', hl', hd', ht', hid, hsl, hdl⟩ := hsec ord hord
    obtain ⟨i'', s'', t'', hl'', hd'', ht'', hmo⟩ := hmodSec ord hord
    rw [hlk ord hord] at hl' hl''
    cases Option.some.inj (Result.ok_injective hl')
    cases Option.some.inj (Result.ok_injective hl'')
    rw [hdv ord hord] at hd' hd''
    cases Option.some.inj hd'
    cases Option.some.inj hd''
    rw [het ord hord] at ht' ht''
    cases Result.ok_injective ht'
    cases Result.ok_injective ht''
    exact ⟨hid, hmo, hsl, hdl⟩
  -- Owner triples are the declaration rows of the sections
  have hru : ∀ (c : Usize) (r : Nat), r < c.val → ∃ ru : Usize, ru.val = r := fun c r hr =>
    ⟨Usize.ofNatCore r (by have := c.hBounds; omega), by simp [Usize.ofNatCore]⟩
  have hOT : ∀ t, OwnerTriple input sections t ↔ ∃ (hord : t.2.1 < sections.val.length)
      (hr : t.2.2 < (rws t.2.1 hord).length), ((rws t.2.1 hord)[t.2.2]'hr).name = t.1 := by
    intro t
    constructor
    · rintro ⟨hord, i', c, nm, hl, hc, hlt, hdecl, hnm⟩
      rw [hlk t.2.1 hord] at hl
      cases Option.some.inj (Result.ok_injective hl)
      obtain ⟨cnt, hcnt', hcv⟩ := hcnt t.2.1 hord
      rw [hcnt'] at hc
      cases Result.ok_injective hc
      have hr : t.2.2 < (rws t.2.1 hord).length := by omega
      obtain ⟨ru, hruv⟩ := hru _ t.2.2 hlt
      obtain ⟨k, hk, hkv⟩ := hdn t.2.1 hord t.2.2 hr ru hruv
      rw [hdecl ru hruv] at hk
      cases Option.some.inj (Result.ok_injective hk)
      exact ⟨hord, hr, by rw [← hkv, hnm]⟩
    · rintro ⟨hord, hr, hname⟩
      obtain ⟨cnt, hcnt', hcv⟩ := hcnt t.2.1 hord
      obtain ⟨ru, hruv⟩ := hru cnt t.2.2 (by omega)
      obtain ⟨k, hk, hkv⟩ := hdn t.2.1 hord t.2.2 hr ru hruv
      refine ⟨hord, inst t.2.1 hord, cnt, k, hlk t.2.1 hord, hcnt', by omega, fun ix hix => ?_, by rw [hkv, hname]⟩
      have : ix = ru := UScalar.eq_of_val_eq (hix.trans hruv.symm)
      rw [this]; exact hk
  have hdecDet : ∀ ord (hord : ord < sections.val.length) (i' : parse.artifact.Installed) (t' : Slice U8)
      ns ls ts rs,
      lookupArtifactInMap input.views.artifacts (sections.val[ord]'hord).1 = Result.ok (some i') →
      storage.packed.MappedArtifactRows.encoded_tables i'.rows = Result.ok t' →
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 t'.val) = some (ns, ls, ts, rs) →
      rs = rws ord hord := by
    intro ord hord i' t' ns ls ts rs hl ht hd
    rw [hlk ord hord] at hl
    cases Option.some.inj (Result.ok_injective hl)
    rw [het ord hord] at ht
    cases Result.ok_injective ht
    rw [hdec ord hord] at hd
    cases hd
    rfl
  -- Owner names are the declared keys, once each
  have hNameMem : ∀ m, m ∈ triples.map (·.1) ↔ ∃ (k : U32) (d : env.Decl),
      lookupDeclInMap input.env.decls k = Result.ok (some d) ∧ k.val = m := by
    intro m
    constructor
    · intro hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hord, hr, hname⟩ := (hOT t).mp ((htriM t).mp ht)
      obtain ⟨k, d, hk, hl⟩ := hv.ownersDeclared t.2.1 hord (inst t.2.1 hord) (tbl t.2.1 hord)
        (nms t.2.1 hord) (lvs t.2.1 hord) (tms t.2.1 hord) (rws t.2.1 hord) (hlk _ _) (het _ _) (hdec _ _)
        _ (List.getElem_mem hr)
      exact ⟨k, d, hl, by rw [hk, hname]⟩
    · rintro ⟨k, d, hl, rfl⟩
      obtain ⟨ord, hord, i', t', ns, ls, ts, rs, r, hr, hl', ht', hd', hname⟩ := hv.ownersComplete k d hl
      have hrs := hdecDet ord hord i' t' ns ls ts rs hl' ht' hd'
      subst hrs
      exact List.mem_map.mpr ⟨(k.val, ord, r), (htriM _).mpr ((hOT _).mpr ⟨hord, hr, hname⟩), rfl⟩
  have hNamesNodup : (triples.map (·.1)).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) htriN
    obtain ⟨ho1, hr1, hn1⟩ := (hOT x).mp ((htriM x).mp hx)
    obtain ⟨ho2, hr2, hn2⟩ := (hOT y).mp ((htriM y).mp hy)
    obtain ⟨heo, her⟩ := hv.ownersUnique x.2.1 y.2.1 ho1 ho2 (inst _ ho1) (inst _ ho2) (tbl _ ho1)
      (tbl _ ho2) _ _ _ _ _ _ (rws _ ho1) (rws _ ho2) x.2.2 y.2.2 hr1 hr2 (hlk _ _) (hlk _ _) (het _ _)
      (het _ _) (hdec _ _) (hdec _ _) (by rw [hn1, hn2, hxy])
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    simp only at heo her hxy
    subst heo her hxy
    rfl
  obtain ⟨ds, hdsN, hdsL, hdsM⟩ := hds
  have hcount : triples.length = declCount := by
    have hperm : (triples.map (·.1)).Perm (ds.map (·.val)) := by
      rw [List.perm_ext_iff_of_nodup hNamesNodup
        (List.Nodup.map (fun a b h => UScalar.eq_of_val_eq h) hdsN)]
      intro m
      rw [hNameMem m]
      constructor
      · rintro ⟨k, d, hl, rfl⟩
        exact List.mem_map.mpr ⟨k, (hdsM k).mpr ⟨d, hl⟩, rfl⟩
      · intro hm
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        obtain ⟨d, hl⟩ := (hdsM k).mp hk
        exact ⟨k, d, hl, rfl⟩
    have := hperm.length_eq
    simp only [List.length_map] at this
    rw [this, hdsL]
  -- The registry's per-section lists
  obtain ⟨names, hnamesD⟩ : ∃ l : List (List UInt8),
      l = List.ofFn (n := sections.val.length) fun i => (nmStr i i.2).toUTF8.toList := ⟨_, rfl⟩
  obtain ⟨directs, hdirsD⟩ : ∃ l : List (List Nat),
      l = List.ofFn (n := sections.val.length) fun i => (inst i i.2).direct.val.map (·.val) := ⟨_, rfl⟩
  obtain ⟨tables, htabsD⟩ : ∃ l : List (List UInt8),
      l = List.ofFn (n := sections.val.length) fun i => u8ListToUInt8 (tbl i i.2).val := ⟨_, rfl⟩
  obtain ⟨mods, hmodsD⟩ : ∃ l : List BootModule,
      l = List.ofFn (n := sections.val.length) fun i => BootModule.mk (nmStr i i.2)
        ((inst i i.2).direct.val.map (·.val)) (nms i i.2) (lvs i i.2) (tms i i.2) (rws i i.2) := ⟨_, rfl⟩
  have hnamesL : names.length = sections.val.length := by rw [hnamesD]; simp
  have hdirsL : directs.length = sections.val.length := by rw [hdirsD]; simp
  have htabsL : tables.length = sections.val.length := by rw [htabsD]; simp
  have hmodsL : mods.length = sections.val.length := by rw [hmodsD]; simp
  have hnamesG : ∀ k (hk : k < names.length), names[k] = (nmStr k (by omega)).toUTF8.toList := by
    intro k hk; subst hnamesD; simp [List.getElem_ofFn]
  have hdirsG : ∀ k (hk : k < directs.length),
      directs[k] = (inst k (by omega)).direct.val.map (·.val) := by
    intro k hk; subst hdirsD; simp [List.getElem_ofFn]
  have htabsG : ∀ k (hk : k < tables.length), tables[k] = u8ListToUInt8 (tbl k (by omega)).val := by
    intro k hk; subst htabsD; simp [List.getElem_ofFn]
  have hmodsG : ∀ k (hk : k < mods.length), mods[k] = BootModule.mk (nmStr k (by omega))
      ((inst k (by omega)).direct.val.map (·.val)) (nms k (by omega)) (lvs k (by omega))
      (tms k (by omega)) (rws k (by omega)) := by
    intro k hk; subst hmodsD; simp [List.getElem_ofFn]
  have hmodEq : modules = ((List.range ids.length).filterMap fun k => do
      let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
      pure (encBlob n ++ encU32Table d ++ t)) := by
    have hfm : ((List.range ids.length).filterMap fun k => do
          let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
          pure (encBlob n ++ encU32Table d ++ t)) =
        (List.range ids.length).map fun k =>
          encBlob (names.getD k List.nil) ++ encU32Table (directs.getD k List.nil) ++ tables.getD k List.nil := by
      rw [← List.filterMap_eq_map]
      apply List.filterMap_congr
      intro k hk
      have hk' := List.mem_range.mp hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < names.length by omega),
        List.getElem?_eq_getElem (show k < directs.length by omega),
        List.getElem?_eq_getElem (show k < tables.length by omega)]
    rw [hfm]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < sections.val.length
    · rw [(hsec' k hk).2.1, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
        List.getD_eq_getElem (hn := by omega), List.getD_eq_getElem (hn := by omega),
        List.getD_eq_getElem (hn := by omega), hnamesG, hdirsG, htabsG]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  -- Decoding the layout
  have htc : (u8ListToUInt8 toolchain.val).length = 32 := by
    simp [u8ListToUInt8, toolchain.property]
  have hidsOK : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32 := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    have hk' : k < sections.val.length := by omega
    have e : ids[k] = ⟨(sections.val[k]'hk').1.val, u8ListToUInt8 (sections.val[k]'hk').2.val,
        provenanceByte (inst k hk').provenance⟩ :=
      Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hsec' k hk').1)
    rw [e]
    refine ⟨by simp [u8ListToUInt8, (sections.val[k]'hk').2.property], ?_, ?_⟩
    · cases (inst k hk').provenance <;> simp [provenanceByte]
    · have := (sections.val[k]'hk').1.hBounds; simpa using this
  have hdecR := decodeRegistry_bootLayout (u8ListToUInt8 toolchain.val) ids
    (triples.map fun t => (t.2.1, t.2.2)) names directs tables mods declCount (arenaLen input.env.names)
    htc hidsOK
    ⟨by simp [hcount], fun p hp => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp; exact htriE t ht⟩
    ⟨by omega, by omega, by omega, by omega⟩
    (fun k hk => by
      have hk' : k < sections.val.length := by omega
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hnamesG, hmodsG]; exact utf8_toUTF8 _
      · rw [hdirsG, hmodsG]
      · rw [hdirsG]; intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        have := y.hBounds; simpa using this
      · rw [htabsG, hmodsG]; exact hdec k hk')
    ⟨by omega, by omega, fun nm hnm => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnm
        rw [hnamesG]; exact (hsec' k (by omega)).2.2.1,
      fun d hd => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
        rw [hdirsG, List.length_map]; exact (hsec' k (by omega)).2.2.2⟩
  refine ⟨⟨u8ListToUInt8 toolchain.val, ids, triples.map fun t => (t.2.1, t.2.2), mods⟩,
    by rw [hreg, hmodEq]; exact hdecR, ⟨rfl, hidsL, hmodsL, fun ord hord => ?_⟩, ?_⟩
  · exact ⟨inst ord hord, nmStr ord hord, tbl ord hord, nms ord hord, lvs ord hord, tms ord hord,
      rws ord hord, hlk ord hord, hdv ord hord, het ord hord, hdec ord hord, (hsec' ord hord).1,
      by rw [List.getElem?_eq_getElem (show ord < mods.length by omega), hmodsG]⟩
  intro V hrows hasc hbnd hsome
  have hVdecls : ∀ k : U32, observe (lookupDeclInMap input.env.decls k) =
      match V.decls.find? (·.name = k.val) with
      | some row => match declK row with | some d => .present d | none => .nonreturn
      | none => .absent := hrows.decls
  -- `V`'s names are the declared keys
  have hVmem : ∀ m, m ∈ V.decls.toList.map (·.name) ↔ ∃ (k : U32) (d : env.Decl),
      lookupDeclInMap input.env.decls k = Result.ok (some d) ∧ k.val = m := by
    intro m
    constructor
    · intro hm
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
      have hrowA : row ∈ V.decls := Array.mem_toList_iff.mp hrow
      obtain ⟨k, hkv⟩ : ∃ k : U32, k.val = row.name :=
        ⟨U32.ofNatCore row.name (hbnd row hrowA), by simp [U32.ofNatCore]⟩
      have hk := hVdecls k
      cases hf : V.decls.find? (·.name = k.val) with
      | none =>
        exact absurd (Array.find?_eq_none.mp hf row hrowA) (by simp [hkv])
      | some row' =>
        have hrow'mem := Array.mem_of_find?_eq_some hf
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hsome row' hrow'mem)
        rw [hf] at hk
        simp only [hd] at hk
        exact ⟨k, d, observe_present.mp hk, hkv⟩
    · rintro ⟨k, d, hl, rfl⟩
      have hk := hVdecls k
      rw [observe_present.mpr hl] at hk
      cases hf : V.decls.find? (·.name = k.val) with
      | none => rw [hf] at hk; cases hk
      | some row =>
        have hn : row.name = k.val := by simpa using Array.find?_some hf
        exact List.mem_map.mpr ⟨row, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf), hn⟩
  have hVnodup : (V.decls.toList.map (·.name)).Nodup :=
    (List.pairwise_map.mpr hasc).imp (fun h => Nat.ne_of_lt h)
  have hLV : triples.map (·.1) = V.decls.toList.map (·.name) := by
    have hperm : (triples.map (·.1)).Perm (V.decls.toList.map (·.name)) := by
      rw [List.perm_ext_iff_of_nodup hNamesNodup hVnodup]
      intro m; rw [hNameMem, hVmem]
    refine eq_of_strictMono_mem (((List.pairwise_map.mpr htriS).and hNamesNodup).imp
      fun h => Nat.lt_of_le_of_ne h.1 h.2) (List.pairwise_map.mpr hasc) (fun m => hperm.mem_iff)
  have hlenTV : triples.length = V.decls.size := by
    have := congrArg List.length hLV
    simpa using this
  refine ⟨⟨by simp [hlenTV], ?_, ?_⟩, ?_⟩
  · rintro o r n ⟨m, row, hm, hrow, hname⟩
    have ho : o < sections.val.length := by
      have := (List.getElem?_eq_some_iff.mp hm).1; simp only at this; omega
    have hmo : m = mods[o]'(by omega) := by
      have := (List.getElem?_eq_some_iff.mp hm).2; exact this.symm
    rw [hmo, hmodsG] at hrow
    obtain ⟨hr, hrow⟩ := List.getElem?_eq_some_iff.mp hrow
    have hOTt : OwnerTriple input sections (n, o, r) :=
      (hOT _).mpr ⟨ho, hr, by rw [hrow]; exact hname⟩
    obtain ⟨i, hi, hti⟩ := List.getElem_of_mem ((htriM _).mpr hOTt)
    refine ⟨i, ?_, ?_⟩
    · have hfeq : V.decls.findIdx? (·.name = n) =
          V.decls.toList.findIdx? (fun r => decide (r.name = n)) := by cases V.decls; simp
      rw [recordOf, hfeq, List.findIdx?_eq_some_iff_getElem]
      have hiV : i < V.decls.toList.length := by simp [← hlenTV]; exact hi
      have hni : (V.decls.toList[i]'hiV).name = n := by
        have := congrArg (fun l => l[i]?) hLV
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiV,
          Option.map_some, Option.some.injEq] at this
        rw [← this, hti]
      refine ⟨hiV, by simpa using hni, fun j hj => ?_⟩
      have hjV : j < V.decls.toList.length := by omega
      intro hjn
      have hjn' : (V.decls.toList[j]'hjV).name = n := by simpa using hjn
      have hnd := List.nodup_iff_injective_get.mp hVnodup
      have : (⟨j, by simpa using hjV⟩ : Fin (V.decls.toList.map (·.name)).length) = ⟨i, by simpa using hiV⟩ :=
        hnd (by simp only [List.get_eq_getElem, List.getElem_map]; rw [hjn', hni])
      simp at this; omega
    · simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hti, Option.map_some]
  · intro i hi
    have hiT : i < triples.length := by omega
    have hiV : i < V.decls.toList.length := by simpa using hi
    obtain ⟨hord, hr, hname⟩ := (hOT _).mp ((htriM _).mp (List.getElem_mem hiT))
    have hni : (V.decls.toList[i]'hiV).name = (triples[i]'hiT).1 := by
      have := congrArg (fun l => l[i]?) hLV
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiT, List.getElem?_eq_getElem hiV,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    refine ⟨(triples[i]'hiT).2.1, (triples[i]'hiT).2.2, V.decls[i], ?_, by simp, ?_⟩
    · simp only [List.getElem?_map, List.getElem?_eq_getElem hiT, Option.map_some]
    · refine ⟨mods[(triples[i]'hiT).2.1]'(by omega), (rws _ hord)[(triples[i]'hiT).2.2]'hr,
        List.getElem?_eq_getElem (show (triples[i]'hiT).2.1 < mods.length by omega), ?_, ?_⟩
      · rw [hmodsG]; exact List.getElem?_eq_getElem hr
      · rw [hname]; simpa using hni.symm
  · intro m hm e he he0
    obtain ⟨o, ho, rfl⟩ := List.getElem_of_mem hm
    have ho' : o < mods.length := ho
    change e ∈ (mods[o]'ho').levels at he
    rw [hmodsG] at he
    obtain ⟨l, hl, hcl⟩ := hlc o (by omega) e he he0
    rw [← hl]
    exact levelClosed_of_arena hbelow hrows.levels hcl

/-! ### 4. Assembly -/

/-- `EncodeBootstrapRegistrySpec` from the layout spec and the decoder round trip; the owner order
is the declaration order of `V` (`WriterRowsWith`, ascending `V.decls`), which gives
`RegistryOwnership`, and the levels of the decoded tables are `V`'s closed levels. -/
theorem encode_bootstrap_registry_of_parts (hlayout : EncodeBootstrapHeadLayoutSpec) :
    EncodeBootstrapRegistrySpec := by
  intro hkl input sections toolchain reg tailBytes hv henc htail declCount hds
  exact encode_bootstrap_registry_core hlayout hkl hv hv.levelsBelow henc htail hds

end Layered.Check
