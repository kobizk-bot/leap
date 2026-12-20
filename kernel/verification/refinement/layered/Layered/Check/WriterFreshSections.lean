import Layered.Check.WriterDecodes
import LeapRefinement.Image.FreshProof
import LeapRefinement.Image.StreamRead
import LeapRefinement.Terms.Arena

/-!
# Fresh-Branch Section Decomposition (`WriterDecodes`)

Decomposes `FreshWriterDecodes` (`Layered.Check.WriterDecodes`) into mechanical per-section
writer specs, a single linear-probing hash-table spec (`StorageTableSpec`), a fresh hints spec
(`WriteHintsFreshSpec`), and a pure packed-node decoder round-trip spec (`PackedDecodeRoundTripSpec`),
and proves the complete assembly (`fresh_writer_decodes_of_sections`).

Also proves the stream-level infrastructure reused by both the fresh and extending branches:
- `loadDirectory_stream_eq` (any successful `loadDirectory` on a written stream returns
  `streamDir count.val secs`);
- `u64At_sec` and `sectionBytes_sec` (mirrors of `StreamRead.u32At_sec` for `u64` and raw sections);
- `TableSlotsOK`, `baseHashTableOK_of_slots`, and `hashLookup_of_slots` (one generic proof covering
  `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE`, including duplicate keys for levels/displays);
- `keyView_injective` (from UTF-8 round-trip injectivity).
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint

/-! ### 1. Proved stream, directory, and hash-table infrastructure -/

private theorem loadDirectory_of_reads (f : ImageFormat) (bytes : ByteArray)
    (fp : U64) (source : U64 × U64) (count : Usize) (secs : List (List U8)) (d : Directory)
    (r1 : bytesAt bytes 0 8 = some magic) (r2 : leNat bytes 8 8 = some version)
    (r3 : bytesAt bytes 16 24 = some hashId) (e0 : leNat bytes 40 8 = some fp.val)
    (e1 : leNat bytes 48 8 = some source.1.val) (e2 : leNat bytes 56 8 = some source.2.val)
    (e3 : leNat bytes 64 8 = some count.val) (e4 : leNat bytes 72 8 = some 20)
    (e5 : leNat bytes 80 8 = some bytes.size)
    (hentries : readEntries f bytes 20 0 728 88 =
      .ok ((streamDir count.val secs).counts, (streamDir count.val secs).offsets, natOff secs 20))
    (hld : loadDirectory f bytes = .ok d) : d = streamDir count.val secs := by
  simp only [loadDirectory, readBytes, readWord, r1, r2, r3, e0, e1, e2, e3, e4, e5, except_ok_bind, except_error_bind,
    show (0 + 8 : Nat) = 8 from rfl, show (8 + 8 : Nat) = 16 from rfl,
    show (16 + 24 : Nat) = 40 from rfl, show (40 + 8 : Nat) = 48 from rfl,
    show (48 + 8 : Nat) = 56 from rfl, show (56 + 8 : Nat) = 64 from rfl,
    show (64 + 8 : Nat) = 72 from rfl, show (72 + 8 : Nat) = 80 from rfl,
    show (80 + 8 : Nat) = 88 from rfl, show sectionCount = 20 from rfl,
    show headerLen = 728 from rfl, hentries, ne_self_iff_false, ↓reduceIte] at hld
  repeat' (split at hld; · cases hld)
  exact (Except.ok.inj hld).symm

/-- Any successful `loadDirectory` on a written `streamOf` returns `streamDir count.val secs`,
without assuming `DirChecks` up front. -/
theorem loadDirectory_stream_eq (f : ImageFormat) (fp : U64) (source : U64 × U64)
    (count : Usize) (secs : List (List U8)) (d : Directory)
    (h20 : secs.length = 20) (hint : ∀ i (h : i < 20), secs[i].length % widths.getD i 0 = 0)
    (hsz : (streamOf fp source (u64of count.val) secs).length ≤ Isize.max.toNat)
    (hfis : f.isizeMax = Isize.max.toNat) (hfus : f.usizeMax = Usize.max)
    (hld : loadDirectory f (bytesOfL (streamOf fp source (u64of count.val) secs)) = .ok d) :
    d = streamDir count.val secs := by
  set c64 := u64of count.val
  set S := streamOf fp source c64 secs with hSdef
  set six : List U64 := [fp, source.1, source.2, c64, u64of 20, (secLens secs).foldl alignStep (u64of 728)]
  set dir := dirWords (secLens secs) 0 (u64of 728)
  set body := writerBody secs List.nil
  have hiu : Isize.max.toNat ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  have hmax : S.length ≤ Usize.max := Nat.le_trans hsz hiu
  have hlen := streamOf_length fp source c64 secs h20
  have hb : natOff secs 20 < 2 ^ 64 := by rw [← hlen]; exact Nat.lt_of_le_of_lt hmax usize_max_lt
  have hS : S = Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
      Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body) := by
    simp [hSdef, streamOf, headerBytes, List.append_assoc, six, dir, body]
  have hM : (Kernel.flat.MAGIC.val).length = 8 := Kernel.flat.MAGIC.property
  have hV : (core.num.U64.to_le_bytes Kernel.flat.VERSION).val.length = 8 :=
    (core.num.U64.to_le_bytes _).property
  have hH : (Kernel.flat.HASH.val).length = 24 := Kernel.flat.HASH.property
  have r1 : bytesAt (bytesOfL S) 0 8 = some magic := by
    have := bytes_in List.nil Kernel.flat.MAGIC.val
      ((core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
        Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body))
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.nil_append, List.length_nil, hM, List.append_assoc] at this
    rw [hS]; simpa [List.append_assoc, magic_eq] using this
  have r2 : leNat (bytesOfL S) 8 8 = some version := by
    have := word_at Kernel.flat.MAGIC.val
      (Kernel.flat.HASH.val ++ leBytes64 six ++ (leBytes64 dir ++ body)) Kernel.flat.VERSION
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    rw [hM, version_val] at this
    rw [hS]; simpa [List.append_assoc] using this
  have r3 : bytesAt (bytesOfL S) 16 24 = some hashId := by
    have := bytes_in (Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val)
      Kernel.flat.HASH.val (leBytes64 six ++ (leBytes64 dir ++ body))
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.length_append, hM, hV, hH] at this
    rw [hS]; simpa [List.append_assoc, hash_eq] using this
  have rw6 : ∀ j (hj : j < 6),
      leNat (bytesOfL S) (40 + 8 * j) 8 = some (six[j]'(by simp [six]; omega)).val := by
    intro j hj
    have := word_in
      (Kernel.flat.MAGIC.val ++ (core.num.U64.to_le_bytes Kernel.flat.VERSION).val ++
        Kernel.flat.HASH.val)
      (leBytes64 dir ++ body) six j (by simp [six]; omega)
      (by rw [hS] at hmax; simpa [List.append_assoc] using hmax)
    simp only [List.length_append, hM, hV, hH] at this
    rw [hS]; simpa [List.append_assoc] using this
  have e0 := rw6 0 (by decide)
  have e1 := rw6 1 (by decide)
  have e2 := rw6 2 (by decide)
  have e3 := rw6 3 (by decide)
  have e4 := rw6 4 (by decide)
  have e5 := rw6 5 (by decide)
  have hszf : (streamOf fp source c64 secs).length ≤ f.isizeMax := by rw [hfis]; exact hsz
  have hiuf : f.isizeMax ≤ f.usizeMax := by rw [hfis, hfus]; exact hiu
  have hiuu : f.isizeMax ≤ Usize.max := by rw [hfis]; exact hiu
  have hentries := readEntries_stream f fp source c64 secs h20 hint hszf hiuu hiuf 20 0 rfl
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, natOff_zero] at hentries
  have v5 : ((secLens secs).foldl alignStep (u64of 728)).val = natOff secs 20 := by
    have := offAt_val secs h20 hb 20 (Nat.le_refl _)
    simp only [offAt, List.take_of_length_le (show (secLens secs).length ≤ 20 by simp [secLens, h20])] at this
    exact this
  have vc : c64.val = count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le count.hBounds (Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
  have v20 : (u64of 20).val = 20 := by rw [u64of_val]; rfl
  simp only [six, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4 e5
  rw [v5] at e5; rw [vc] at e3; rw [v20] at e4
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1 e2 e3 e4 e5
  have hsz' : (bytesOfL S).size = natOff secs 20 := by rw [bytesOfL_size]; exact hlen
  rw [← hsz'] at e5
  exact loadDirectory_of_reads f (bytesOfL S) fp source count secs d r1 r2 r3 e0 e1 e2 e3 e4 e5 hentries hld

/-- Reading one `u64` word from a `leBytes64`-encoded section of `streamOf` (mirror of `u32At_sec`). -/
theorem u64At_sec {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}
    {id : Nat} {ws : List U64} {j : Nat}
    (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    (h1 : 1 ≤ id) (hid : id ≤ 20) (hs : secs.getD (id - 1) List.nil = leBytes64 ws)
    (hdiv : (leBytes64 ws).length % widths.getD (id - 1) 0 = 0)
    (hj : j < ws.length) :
    u64At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id j =
      some (ws[j]'hj).val := by
  unfold u64At wordAt
  obtain ⟨A, B, hsp, hA⟩ := stream_split fp source c secs h20 (id - 1) (by omega)
  have hlo : (streamDir c.val secs).lo id = natOff secs (id - 1) := streamDir_lo c.val secs id h1 hid
  have hhi : (streamDir c.val secs).hi id = natOff secs (id - 1) + (leBytes64 ws).length := by
    rw [streamDir_hi c.val secs id h1 hid (hs ▸ hdiv), hs]
  have hlen : (leBytes64 ws).length = 8 * ws.length := leBytes64_length ws
  have hle : (streamDir c.val secs).lo id + 8 * (j + 1) ≤ (streamDir c.val secs).hi id := by
    rw [hlo, hhi, hlen]; omega
  rw [ite_eq_left hle, hlo]
  have hsec : secs[id - 1]'(by omega) = leBytes64 ws := by
    have := List.getD_eq_getElem (l := secs) (d := List.nil) (n := id - 1) (by omega)
    rw [← this, hs]
  rw [hsec] at hsp
  have hm' : (A ++ leBytes64 ws ++ B).length ≤ Usize.max := by rw [← hsp]; exact hmax
  have hw := word_in A B ws j hj hm'
  rw [hsp, ← hA]
  simpa [Nat.mul_comm] using hw

/-- Reading the full raw byte list of section `id` from `streamOf` + `streamDir`. -/
theorem sectionBytes_sec {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}
    {id : Nat}
    (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    (h1 : 1 ≤ id) (hid : id ≤ 20)
    (hdiv : (secs.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0) :
    sectionBytes (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id =
      some (bytesN (secs.getD (id - 1) List.nil)) := by
  unfold sectionBytes
  have hlo : (streamDir c.val secs).lo id = natOff secs (id - 1) := streamDir_lo c.val secs id h1 hid
  have hhi : (streamDir c.val secs).hi id = natOff secs (id - 1) + (secs.getD (id - 1) List.nil).length :=
    streamDir_hi c.val secs id h1 hid hdiv
  have hsub : (streamDir c.val secs).hi id - (streamDir c.val secs).lo id =
      (secs.getD (id - 1) List.nil).length := by omega
  rw [hsub]
  have hba := bytesAt_sec h20 hmax (id := id) (by omega) (X := secs.getD (id - 1) List.nil) rfl
    (o := 0) (n := (secs.getD (id - 1) List.nil).length) (by simp)
  rw [hlo]
  have hu : u8s (secs.getD (id - 1) List.nil) = bytesN (secs.getD (id - 1) List.nil) := rfl
  rw [← hu]
  simpa [Nat.add_zero, List.drop_zero, List.take_length] using hba

/-- `bytesN` is `u8ListToUInt8`. -/
theorem bytesN_eq_u8ListToUInt8 (l : List U8) : bytesN l = u8ListToUInt8 l := rfl

/-- `keyView` is injective: distinct `NameKey`s have distinct views (valid UTF-8 bytes are uniquely
determined by their decoded `String`). -/
private theorem fromUTF8?_inj {b₁ b₂ : ByteArray} {s : String}
    (h₁ : String.fromUTF8? b₁ = some s) (h₂ : String.fromUTF8? b₂ = some s) : b₁ = b₂ := by
  unfold String.fromUTF8? at h₁ h₂
  split at h₁ <;> [skip; cases h₁]
  split at h₂ <;> [skip; cases h₂]
  have hs := Option.some.inj (h₁.trans h₂.symm)
  exact congrArg String.toByteArray hs

theorem keyView_injective {k₁ k₂ : env.NameKey} {kv : KeyView Nat}
    (h₁ : keyView k₁ = some kv) (h₂ : keyView k₂ = some kv) : k₁ = k₂ := by
  cases k₁ <;> cases k₂ <;> simp only [keyView, Option.map_eq_some_iff] at h₁ h₂
  · rfl
  · obtain ⟨_, _, heq⟩ := h₂; cases Option.some.inj h₁; cases heq
  · cases Option.some.inj (h₁.trans h₂.symm)
  · obtain ⟨_, _, heq⟩ := h₁; cases Option.some.inj h₂; cases heq
  · rename_i p₁ s₁ p₂ s₂
    obtain ⟨t₁, ht₁, heq₁⟩ := h₁
    obtain ⟨t₂, ht₂, heq₂⟩ := h₂
    have heq : KeyView.str p₁.val t₁ = KeyView.str p₂.val t₂ := heq₁.trans heq₂.symm
    have hpv : p₁.val = p₂.val := by injection heq
    have htv : t₁ = t₂ := by injection heq
    subst htv
    have hp : p₁ = p₂ := UScalar.eq_of_val_eq hpv
    have hbs : (⟨(s₁.val.map (·.val.toUInt8)).toArray⟩ : ByteArray) =
        ⟨(s₂.val.map (·.val.toUInt8)).toArray⟩ := fromUTF8?_inj ht₁ ht₂
    have hlst : s₁.val.map (·.val.toUInt8) = s₂.val.map (·.val.toUInt8) :=
      Array.toList_inj.mpr (congrArg ByteArray.data hbs)
    have hval : s₁.val = s₂.val := by
      have hlen : s₁.val.length = s₂.val.length := by
        have := congrArg List.length hlst; simpa using this
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hbi := congrArg (fun l => l[i]?) hlst
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] at hbi
      have hnat := congrArg UInt8.toNat hbi
      have hb₁ : (s₁.val[i]'hi₁).val < 256 := (s₁.val[i]'hi₁).hBounds
      have hb₂ : (s₂.val[i]'hi₂).val < 256 := (s₂.val[i]'hi₂).hBounds
      have hv : (s₁.val[i]'hi₁).val = (s₂.val[i]'hi₂).val := by
        simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] using hnat
      exact UScalar.eq_of_val_eq hv
    have hs : s₁ = s₂ := (Slice.eq_iff s₁ s₂).mpr hval
    rw [hp, hs]
  · obtain ⟨_, _, heq₁⟩ := h₁; cases Option.some.inj h₂; cases heq₁
  · cases Option.some.inj (h₁.trans h₂.symm)
  · obtain ⟨_, _, heq₂⟩ := h₂; cases Option.some.inj h₁; cases heq₂
  · rename_i p₁ n₁ p₂ n₂
    have heq := Option.some.inj (h₁.trans h₂.symm)
    have hpv : p₁.val = p₂.val := by injection heq
    have hnv : n₁.val = n₂.val := by injection heq
    have hp : p₁ = p₂ := UScalar.eq_of_val_eq hpv
    have hn : n₁ = n₂ := by
      cases n₁; cases n₂; simp only [_root_.num_bigint.biguint.BigUint.mk.injEq]; exact hnv
    rw [hp, hn]

/-- Linear-probing slot invariant produced by `storage.table hashes`:
1. non-empty table;
2. every nonzero slot `e` has `0 < e % 2^32`, `id = e % 2^32 - 1 < hashes.length`, and high word
   `e / 2^32 = hashes[id]`;
3. distinct nonzero slots hold distinct `id`s;
4. every `id < hashes.length` appears at some offset `k < tbl.length` from `slot hashes[id] tbl.length`
   with no zero slot earlier on that probe chain;
5. equal-hash entries appear in insertion order along their shared probe chain (`i < j → k_i < k_j`),
   so `probe` returns `firstIndex` even when keys repeat (as `LEVELS` and display strings may). -/
structure TableSlotsOK (tbl : List Nat) (hashes : List Nat) : Prop where
  pos : 0 < tbl.length
  entries : ∀ s (hs : s < tbl.length), tbl[s] ≠ 0 →
    0 < tbl[s] % 2 ^ 32 ∧
    ∃ hlt : tbl[s] % 2 ^ 32 - 1 < hashes.length,
      tbl[s] / 2 ^ 32 = hashes[tbl[s] % 2 ^ 32 - 1]'hlt
  unique : ∀ s₁ s₂ (h₁ : s₁ < tbl.length) (h₂ : s₂ < tbl.length),
    tbl[s₁] ≠ 0 → tbl[s₂] ≠ 0 → tbl[s₁] % 2 ^ 32 = tbl[s₂] % 2 ^ 32 → s₁ = s₂
  reachable : ∀ i (hi : i < hashes.length),
    ∃ k < tbl.length,
      let s := (slot (hashes[i]'hi) tbl.length + k) % tbl.length
      have hs : s < tbl.length := Nat.mod_lt _ pos
      tbl[s] ≠ 0 ∧ tbl[s] % 2 ^ 32 = i + 1 ∧
      ∀ j < k, tbl[(slot (hashes[i]'hi) tbl.length + j) % tbl.length]'(Nat.mod_lt _ pos) ≠ 0
  ordered : ∀ i j (hi : i < hashes.length) (hj : j < hashes.length),
    i < j → hashes[i]'hi = hashes[j]'hj →
    ∀ k₁ k₂, k₁ < tbl.length → k₂ < tbl.length →
      tbl[(slot (hashes[i]'hi) tbl.length + k₁) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = i + 1 →
      tbl[(slot (hashes[i]'hi) tbl.length + k₂) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = j + 1 →
      k₁ < k₂

/-- `TableSlotsOK` immediately implies `BaseHashTableOK` when the image's table section reads `tbl`
and `hashes` are `hashFn` of `keys`. -/
theorem baseHashTableOK_of_slots {K : Type} {b : ByteArray} {d : Directory} {tableSec : Nat}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hhlen : hashes.length = keys.size)
    (hhash : ∀ i (hi : i < keys.size), hashes[i]'(by omega) = hashFn keys[i]) :
    BaseHashTableOK b d tableSec keys hashFn := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hs' : s < tbl.length := by omega
    refine ⟨tbl[s], hread s hs', fun hne => ?_⟩
    obtain ⟨hpos, hlt, hdiv⟩ := ht.entries s hs' hne
    have hlt' : tbl[s] % 2 ^ 32 - 1 < keys.size := by omega
    exact ⟨hpos, hlt', hdiv.trans (hhash _ hlt')⟩
  · intro s₁ s₂ e₁ e₂ hs₁ hs₂ hr₁ hr₂ hne₁ hne₂ hmod
    have hs₁' : s₁ < tbl.length := by omega
    have hs₂' : s₂ < tbl.length := by omega
    rw [hread s₁ hs₁'] at hr₁; cases Option.some.inj hr₁
    rw [hread s₂ hs₂'] at hr₂; cases Option.some.inj hr₂
    exact ht.unique s₁ s₂ hs₁' hs₂' hne₁ hne₂ hmod
  · intro id hid
    obtain ⟨k, hk, hne, hmod, _⟩ := ht.reachable id (by omega)
    have hs : (slot (hashes[id]'(by omega)) tbl.length + k) % tbl.length < tbl.length :=
      Nat.mod_lt _ ht.pos
    exact ⟨_, by omega, _, hread _ hs, hne, hmod⟩

private theorem probe_step_eval {K : Type} [DecidableEq K]
    {pageLen : Nat} {b : ByteArray} {d : Directory} {tableSec : Nat} {entry : Nat → Option K}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hentry : ∀ i (hi : i < keys.size), entry i = some keys[i])
    (hhlen : hashes.length = keys.size)
    (key : K) :
    ∀ (rem start : Nat), start < tbl.length → rem ≤ tbl.length →
      (∀ (j : Nat) (hj : j < rem)
        (hne : tbl[(start + j) % tbl.length]'(Nat.mod_lt _ ht.pos) ≠ 0),
        tbl[(start + j) % tbl.length]'(Nat.mod_lt _ ht.pos) / 2 ^ 32 = hashFn key →
        keys[tbl[(start + j) % tbl.length]'(Nat.mod_lt _ ht.pos) % 2 ^ 32 - 1]'(by
          have := (ht.entries _ (Nat.mod_lt _ ht.pos) hne).2.1; omega) ≠ key) →
      probe pageLen b d tableSec entry keys.size (hashFn key) (· = key) rem start = .absent := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; rfl
  | succ rem ih =>
    intro start hstart hrem hno
    unfold probe
    rw [hread start hstart]
    by_cases hz : tbl[start] = 0
    · simp [hz]
    · dsimp only
      by_cases hheq : tbl[start] / 2 ^ 32 = hashFn key
      · obtain ⟨hpos, hlt, _⟩ := ht.entries start hstart hz
        have hlt' : tbl[start] % 2 ^ 32 - 1 < keys.size := by omega
        have hpg : pageGet pageLen entry keys.size (tbl[start] % 2 ^ 32 - 1) = some keys[tbl[start] % 2 ^ 32 - 1] := by
          rw [pageGet_of_all hlt' (fun j hj => by rw [hentry j hj]; rfl)]
          exact hentry _ hlt'
        have hneq : keys[tbl[start] % 2 ^ 32 - 1] ≠ key := by
          have := hno 0 (Nat.zero_lt_succ rem)
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hstart] at this
          exact this hz hheq
        simp only [hheq, ↓reduceIte, Nat.ne_of_gt hpos, hpg, decide_eq_false_iff_not.mpr hneq,
          Bool.false_eq_true, hlen]
        apply ih ((start + 1) % tbl.length) (Nat.mod_lt _ ht.pos) (by omega)
        intro j hj
        have hmod : ((start + 1) % tbl.length + j) % tbl.length = (start + (j + 1)) % tbl.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 j]
        have := hno (j + 1) (by omega)
        simpa only [hmod] using this
      · simp only [hheq, ↓reduceIte, hlen]
        apply ih ((start + 1) % tbl.length) (Nat.mod_lt _ ht.pos) (by omega)
        intro j hj
        have hmod : ((start + 1) % tbl.length + j) % tbl.length = (start + (j + 1)) % tbl.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 j]
        have := hno (j + 1) (by omega)
        simpa only [hmod] using this

private theorem probe_step_hit {K : Type} [DecidableEq K]
    {pageLen : Nat} {b : ByteArray} {d : Directory} {tableSec : Nat} {entry : Nat → Option K}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hentry : ∀ i (hi : i < keys.size), entry i = some keys[i])
    (hhlen : hashes.length = keys.size)
    (hhash : ∀ i (hi : i < keys.size), hashes[i]'(by omega) = hashFn keys[i])
    (key : K) (target : Nat) (htarg : target < keys.size) (hkey : keys[target] = key) :
    ∀ (k rem start : Nat), start < tbl.length → k < rem →
      (let s := (start + k) % tbl.length
       have hs : s < tbl.length := Nat.mod_lt _ ht.pos
       tbl[s] ≠ 0 ∧ tbl[s] % 2 ^ 32 = target + 1) →
      (∀ j < k,
        let s := (start + j) % tbl.length
        have hs : s < tbl.length := Nat.mod_lt _ ht.pos
        ∃ hne : tbl[s] ≠ 0,
        (tbl[s] / 2 ^ 32 = hashFn key →
          keys[tbl[s] % 2 ^ 32 - 1]'(by
            have := (ht.entries s hs hne).2.1; omega) ≠ key)) →
      probe pageLen b d tableSec entry keys.size (hashFn key) (· = key) rem start = .present target := by
  intro k
  induction k with
  | zero =>
    intro rem start hstart hkr hhit _
    cases rem with
    | zero => omega
    | succ rem =>
      unfold probe
      rw [hread start hstart]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hstart] at hhit
      obtain ⟨hne, hmod⟩ := hhit
      obtain ⟨hpos, hlt, hdiv⟩ := ht.entries start hstart hne
      have hid : tbl[start] % 2 ^ 32 - 1 = target := by omega
      have hheq : tbl[start] / 2 ^ 32 = hashFn key := by
        rw [hdiv, hhash _ (by omega)]; simp only [hid, hkey]
      have hpg : pageGet pageLen entry keys.size (tbl[start] % 2 ^ 32 - 1) = some key := by
        rw [hid, pageGet_of_all htarg (fun j hj => by rw [hentry j hj]; rfl), hentry target htarg, hkey]
      cases he : tbl[start] with
      | zero => exact absurd he hne
      | succ m =>
        rw [he] at hpos hheq hpg hid
        change (if (m + 1) / 2 ^ 32 = hashFn key then if (m + 1) % 2 ^ 32 = 0 then Readback.nonreturn
          else match pageGet pageLen entry keys.size ((m + 1) % 2 ^ 32 - 1) with
            | none => Readback.nonreturn
            | some k => if decide (k = key) = true then Readback.present ((m + 1) % 2 ^ 32 - 1)
              else probe pageLen b d tableSec entry keys.size (hashFn key) (· = key) rem ((start + 1) % d.countOf tableSec)
          else probe pageLen b d tableSec entry keys.size (hashFn key) (· = key) rem ((start + 1) % d.countOf tableSec)) = .present target
        rw [ite_eq_left hheq, ite_eq_right (Nat.ne_of_gt hpos), hpg]
        simp only [decide_true, ↓reduceIte, hid]
  | succ k ih =>
    intro rem start hstart hkr hhit hpre
    cases rem with
    | zero => omega
    | succ rem =>
      unfold probe
      rw [hread start hstart]
      have h0 := hpre 0 (Nat.zero_lt_succ k)
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hstart] at h0
      obtain ⟨hne, hmiss⟩ := h0
      have hstep : ∀ (m : Nat), ((start + 1) % tbl.length + m) % tbl.length = (start + (m + 1)) % tbl.length := by
        intro m; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 m]
      have hih : probe pageLen b d tableSec entry keys.size (hashFn key) (· = key) rem ((start + 1) % tbl.length) =
          .present target := by
        apply ih rem ((start + 1) % tbl.length) (Nat.mod_lt _ ht.pos) (by omega)
        · simpa only [hstep k] using hhit
        · intro j hj
          have := hpre (j + 1) (by omega)
          simpa only [hstep j] using this
      by_cases hheq : tbl[start] / 2 ^ 32 = hashFn key
      · obtain ⟨hpos, hlt, _⟩ := ht.entries start hstart hne
        have hlt' : tbl[start] % 2 ^ 32 - 1 < keys.size := by omega
        have hpg : pageGet pageLen entry keys.size (tbl[start] % 2 ^ 32 - 1) = some keys[tbl[start] % 2 ^ 32 - 1] := by
          rw [pageGet_of_all hlt' (fun j hj => by rw [hentry j hj]; rfl)]
          exact hentry _ hlt'
        have hneq : keys[tbl[start] % 2 ^ 32 - 1] ≠ key := hmiss hheq
        simp only [hheq, ↓reduceIte, Nat.ne_of_gt hpos, hpg, decide_eq_false_iff_not.mpr hneq,
          Bool.false_eq_true, hlen]
        exact hih
      · simp only [hheq, ↓reduceIte, hlen]
        exact hih

/-- Generic hash-table lookup correctness (covering `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE`,
with or without duplicate keys). -/
theorem hashLookup_of_slots {K : Type} [DecidableEq K]
    {pageLen : Nat} {b : ByteArray} {d : Directory} {tableSec : Nat} {entry : Nat → Option K}
    {keys : Array K} {hashFn : K → Nat} {tbl hashes : List Nat}
    (ht : TableSlotsOK tbl hashes)
    (hlen : d.countOf tableSec = tbl.length)
    (hread : ∀ s (hs : s < tbl.length), u64At b d tableSec s = some tbl[s])
    (hentry : ∀ i (hi : i < keys.size), entry i = some keys[i])
    (hhlen : hashes.length = keys.size)
    (hhash : ∀ i (hi : i < keys.size), hashes[i]'(by omega) = hashFn keys[i])
    (key : K) :
    hashLookup pageLen b d tableSec entry keys.size (hashFn key) (· = key) =
      firstIndex keys (· = key) := by
  unfold hashLookup firstIndex
  rw [hlen]
  have hfind_eq : keys.findIdx? (· = key) = keys.toList.findIdx? (fun x => decide (x = key)) := by
    cases keys; simp
  rw [hfind_eq]
  cases hf : keys.toList.findIdx? (fun x => decide (x = key)) with
  | none =>
    simp only
    apply probe_step_eval ht hlen hread hentry hhlen key tbl.length
      (slot (hashFn key) tbl.length) (Nat.mod_lt _ ht.pos) (Nat.le_refl _)
    intro j _ hne _ heq
    have hs : (slot (hashFn key) tbl.length + j) % tbl.length < tbl.length := Nat.mod_lt _ ht.pos
    have hlt' : tbl[(slot (hashFn key) tbl.length + j) % tbl.length]'hs % 2 ^ 32 - 1 < keys.size := by
      have := (ht.entries _ hs hne).2.1; omega
    have hnone := List.findIdx?_eq_none_iff.mp hf
    have := hnone (keys[tbl[(slot (hashFn key) tbl.length + j) % tbl.length]'hs % 2 ^ 32 - 1]'hlt')
      (Array.mem_toList_iff.mpr (Array.getElem_mem hlt'))
    exact absurd heq (by simpa using this)
  | some target =>
    simp only
    have hf' := List.findIdx?_eq_some_iff_getElem.mp hf
    have htarg : target < keys.size := hf'.1
    have hkey : keys[target] = key := by simpa using hf'.2.1
    have hfirst : ∀ i (hi : i < target), keys[i]'(by omega) ≠ key := by
      intro i hi heq
      have := hf'.2.2 i hi
      simp [heq] at this
    have hht : hashes[target]'(by omega) = hashFn key := by
      rw [hhash target htarg, hkey]
    obtain ⟨k, hk, hne, hmod, hpre⟩ := ht.reachable target (by omega)
    rw [hht] at hne hmod hpre
    apply probe_step_hit ht hlen hread hentry hhlen hhash key target htarg hkey k tbl.length
      (slot (hashFn key) tbl.length) (Nat.mod_lt _ ht.pos) hk ⟨hne, hmod⟩
    intro j hj
    refine ⟨hpre j hj, fun hheq => ?_⟩
    set s := (slot (hashFn key) tbl.length + j) % tbl.length
    have hs : s < tbl.length := Nat.mod_lt _ ht.pos
    obtain ⟨hpos, hlt, hdiv⟩ := ht.entries s hs (hpre j hj)
    set idx := tbl[s] % 2 ^ 32 - 1
    have hidx : idx < keys.size := by omega
    intro hkeq
    by_cases hlt_t : idx < target
    · exact hfirst idx hlt_t hkeq
    · by_cases heq_t : idx = target
      · have hmod_eq : tbl[s] % 2 ^ 32 = tbl[(slot (hashFn key) tbl.length + k) % tbl.length]'(Nat.mod_lt _ ht.pos) % 2 ^ 32 := by
          omega
        have hs_eq := ht.unique s _ hs (Nat.mod_lt _ ht.pos) (hpre j hj) hne hmod_eq
        have hjk : j = k := by
          set base := slot (hashFn key) tbl.length
          have hbase : base < tbl.length := Nat.mod_lt _ ht.pos
          have hmod_eq2 : (base + j) % tbl.length = (base + k) % tbl.length := hs_eq
          have hjlt : j < tbl.length := by omega
          by_cases h1 : base + j < tbl.length <;> by_cases h2 : base + k < tbl.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq2; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod_eq2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq2; omega
        omega
      · have hgt_t : target < idx := by omega
        have hh_eq : hashes[target]'(by omega) = hashes[idx]'(by omega) := by
          rw [hht, hhash idx hidx, hkeq]
        have hlt_k := ht.ordered target idx (by omega) (by omega) hgt_t hh_eq k j hk (by omega)
          (by simpa [hht] using hmod) (by simpa [hht] using (show tbl[s] % 2 ^ 32 = idx + 1 by omega))
        omega

/-! ### 2. Decomposed fresh-branch section writer and decoder specs (mechanical for prover) -/

/-- Fresh `write_packed_nodes`: writes `PACKED_NODES` with 4 words per packed node (matching
`p.to_raw_words`) and returns `(free_names, free_bounds)` encoding canonical free pairs and
saturated free bounds in strictly increasing node-id order. -/
def WritePackedNodesFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W)
    (fnames fbounds : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_packed_nodes wi si x0 input none = Result.ok (.Ok (fnames, fbounds), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ packedWords : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ PACKED_NODES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (PACKED_NODES - 1) = secView d0 c0 (PACKED_NODES - 1) ++ leBytes32 packedWords ∧
        packedWords.length = 4 * arenaLen input.t.scope.packed ∧
        (∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode),
          arenaCell input.t.scope.packed i = some p →
          ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
            (packedWords.drop (4 * i)).take 4 = rw.val) ∧
        (∃ fnPairs : List (Nat × Nat),
          fnames.val.length = 2 * fnPairs.length ∧
          (∀ k (hk : k < fnPairs.length) (h0 : 2 * k < fnames.val.length) (h1 : 2 * k + 1 < fnames.val.length),
            (fnames.val[2 * k]'h0).val = fnPairs[k].1 ∧
            (fnames.val[2 * k + 1]'h1).val = fnPairs[k].2) ∧
          fnPairs.Perm
            ((List.range (arenaLen input.t.scope.packed)).filterMap fun i =>
              match termCell input.t.scope i with
              | some (.Free v) => some (v.val, i)
              | _ => none)) ∧
        (∃ fbPairs : List (Nat × Nat),
          fbounds.val.length = 2 * fbPairs.length ∧
          (∀ k (hk : k < fbPairs.length) (h0 : 2 * k < fbounds.val.length) (h1 : 2 * k + 1 < fbounds.val.length),
            (fbounds.val[2 * k]'h0).val = fbPairs[k].1 ∧
            (fbounds.val[2 * k + 1]'h1).val = fbPairs[k].2) ∧
          freeBoundsOK (arenaLen input.t.scope.packed) fbPairs = true ∧
          ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
            (e f : U32),
            e.val = i →
            arenaCell input.t.scope.packed i = some p →
            ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
            scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
            (i, f.val) ∈ fbPairs)


/-- Fresh `write_extra`: writes `EXTRA` with 2 `u32` words per `extra` arena entry. -/
def WriteExtraFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_extra wi si x0 input none = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ EXTRA - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (EXTRA - 1) = secView d0 c0 (EXTRA - 1) ++ leBytes32 ws ∧
        ws.length = 2 * arenaLen input.t.scope.extra ∧
        ∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
          arenaCell input.t.scope.extra i = some pair →
          (ws.drop (2 * i)).take 2 = pair.val


/-! ### 2a. Shared loop helpers for fresh and extending section writers -/

theorem u32_max_le_usize_max : U32.max ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [U32.max, Usize.max, U32.numBits, Usize.numBits, UScalarTy.numBits, h]

theorem arena_uncached_eq {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T}
    (hu : ArenaUncachedMatches a) {iu : Usize} {er : storage.producer.EntryRef T} {v : T}
    (hlt : iu.val < arenaLen a)
    (hg : storage.producer.Arena.get_uncached Leap.EndStatement.ArenaRecord.record a iu = Result.ok er)
    (hr : storage.producer.EntryRef.as_ref er = Result.ok v) :
    arenaCell a iu.val = some v := by
  obtain ⟨v0, hcell, hunc⟩ := hu iu.val hlt
  obtain ⟨er0, hg0, hr0⟩ := hunc iu rfl
  have her : er0 = er := Result.ok_injective (hg0.symm.trans hg)
  subst her
  have hv : v0 = v := Result.ok_injective (hr0.symm.trans hr)
  subst hv
  exact hcell

theorem range_next_usize {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

theorem writer_u32s_view {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x0 x1 : flat.writer.Writer W}
    {sec : Usize} {words : Slice U32} {d0 : List (List U8)} {c0 : List U8}
    (hx : WriterAt abs x0 d0 c0)
    (h : flat.writer.Writer.u32s wi si x0 sec words = Result.ok (.Ok (), x1)) :
    ∃ d1 c1, WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
      (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
      secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ leBytes32 words.val := by
  obtain ⟨hge, -, hx1⟩ := writer_u32s hs hx h
  refine ⟨_, _, hx1, openAt_length_ge, fun j hj => ?_, ?_⟩
  · rw [secView_put hge, ite_eq_right hj]
  · rw [secView_put hge, ite_eq_left rfl]

theorem writer_u64s_view {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x0 x1 : flat.writer.Writer W}
    {sec : Usize} {words : Slice U64} {d0 : List (List U8)} {c0 : List U8}
    (hx : WriterAt abs x0 d0 c0)
    (h : flat.writer.Writer.u64s wi si x0 sec words = Result.ok (.Ok (), x1)) :
    ∃ d1 c1, WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
      (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
      secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ leBytes64 words.val := by
  obtain ⟨hge, -, hx1⟩ := writer_u64s hs hx h
  refine ⟨_, _, hx1, openAt_length_ge, fun j hj => ?_, ?_⟩
  · rw [secView_put hge, ite_eq_right hj]
  · rw [secView_put hge, ite_eq_left rfl]

theorem leBytes32_append (a b : List U32) : leBytes32 (a ++ b) = leBytes32 a ++ leBytes32 b :=
  List.flatMap_append

theorem leBytes64_append (a b : List U64) : leBytes64 (a ++ b) = leBytes64 a ++ leBytes64 b :=
  List.flatMap_append

theorem write_extra_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (res : flat.writer.Writer W ⊕ (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.extra →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_extra_loop wi si iter x0 input = Result.ok res →
      match res with
      | .inr (r, _) => r ≠ .Ok ()
      | .inl x1 =>
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ EXTRA - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (EXTRA - 1) = secView d0 c0 (EXTRA - 1) ++ leBytes32 ws ∧
            ws.length = 2 * (iter.end.val - iter.start.val) ∧
            ∀ i (pair : Array U32 2#usize), iter.start.val ≤ i → i < iter.end.val →
              arenaCell input.t.scope.extra i = some pair →
              (ws.drop (2 * (i - iter.start.val))).take 2 = pair.val := by
  partial_induct snapshot.encode.write_extra_loop
  intro loop ih iter x0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨pair, hpair, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl x1 =>
        intro d0 c0 hx0
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.EXTRA.val = EXTRA from sec_EXTRA_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hih dmid cmid hxmid
        have hpairCell : arenaCell input.t.scope.extra iter.start.val = some pair := by
          unfold scope_backend.Storage.extra_uncached at hpair
          obtain ⟨er, hg, hr⟩ := bind_eq_ok hpair
          exact arena_uncached_eq hok.extraUncached (by omega) hg hr
        have hpLen : pair.val.length = 2 := pair.property
        refine ⟨d1, c1, pair.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
        · rw [List.length_append, hpLen, hlenRest, hst1, hend1]; omega
        · intro i pair' hge hi hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hpairCell] at hcell
            cases Option.some.inj hcell
            simp [hpLen]
          · have hge' : iter1.start.val ≤ i := by omega
            have hi' : i < iter1.end.val := by rw [hend1]; exact hi
            have hsub : 2 * (i - iter.start.val) = 2 + 2 * (i - iter1.start.val) := by omega
            have hdrop2 : (pair.val ++ wsRest).drop 2 = wsRest := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hpLen, Nat.sub_self, List.nil_append, List.drop_zero]
            rw [hsub, ← List.drop_drop, hdrop2]
            exact hcellRest i pair' hge' hi' hcell
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    intro d0 c0 hx0
    refine ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩
    intro i _ h1 h2; omega

theorem writeExtraFreshSpec : WriteExtraFreshSpec := by
  intro W wi si abs input x0 x1 hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_extra at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.extra :=
    arena_len_of_bounded (Nat.le_trans hok.extraBound u32_max_le_usize_max) hn
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_extra_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl x2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hcell⟩ := hspec d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun i hi pair hc => by simpa using hcell i pair (Nat.zero_le _) (hnVal ▸ hi) hc⟩
/-- Fresh `write_level_args`: writes `LEVEL_ARGS` with 1 `u32` word per `level_args` entry. -/
def WriteLevelArgsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_level_args wi si x0 input none = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ LEVEL_ARGS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (LEVEL_ARGS - 1) = secView d0 c0 (LEVEL_ARGS - 1) ++ leBytes32 ws ∧
        ws.length = arenaLen input.t.scope.level_args ∧
        ∀ i (hi : i < ws.length) (w : U32),
          arenaCell input.t.scope.level_args i = some w →
          ws[i]'hi = w


theorem write_level_args_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (res : flat.writer.Writer W ⊕ (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.level_args →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_level_args_loop wi si iter x0 input = Result.ok res →
      match res with
      | .inr (r, _) => r ≠ .Ok ()
      | .inl x1 =>
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ LEVEL_ARGS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (LEVEL_ARGS - 1) = secView d0 c0 (LEVEL_ARGS - 1) ++ leBytes32 ws ∧
            ws.length = iter.end.val - iter.start.val ∧
            ∀ i (hi : i - iter.start.val < ws.length) (w : U32), iter.start.val ≤ i →
              arenaCell input.t.scope.level_args i = some w →
              ws[i - iter.start.val]'hi = w := by
  partial_induct snapshot.encode.write_level_args_loop
  intro loop ih iter x0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨w, hw, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl x1 =>
        intro d0 c0 hx0
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hih dmid cmid hxmid
        have hwCell : arenaCell input.t.scope.level_args iter.start.val = some w := by
          unfold scope_backend.Storage.level_args_uncached at hw
          obtain ⟨er, hg, hr⟩ := bind_eq_ok hw
          exact arena_uncached_eq hok.levelArgsUncached (by omega) hg hr
        refine ⟨d1, c1, w :: wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, show w :: wsRest = [w] ++ wsRest from rfl, leBytes32_append]
          simp [Array.to_slice, Array.make_val]
        · rw [List.length_cons, hlenRest, hst1, hend1]; omega
        · intro i hi w' hge hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hwCell] at hcell
            cases Option.some.inj hcell
            simp
          · have hsub : i - iter.start.val = (i - iter1.start.val) + 1 := by omega
            have hi' : i - iter1.start.val < wsRest.length := by rw [List.length_cons] at hi; omega
            simp only [hsub, List.getElem_cons_succ]
            exact hcellRest i hi' w' (by omega) hcell
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    intro d0 c0 hx0
    refine ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩
    intro i hi; simp at hi

theorem writeLevelArgsFreshSpec : WriteLevelArgsFreshSpec := by
  intro W wi si abs input x0 x1 hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_level_args at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.level_args :=
    arena_len_of_bounded (Nat.le_trans (by have := hok.levelArgsBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max) hn
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_level_args_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl x2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hcell⟩ := hspec d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun i hi w hc => by simpa using hcell i (by simpa using hi) w (Nat.zero_le _) hc⟩
/-- Fresh `write_wide_masks`: writes `WIDE_MASKS` with 1 `u64` word per `wide_masks` entry. -/
def WriteWideMasksFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_wide_masks wi si x0 input none = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U64,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ WIDE_MASKS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (WIDE_MASKS - 1) = secView d0 c0 (WIDE_MASKS - 1) ++ leBytes64 ws ∧
        ws.length = arenaLen input.t.scope.wide_masks ∧
        ∀ i (hi : i < ws.length) (w : U64),
          arenaCell input.t.scope.wide_masks i = some w →
          ws[i]'hi = w


theorem write_wide_masks_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (res : flat.writer.Writer W ⊕ (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.wide_masks →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_wide_masks_loop wi si iter x0 input = Result.ok res →
      match res with
      | .inr (r, _) => r ≠ .Ok ()
      | .inl x1 =>
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U64,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ WIDE_MASKS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (WIDE_MASKS - 1) = secView d0 c0 (WIDE_MASKS - 1) ++ leBytes64 ws ∧
            ws.length = iter.end.val - iter.start.val ∧
            ∀ i (hi : i - iter.start.val < ws.length) (w : U64), iter.start.val ≤ i →
              arenaCell input.t.scope.wide_masks i = some w →
              ws[i - iter.start.val]'hi = w := by
  partial_induct snapshot.encode.write_wide_masks_loop
  intro loop ih iter x0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨w, hw, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl x1 =>
        intro d0 c0 hx0
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u64s_view hs hx0 hput
        rw [show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hih dmid cmid hxmid
        have hwCell : arenaCell input.t.scope.wide_masks iter.start.val = some w := by
          unfold scope_backend.Storage.wide_masks_uncached at hw
          obtain ⟨er, hg, hr⟩ := bind_eq_ok hw
          exact arena_uncached_eq hok.wideMasksUncached (by omega) hg hr
        refine ⟨d1, c1, w :: wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, show w :: wsRest = [w] ++ wsRest from rfl, leBytes64_append]
          simp [Array.to_slice, Array.make_val]
        · rw [List.length_cons, hlenRest, hst1, hend1]; omega
        · intro i hi w' hge hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hwCell] at hcell
            cases Option.some.inj hcell
            simp
          · have hsub : i - iter.start.val = (i - iter1.start.val) + 1 := by omega
            have hi' : i - iter1.start.val < wsRest.length := by rw [List.length_cons] at hi; omega
            simp only [hsub, List.getElem_cons_succ]
            exact hcellRest i hi' w' (by omega) hcell
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    intro d0 c0 hx0
    refine ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes64], by simp; omega, ?_⟩
    intro i hi; simp at hi

theorem writeWideMasksFreshSpec : WriteWideMasksFreshSpec := by
  intro W wi si abs input x0 x1 hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_wide_masks at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.wide_masks :=
    arena_len_of_bounded (Nat.le_trans (by have := hok.wideMasksBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max) hn
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_wide_masks_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl x2 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hcell⟩ := hspec d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun i hi w hc => by simpa using hcell i (by simpa using hi) w (Nat.zero_le _) hc⟩
/-- Fresh `write_nats`: writes `NATS` (3 `u32` words per entry) and extends `pool` so every
written record decodes back to `arenaCell input.t.scope.nats i` under any image containing `pool`. -/
def WriteNatsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W) (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_nats wi si x0 input none p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ NATS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (NATS - 1) = secView d0 c0 (NATS - 1) ++ leBytes32 ws ∧
        ws.length = 3 * arenaLen input.t.scope.nats ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NATS = arenaLen input.t.scope.nats →
          (∀ i (_ : i < arenaLen input.t.scope.nats),
            record b dir NATS 3 i = some (wordsN ((ws.drop (3 * i)).take 3))) →
          ∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
            arenaCell input.t.scope.nats i = some n →
            decodeNat b dir i = some n.val


theorem natOfBytesLE_littleEndianBytes (n : Nat) :
    natOfBytesLE (bytesN (_root_.num_bigint.biguint.BigUint.littleEndianBytes n)) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold _root_.num_bigint.biguint.BigUint.littleEndianBytes
    split
    · rename_i hlt
      simp only [bytesN, List.map_cons, List.map_nil, natOfBytesLE, Nat.mul_zero, Nat.add_zero]
      change (UInt8.ofNat (n % 256)).toNat = n
      rw [UInt8.toNat_ofNat', Nat.mod_mod]
      exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have hdiv : n / 256 < n := Nat.div_lt_self (by omega) (by decide)
      simp only [bytesN, List.map_cons, natOfBytesLE]
      rw [show (List.map (fun b : U8 => UInt8.ofNat b.val)
          (_root_.num_bigint.biguint.BigUint.littleEndianBytes (n / 256))) =
          bytesN (_root_.num_bigint.biguint.BigUint.littleEndianBytes (n / 256)) from rfl,
        ih (n / 256) hdiv]
      change (UInt8.ofNat (n % 256)).toNat + 256 * (n / 256) = n
      rw [UInt8.toNat_ofNat', Nat.mod_mod]
      omega

private theorem decodeNat_of_rec {b : ByteArray} {dir : Directory} {i lo hi len : Nat} {bs : List UInt8}
    (hrec : record b dir NATS 3 i = some [lo, hi, len])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeNat b dir i = some (natOfBytesLE bs) := by
  unfold decodeNat
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [lo, hi, len] 0 = some lo := rfl
  have h1 : idx [lo, hi, len] 1 = some hi := rfl
  have h2 : idx [lo, hi, len] 2 = some len := rfl
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, hpb, Option.bind_some]
  rfl

private theorem decodeStr_of_rec {b : ByteArray} {dir : Directory} {i lo hi len : Nat} {bs : List UInt8}
    (hrec : record b dir STRS 3 i = some [lo, hi, len])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeStr b dir i = utf8 bs := by
  unfold decodeStr
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [lo, hi, len] 0 = some lo := rfl
  have h1 : idx [lo, hi, len] 1 = some hi := rfl
  have h2 : idx [lo, hi, len] 2 = some len := rfl
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, hpb, Option.bind_some]

theorem write_nats_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (p0 : snapshot.encode.Pools)
      (res : (flat.writer.Writer W × snapshot.encode.Pools) ⊕
        (core.result.Result Unit core.io.error.Error × flat.writer.Writer W × snapshot.encode.Pools)),
      iter.end.val = arenaLen input.t.scope.nats →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_nats_loop wi si iter x0 input p0 = Result.ok res →
      match res with
      | .inr (r, _, _) => r ≠ .Ok ()
      | .inl (x1, p1) =>
        PoolExt p0 p1 ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ NATS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (NATS - 1) = secView d0 c0 (NATS - 1) ++ leBytes32 ws ∧
            ws.length = 3 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
              PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir NATS 3 i = some (wordsN ((ws.drop (3 * (i - iter.start.val))).take 3))) →
              ∀ i (nv : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
                iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.t.scope.nats i = some nv →
                decodeNat b dir i = some nv.val := by
  partial_induct snapshot.encode.write_nats_loop
  intro loop ih iter x0 p0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨natRef, hnatRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨a, ha, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨v, hv, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨recArr, pmid⟩, hpool, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid pmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl pair =>
        rcases pair with ⟨x1, p1⟩
        obtain ⟨loW, hiW, nlen, hrecVal, hoff, hnlen, hwb, hbb, hwd, hby⟩ := pools_bytes hpool
        have hpExt1 : PoolExt p0 pmid := ⟨hwb, hbb, by rw [hwd], by rw [hby]; exact List.prefix_append _ _⟩
        obtain ⟨hpExt2, hrest⟩ := hih
        have haCell : arenaCell input.t.scope.nats iter.start.val = some a := by
          unfold scope_backend.Storage.nat_uncached at hnatRef
          exact arena_uncached_eq hok.natsUncached (by omega) hnatRef ha
        have hvBytes : v.val = _root_.num_bigint.biguint.BigUint.littleEndianBytes a.val := by
          unfold _root_.num_bigint.biguint.BigUint.to_bytes_le at hv
          dsimp only at hv
          split at hv
          · cases Result.ok_injective hv
            exact Slice.from_val _ _
          · exact (fail_not_ok hv).elim
        have hrecLen : recArr.val.length = 3 := recArr.property
        refine ⟨hpExt1.trans hpExt2, fun d0 c0 hx0 => ?_⟩
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.NATS.val = NATS from sec_NATS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hrest dmid cmid hxmid
        refine ⟨d1, c1, recArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
        · rw [List.length_append, hrecLen, hlenRest, hst1, hend1]; omega
        · intro b dir Wd Bd hpr hpin hrecs i nv hge hi hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [haCell] at hcell
            cases Option.some.inj hcell
            have hrec0 := hrecs iter.start.val (Nat.le_refl _) hlt
            simp only [Nat.sub_self, Nat.mul_zero, List.drop_zero, hrecVal, List.cons_append,
              List.nil_append, List.take_succ_cons, List.take_zero, wordsN, List.map_cons,
              List.map_nil] at hrec0
            have hpinMid : PoolIn Wd Bd pmid := hpin.of_ext hpExt2
            have hpb := PoolIn.bytes hpr hpinMid loW.val hiW.val p0.bytes.val.length nlen.val
              (by rw [hbb, hoff]) (by rw [hby, List.length_append, hnlen])
            have hslice : (pmid.bytes.val.drop p0.bytes.val.length).take nlen.val = v.val := by
              have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
              rw [hby, List.drop_left, hnlen, hdv]
              exact List.take_length
            rw [hslice, hvBytes] at hpb
            rw [decodeNat_of_rec hrec0 hpb, natOfBytesLE_littleEndianBytes]
          · have hge' : iter1.start.val ≤ i := by omega
            have hi' : i < iter1.end.val := by rw [hend1]; exact hi
            refine hdecRest b dir Wd Bd hpr hpin (fun j hj1 hj2 => ?_) i nv hge' hi' hcell
            have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
            have hsub : 3 * (j - iter.start.val) = 3 + 3 * (j - iter1.start.val) := by omega
            have hdrop3 : (recArr.val ++ wsRest).drop 3 = wsRest := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hrecLen, Nat.sub_self, List.nil_append, List.drop_zero]
            rw [hsub, ← List.drop_drop, hdrop3] at hj0
            exact hj0
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨PoolExt.refl _, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ _ _ _ _ i _ h1 h2; omega

theorem writeNatsFreshSpec : WriteNatsFreshSpec := by
  intro W wi si abs input x0 x1 p0 p1 hs hok hcall
  unfold snapshot.encode.write_nats at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.nats :=
    arena_len_of_bounded (Nat.le_trans hok.natsBound u32_max_le_usize_max) hn
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_nats_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 p0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl pair =>
    rcases pair with ⟨x2, p2⟩
    obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨hext, hbody⟩ := hspec
    refine ⟨hext, fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun b dir Wd Bd hpr hpin _ hrecs i hi nv hc =>
        hdec b dir Wd Bd hpr hpin (fun j _ hj => by simpa using hrecs j (hnVal ▸ hj))
          i nv (Nat.zero_le _) (hnVal ▸ hi) hc⟩
/-- Fresh `write_strs`: writes `STRS` (3 `u32` words per entry) and extends `pool` so every
written record decodes back to `arenaCell input.t.scope.strs i` under any image containing `pool`. -/
def WriteStrsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W) (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_strs wi si x0 input none p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ STRS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (STRS - 1) = secView d0 c0 (STRS - 1) ++ leBytes32 ws ∧
        ws.length = 3 * arenaLen input.t.scope.strs ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf STRS = arenaLen input.t.scope.strs →
          (∀ i (_ : i < arenaLen input.t.scope.strs),
            record b dir STRS 3 i = some (wordsN ((ws.drop (3 * i)).take 3))) →
          ∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
            arenaCell input.t.scope.strs i = some s →
            decodeStr b dir i = some s


private theorem byteArray_toList_eq' (bs : ByteArray) : bs.toList = bs.data.toList := by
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

theorem utf8_of_as_bytes {s : String} {bs : Slice U8}
    (h : alloc.string.String.as_bytes s = Result.ok bs) :
    utf8 (bytesN bs.val) = some s := by
  unfold alloc.string.String.as_bytes StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    have hmap : bytesN (s.toByteArray.toList.map (fun b : UInt8 =>
        U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega))) =
        s.toByteArray.toList := by
      simp only [bytesN, List.map_map, Function.comp_def]
      have hid : (fun b : UInt8 => UInt8.ofNat (U8.ofNatCore b.toNat
          (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)).val) = id := by
        funext b
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        simp [UInt8.ofNat, U8.ofNatCore]
      rw [hid, List.map_id]
    unfold utf8
    rw [Slice.from_val, hmap]
    have hb : ByteArray.mk s.toByteArray.toList.toArray = s.toByteArray := by
      rw [byteArray_toList_eq']
    rw [hb]
    unfold String.fromUTF8?
    rw [dite_eq_left s.isValidUTF8]
    rfl
  · exact (fail_not_ok h).elim

theorem write_strs_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (p0 : snapshot.encode.Pools)
      (res : (flat.writer.Writer W × snapshot.encode.Pools) ⊕
        (core.result.Result Unit core.io.error.Error × flat.writer.Writer W × snapshot.encode.Pools)),
      iter.end.val = arenaLen input.t.scope.strs →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_strs_loop wi si iter x0 input p0 = Result.ok res →
      match res with
      | .inr (r, _, _) => r ≠ .Ok ()
      | .inl (x1, p1) =>
        PoolExt p0 p1 ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ STRS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (STRS - 1) = secView d0 c0 (STRS - 1) ++ leBytes32 ws ∧
            ws.length = 3 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
              PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir STRS 3 i = some (wordsN ((ws.drop (3 * (i - iter.start.val))).take 3))) →
              ∀ i (sv : alloc.sync.Arc String),
                iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.t.scope.strs i = some sv →
                decodeStr b dir i = some sv := by
  partial_induct snapshot.encode.write_strs_loop
  intro loop ih iter x0 p0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨strRef, hstrRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨a, ha, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨s1, hs1, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨recArr, pmid⟩, hpool, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro h; cases h
    | Ok _ =>
      have hih := ih iter1 xmid pmid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl pair =>
        rcases pair with ⟨x1, p1⟩
        obtain ⟨loW, hiW, nlen, hrecVal, hoff, hnlen, hwb, hbb, hwd, hby⟩ := pools_bytes hpool
        have hpExt1 : PoolExt p0 pmid := ⟨hwb, hbb, by rw [hwd], by rw [hby]; exact List.prefix_append _ _⟩
        obtain ⟨hpExt2, hrest⟩ := hih
        have haCell : arenaCell input.t.scope.strs iter.start.val = some a := by
          unfold scope_backend.Storage.str_uncached at hstrRef
          exact arena_uncached_eq hok.strsUncached (by omega) hstrRef ha
        have hrecLen : recArr.val.length = 3 := recArr.property
        refine ⟨hpExt1.trans hpExt2, fun d0 c0 hx0 => ?_⟩
        obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
        rw [show flat.STRS.val = STRS from sec_STRS_val] at hother1 hsec1
        obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hrest dmid cmid hxmid
        refine ⟨d1, c1, recArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
          fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
        · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
        · rw [List.length_append, hrecLen, hlenRest, hst1, hend1]; omega
        · intro b dir Wd Bd hpr hpin hrecs i sv hge hi hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [haCell] at hcell
            cases Option.some.inj hcell
            have hrec0 := hrecs iter.start.val (Nat.le_refl _) hlt
            simp only [Nat.sub_self, Nat.mul_zero, List.drop_zero, hrecVal, List.cons_append,
              List.nil_append, List.take_succ_cons, List.take_zero, wordsN, List.map_cons,
              List.map_nil] at hrec0
            have hpinMid : PoolIn Wd Bd pmid := hpin.of_ext hpExt2
            have hpb := PoolIn.bytes hpr hpinMid loW.val hiW.val p0.bytes.val.length nlen.val
              (by rw [hbb, hoff]) (by rw [hby, List.length_append, hnlen])
            have hslice : (pmid.bytes.val.drop p0.bytes.val.length).take nlen.val = s1.val := by
              rw [hby, List.drop_left, hnlen]
              exact List.take_length
            rw [hslice] at hpb
            rw [decodeStr_of_rec hrec0 hpb]
            simpa [alloc.sync.Arc.deref] using utf8_of_as_bytes hs1
          · have hge' : iter1.start.val ≤ i := by omega
            have hi' : i < iter1.end.val := by rw [hend1]; exact hi
            refine hdecRest b dir Wd Bd hpr hpin (fun j hj1 hj2 => ?_) i sv hge' hi' hcell
            have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
            have hsub : 3 * (j - iter.start.val) = 3 + 3 * (j - iter1.start.val) := by omega
            have hdrop3 : (recArr.val ++ wsRest).drop 3 = wsRest := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hrecLen, Nat.sub_self, List.nil_append, List.drop_zero]
            rw [hsub, ← List.drop_drop, hdrop3] at hj0
            exact hj0
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨PoolExt.refl _, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ _ _ _ _ i _ h1 h2; omega

theorem writeStrsFreshSpec : WriteStrsFreshSpec := by
  intro W wi si abs input x0 x1 p0 p1 hs hok hcall
  unfold snapshot.encode.write_strs at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.strs :=
    arena_len_of_bounded (Nat.le_trans hok.strsBound u32_max_le_usize_max) hn
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_strs_loop_spec wi si abs input hs hok ⟨0#usize, n⟩ x0 p0 s1 hnVal (by simp) hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk hspec
  | inl pair =>
    rcases pair with ⟨x2, p2⟩
    obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨hext, hbody⟩ := hspec
    refine ⟨hext, fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [hnVal] using hwl,
      fun b dir Wd Bd hpr hpin _ hrecs i hi sv hc =>
        hdec b dir Wd Bd hpr hpin (fun j _ hj => by simpa using hrecs j (hnVal ▸ hj))
          i sv (Nat.zero_le _) (hnVal ▸ hi) hc⟩
/-- Pure record-level round-trip for `decodeNode` and `decodeMeta` (independent of any writer loop):
when an image's 7 term sections and `FREE_BOUNDS` match `input.t.scope`, every node decodes to
`nodeView (termCell input.t.scope i)` and every metadata record agrees with `MetadataAgrees`. -/
def PackedDecodeRoundTripSpec : Prop :=
  ∀ (input : parse.Input) (b : ByteArray) (dir : Directory)
    (keys : Array (KeyView Nat)) (display : Array String) (levels : Array (LevelView Nat))
    (decls : Array (RowView Nat)) (count : Nat) (reg : Option RegistryProjection)
    (fbPairs : List (Nat × Nat)),
    WriterStoreOK input →
    dir.countOf PACKED_NODES = arenaLen input.t.scope.packed →
    dir.countOf EXTRA = arenaLen input.t.scope.extra →
    dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args →
    dir.countOf WIDE_MASKS = arenaLen input.t.scope.wide_masks →
    dir.countOf NATS = arenaLen input.t.scope.nats →
    dir.countOf STRS = arenaLen input.t.scope.strs →
    (∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
      (rw : Array U32 4#usize),
      arenaCell input.t.scope.packed i = some p →
      scope_backend.PackedNode.to_raw_words p = Result.ok rw →
      record b dir PACKED_NODES 4 i = some (wordsN rw.val)) →
    (∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
      arenaCell input.t.scope.extra i = some pair →
      record b dir EXTRA 2 i = some (wordsN pair.val)) →
    (∀ i (hi : i < arenaLen input.t.scope.level_args) (w : U32),
      arenaCell input.t.scope.level_args i = some w →
      u32At b dir LEVEL_ARGS i = some w.val) →
    (∀ i (hi : i < arenaLen input.t.scope.wide_masks) (w : U64),
      arenaCell input.t.scope.wide_masks i = some w →
      u64At b dir WIDE_MASKS i = some w.val) →
    (∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
      arenaCell input.t.scope.nats i = some n →
      decodeNat b dir i = some n.val) →
    (∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
      arenaCell input.t.scope.strs i = some s →
      decodeStr b dir i = some s) →
    freeBoundPairs b dir = some fbPairs →
    freeBoundsOK (arenaLen input.t.scope.packed) fbPairs = true →
    (∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode) (e f : U32),
      e.val = i →
      arenaCell input.t.scope.packed i = some p →
      ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
      scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
      (i, f.val) ∈ fbPairs) →
    (arenaList input.t.u.levels).map (·.map levelView) = levels.toList.map some →
    ∃ (nodes : Array (NodeView Nat)) (metadata : Array WireMeta),
      decodeAll (decodeNode b dir) (dir.countOf PACKED_NODES) = some nodes ∧
      decodeAll (decodeMeta b dir) (dir.countOf PACKED_NODES) = some metadata ∧
      (termList input.t.scope).map (·.bind nodeView) = nodes.toList.map some ∧
      MetadataAgrees ⟨keys, display, levels, nodes, metadata, decls, count, reg⟩


/-- Fresh `write_levels`: writes `LEVELS` (3 `u32` words per entry) and returns `level_hashes`
matching `levelHash ∘ levelView`, with `decodeLevel` reading back `levelView`. -/
def WriteLevelsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W) (lh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    snapshot.encode.write_levels wi si x0 input none = Result.ok (.Ok lh, x1) →
    lh.val.length = arenaLen input.t.u.levels ∧
    (∀ i (hi : i < lh.val.length) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u →
      (lh.val[i]'hi).val = levelHash (levelView u)) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ LEVELS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (LEVELS - 1) = secView d0 c0 (LEVELS - 1) ++ leBytes32 ws ∧
        ws.length = 3 * arenaLen input.t.u.levels ∧
        ∀ (b : ByteArray) (dir : Directory),
          dir.countOf LEVELS = arenaLen input.t.u.levels →
          (∀ i (_ : i < arenaLen input.t.u.levels),
            record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * i)).take 3))) →
          ∀ i (_ : i < arenaLen input.t.u.levels) (u : level_ast.Univ),
            arenaCell input.t.u.levels i = some u →
            decodeLevel b dir i = some (levelView u)


theorem storage_mix_image_eq (h w : U64) :
    storage.mix h w = Result.ok ⟨(Leap.Image.mix ⟨h.bv⟩ ⟨w.bv⟩).toBitVec⟩ := by
  unfold storage.mix Leap.Image.mix
  simp only [lift, Std.bind_ok]
  rfl

private theorem words_hash_loop_eq :
    ∀ (iter : core.slice.iter.Iter U32) (h : U64) (out : U64),
      storage.words_hash_loop iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ ((iter.slice.val.drop iter.i).map (·.val))).toBitVec := by
  partial_induct storage.words_hash_loop
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout]
    have hdrop : iter.slice.val.drop iter.i = (iter.slice.val[iter.i]'hlt') :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U32, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (by simpa [Slice.len] using hge))]
    rfl

theorem words_hash_image_eq {s : Slice U32} {res : U32}
    (h : storage.words_hash s = Result.ok res) :
    res.val = Leap.Image.wordsHash (s.val.map (·.val)) := by
  unfold storage.words_hash SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hbv := words_hash_loop_eq _ _ _ hloop
  change hw.bv = (Leap.Image.foldMix ⟨(0#u64 : U64).bv⟩ ((s.val.drop 0).map (·.val))).toBitVec at hbv
  rw [List.drop_zero] at hbv
  unfold Leap.Image.wordsHash Leap.Image.high
  have h0 : (⟨(0#u64 : U64).bv⟩ : UInt64) = 0 := rfl
  rw [h0] at hbv
  have hshr : (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar hw 32#i32)).val =
      (hw.bv.ushiftRight 32).toNat := by
    rw [UScalar.cast_val_eq]
    change (hw.bv.ushiftRight (32 % 64)).toNat % 2 ^ 32 = _
    rw [show hw.bv.ushiftRight (32 % 64) = hw.bv >>> 32 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hlt : hw.bv.toNat < 2 ^ 64 := hw.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)
  rw [hshr, hbv]
  rfl

theorem level_stable_hash_eq {u : level_ast.Univ} {res : U32}
    (h : level_ast.Univ.Insts.Leap_kernelStorageStableHash.stable_hash u = Result.ok res) :
    res.val = levelHash (levelView u) := by
  unfold level_ast.Univ.Insts.Leap_kernelStorageStableHash.stable_hash at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  simp only [lift, Std.bind_ok] at h
  rw [words_hash_image_eq h]
  cases u <;> unfold term.level_record at ha <;> cases Result.ok_injective ha <;>
    simp [levelView, levelHash, Array.to_slice, Array.make_val, Array.repeat_val]

theorem decodeLevel_of_level_record {b : ByteArray} {dir : Directory} {i : Nat}
    {u : level_ast.Univ} {a : Array U32 3#usize}
    (ha : term.level_record u = Result.ok a)
    (hrec : record b dir LEVELS 3 i = some (wordsN a.val)) :
    decodeLevel b dir i = some (levelView u) := by
  unfold decodeLevel
  simp only [hrec, bind_pure_comp]
  cases u <;> unfold term.level_record at ha <;> cases Result.ok_injective ha <;>
    simp [levelView, wordsN, idx, Array.make_val, Array.repeat_val]

theorem write_levels_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (lh0 : alloc.vec.Vec U32)
      (res : (flat.writer.Writer W × alloc.vec.Vec U32) ⊕
        (core.result.Result (alloc.vec.Vec U32) core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.u.levels →
      iter.start.val ≤ iter.end.val →
      lh0.val.length = iter.end.val →
      snapshot.encode.write_levels_loop wi si iter x0 input lh0 = Result.ok res →
      match res with
      | .inr (r, _) => ∀ v, r ≠ .Ok v
      | .inl (x1, lh1) =>
        lh1.val.length = iter.end.val ∧
        (∀ i (_hi : i < iter.start.val), ∀ h1 h0, lh1.val[i]'h1 = lh0.val[i]'h0) ∧
        (∀ i (hi : i < lh1.val.length) (u : level_ast.Univ), iter.start.val ≤ i →
          arenaCell input.t.u.levels i = some u →
          (lh1.val[i]'hi).val = levelHash (levelView u)) ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ LEVELS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (LEVELS - 1) = secView d0 c0 (LEVELS - 1) ++ leBytes32 ws ∧
            ws.length = 3 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory),
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * (i - iter.start.val))).take 3))) →
              ∀ i (u : level_ast.Univ), iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.t.u.levels i = some u →
                decodeLevel b dir i = some (levelView u) := by
  partial_induct snapshot.encode.write_levels_loop
  intro loop ih iter x0 lh0 res hend hle hlh0 hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨er, hget, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨lv, hlv, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨recArr, hrecArr, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, Std.bind_ok] at hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro _ h; cases h
    | Ok _ =>
      obtain ⟨hval, hsh, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨⟨_, back⟩, himut, hcall1⟩ := bind_eq_ok hcall1
      have hback : (back hval).val = lh0.val.set iter.start.val hval := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himut
        unfold alloc.vec.Vec.index_mut_usize at himut
        obtain ⟨_, _, himut⟩ := bind_eq_ok himut
        cases Result.ok_injective himut
        exact alloc.vec.Vec.set_val_eq lh0 iter.start hval
      have hmidLen : (back hval).val.length = iter1.end.val := by
        rw [hback, List.length_set, hlh0, hend1]
      have hih := ih iter1 xmid (back hval) res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hmidLen hcall1
      cases res with
      | inr p => exact hih
      | inl pair =>
        rcases pair with ⟨x1, lh1⟩
        obtain ⟨hlh1Len, hpre, hsuf, hbody⟩ := hih
        have hlvCell : arenaCell input.t.u.levels iter.start.val = some lv :=
          arena_uncached_eq hok.levelsUncached (by omega) hget hlv
        have hrecLen : recArr.val.length = 3 := recArr.property
        refine ⟨by rw [hlh1Len, hend1], ?_, ?_, fun d0 c0 hx0 => ?_⟩
        · intro i hi h1 h0
          have hi' : i < iter1.start.val := by omega
          rw [hpre i hi' h1 (by rw [hmidLen, hend1]; omega)]
          simp only [hback, List.getElem_set_ne (by omega : iter.start.val ≠ i)]
        · intro i hi u hge hcell
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hlvCell] at hcell
            cases Option.some.inj hcell
            have h0 := hpre iter.start.val (by omega) hi (by rw [hback, List.length_set, hlh0]; exact hlt)
            rw [h0]
            simp only [hback, List.getElem_set_self]
            exact level_stable_hash_eq hsh
          · exact hsuf i hi u (by omega) hcell
        · obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
          rw [show flat.LEVELS.val = LEVELS from sec_LEVELS_val] at hother1 hsec1
          obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hbody dmid cmid hxmid
          refine ⟨d1, c1, recArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
            fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
          · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice]
          · rw [List.length_append, hrecLen, hlenRest, hst1, hend1]; omega
          · intro b dir hrecs i u hge hi hcell
            by_cases heq : i = iter.start.val
            · subst heq
              rw [hlvCell] at hcell
              cases Option.some.inj hcell
              have hrec0 := hrecs iter.start.val (Nat.le_refl _) hlt
              have htake : ((recArr.val ++ wsRest).drop (3 * (iter.start.val - iter.start.val))).take 3 = recArr.val := by
                rw [Nat.sub_self, Nat.mul_zero, List.drop_zero,
                  List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              rw [htake] at hrec0
              exact decodeLevel_of_level_record hrecArr hrec0
            · have hge' : iter1.start.val ≤ i := by omega
              have hi' : i < iter1.end.val := by rw [hend1]; exact hi
              refine hdecRest b dir (fun j hj1 hj2 => ?_) i u hge' hi' hcell
              have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
              have hsub : 3 * (j - iter.start.val) = 3 + 3 * (j - iter1.start.val) := by omega
              have hdrop3 : (recArr.val ++ wsRest).drop 3 = wsRest := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hrecLen, Nat.sub_self, List.nil_append, List.drop_zero]
              rw [hsub, ← List.drop_drop, hdrop3] at hj0
              exact hj0
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨hlh0, fun _ _ _ _ => rfl, fun i hi _ hge _ => by omega, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ i _ h1 h2; omega

theorem writeLevelsFreshSpec : WriteLevelsFreshSpec := by
  intro W wi si abs input x0 x1 lh hs hok hcall
  unfold snapshot.encode.write_levels at hcall
  obtain ⟨total, htotal, hcall⟩ := bind_eq_ok hcall
  have htotVal : total.val = arenaLen input.t.u.levels := arena_len_of_bounded hok.levelsBound htotal
  dsimp only at hcall
  simp only [Aeneas.Std.bind_assoc, Std.bind_ok] at hcall
  obtain ⟨v0, hv0, hcall⟩ := bind_eq_ok hcall
  have hv0Len : v0.val.length = total.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 total rfl
    rw [hv0, WP.spec_ok] at hsp
    exact hsp.2
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_levels_loop_spec wi si abs input hs hok ⟨0#usize, total⟩ x0 v0 s1
    htotVal (by simp) hv0Len hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk (hspec lh)
  | inl pair =>
    rcases pair with ⟨x2, lh1⟩
    obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
    obtain ⟨hlhLen, -, hsuf, hbody⟩ := hspec
    refine ⟨by rw [hlhLen, htotVal], fun i hi u hc => hsuf i hi u (Nat.zero_le _) hc, fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    exact ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa [htotVal] using hwl,
      fun b dir _ hrecs i hi u hc =>
        hdec b dir (fun j _ hj => by simpa using hrecs j (htotVal ▸ hj))
          i u (Nat.zero_le _) (htotVal ▸ hi) hc⟩
/-- Fresh `write_names`: writes `NAMES` (8 `u32` words per entry), extends `pool`, and returns
`(name_hashes, display_hashes)` matching `keyHash`/`strHash`, with `decodeName`/`decodeDisplay`
reading back `keyView`/`displayView`. -/
def WriteNamesFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (nh dh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_names wi si x0 input none p0 tn = Result.ok (.Ok (nh, dh), x1, p1) →
    PoolExt p0 p1 ∧
    nh.val.length = tn.val ∧ dh.val.length = tn.val ∧
    (∀ i (hi : i < nh.val.length) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv →
      (nh.val[i]'hi).val = keyHash kv) ∧
    (∀ i (hi : i < dh.val.length) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds →
      (dh.val[i]'hi).val = strHash ds) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ NAMES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (NAMES - 1) = secView d0 c0 (NAMES - 1) ++ leBytes32 ws ∧
        ws.length = 8 * tn.val ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NAMES = tn.val →
          (∀ i (_ : i < tn.val),
            record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * i)).take 8))) →
          (∀ i (_ : i < tn.val) (k : env.NameKey) (kv : KeyView Nat),
            arenaCell input.env.name_keys i = some k → keyView k = some kv →
            decodeName b dir i = some kv) ∧
          (∀ i (_ : i < tn.val) (s : alloc.sync.Arc Str) (ds : String),
            arenaCell input.env.names i = some s → displayView s = some ds →
            decodeDisplay b dir i = some ds)


private theorem utf8_to_bytes_map {s : Str} {ds : String} (h : displayView s = some ds) :
    s.val.map (·.val) = ds.toUTF8.toList.map UInt8.toNat := by
  unfold displayView String.fromUTF8? at h
  split at h
  · rename_i hvalid
    cases Option.some.inj h
    have hto : (String.fromUTF8 { data := (s.val.map (fun b => b.val.toUInt8)).toArray } hvalid).toUTF8 =
        { data := (s.val.map (fun b => b.val.toUInt8)).toArray } := rfl
    rw [hto, byteArray_toList_eq']
    change List.map (fun x => ↑x) s.val = List.map (fun x => x.toNat) (List.map (fun b => b.val.toUInt8) s.val)
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    have hlt : b.val < 256 := b.hBounds
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  · cases h

private theorem str_hash_loop_eq :
    ∀ (iter : core.slice.iter.Iter U8) (h out : U64),
      Str.Insts.Leap_kernelStorageStableHash.stable_hash_loop iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ ((iter.slice.val.drop iter.i).map (·.val))).toBitVec := by
  partial_induct Str.Insts.Leap_kernelStorageStableHash.stable_hash_loop
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout]
    have hdrop : iter.slice.val.drop iter.i = (iter.slice.val[iter.i]'hlt') :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U8, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (by simpa [Slice.len] using hge))]
    rfl

private theorem name_key_hash_loop0_eq :
    ∀ (iter : core.slice.iter.Iter U8) (h out : U64),
      env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0 iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ ((iter.slice.val.drop iter.i).map (·.val))).toBitVec := by
  partial_induct env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop0
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout]
    have hdrop : iter.slice.val.drop iter.i = (iter.slice.val[iter.i]'hlt') :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U8, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]
    rfl
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (by simpa [Slice.len] using hge))]
    rfl

private theorem name_key_hash_loop1_eq :
    ∀ (iter : alloc.vec.into_iter.IntoIter U32) (h out : U64),
      env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1 iter h = Result.ok out →
      out.bv = (Leap.Image.foldMix ⟨h.bv⟩ (iter.val.map (·.val))).toBitVec := by
  partial_induct env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash_loop1
  intro loop ih iter h out hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hnext
  split at hnext
  · rename_i hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    rw [hv]; rfl
  · rename_i w tl hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨h1, hm, hcall⟩ := bind_eq_ok hcall
    rw [storage_mix_image_eq] at hm
    have hh1 := Result.ok_injective hm
    subst hh1
    have hout := ih _ _ _ hcall
    rw [hout, alloc.vec.Vec.from_val, hv, List.map_cons]
    unfold Leap.Image.foldMix
    rw [List.foldl_cons]
    have hcast : ∀ x : U32, (⟨(UScalar.cast .U64 x).bv⟩ : UInt64) = UInt64.ofNat x.val := by
      intro x
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 x).val = (UInt64.ofNat x.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]
      simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    rw [hcast]

private theorem biguint_digits_eq_u32Digits (n : Nat) :
    (_root_.num_bigint.biguint.BigUint.digits n).map (·.val) = u32Digits n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold _root_.num_bigint.biguint.BigUint.digits u32Digits
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons]
      congr 1
      exact ih (n / 2 ^ 32) (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide))

private theorem u64_high_val (hw : U64) (u : UInt64) (hbv : hw.bv = u.toBitVec) :
    (UScalar.cast .U32 (UScalar.wrapping_shr_IScalar hw 32#i32)).val = Leap.Image.high u := by
  unfold Leap.Image.high
  rw [UScalar.cast_val_eq]
  change (hw.bv.ushiftRight (32 % 64)).toNat % 2 ^ 32 = _
  rw [show hw.bv.ushiftRight (32 % 64) = hw.bv >>> 32 from rfl, hbv]
  have hlt : (u.toBitVec >>> 32).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := u.toBitVec.isLt
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rfl

theorem arc_str_stable_hash_eq {s : alloc.sync.Arc Str} {ds : String} {res : U32}
    (h : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash s = Result.ok res)
    (hd : displayView s = some ds) :
    res.val = strHash ds := by
  unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash
    Str.Insts.Leap_kernelStorageStableHash.stable_hash at h
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  unfold core.str.Str.as_bytes at hsb
  cases Result.ok_injective hsb
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hbv := str_hash_loop_eq _ _ _ hloop
  simp only [List.drop_zero] at hbv
  have h0 : (⟨(0#u64 : U64).bv⟩ : UInt64) = 0 := rfl
  rw [h0, utf8_to_bytes_map hd] at hbv
  exact u64_high_val hw _ hbv

theorem name_key_stable_hash_eq {k : env.NameKey} {kv : KeyView Nat} {res : U32}
    (h : env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash k = Result.ok res)
    (hk : keyView k = some kv) :
    res.val = keyHash kv := by
  unfold env.NameKey.Insts.Leap_kernelStorageStableHash.stable_hash at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  cases k with
  | Root =>
    simp only [keyView, Option.some.injEq] at hk
    subst hk
    cases Result.ok_injective hs0
    cases Result.ok_injective h
    rfl
  | Str pre s =>
    simp only [keyView, Option.map_eq_some_iff] at hk
    obtain ⟨ds, hds, rfl⟩ := hk
    dsimp only at hs0
    simp only [lift, Std.bind_ok] at hs0
    obtain ⟨h0, hm, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    rw [storage_mix_image_eq] at hm
    have hh0 := Result.ok_injective hm
    subst hh0
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    unfold core.str.Str.as_bytes at hsb
    cases Result.ok_injective hsb
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
    cases Result.ok_injective hit
    obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hbv := name_key_hash_loop0_eq _ _ _ hloop
    simp only [List.drop_zero] at hbv
    have hcast : (⟨(UScalar.cast .U64 pre).bv⟩ : UInt64) = UInt64.ofNat pre.val := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 pre).val = (UInt64.ofNat pre.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]; simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    have h1 : (⟨(1#u64 : U64).bv⟩ : UInt64) = 1 := rfl
    have hbv0 : ∀ y : UInt64, (⟨U64.bv (y.toBitVec#uscalar)⟩ : UInt64) = y := fun _ => rfl
    have hdv : displayView s = some ds := hds
    rw [hbv0, h1, hcast, utf8_to_bytes_map hdv] at hbv
    exact u64_high_val hw _ hbv
  | Num pre n =>
    simp only [keyView, Option.some.injEq] at hk
    subst hk
    simp only [lift, Std.bind_ok] at hs0
    obtain ⟨h0, hm, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    rw [storage_mix_image_eq] at hm
    have hh0 := Result.ok_injective hm
    subst hh0
    dsimp only at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    unfold alloc.vec.IntoIteratorVec.into_iter at hit
    cases Result.ok_injective hit
    obtain ⟨hw, hloop, h⟩ := bind_eq_ok h
    simp only [lift, Std.bind_ok] at h
    cases Result.ok_injective h
    have hbv := name_key_hash_loop1_eq _ _ _ hloop
    have hdig := (_root_.num_bigint.biguint.BigUint.to_u32_digits_value n v hv).1
    have hcast : (⟨(UScalar.cast .U64 pre).bv⟩ : UInt64) = UInt64.ofNat pre.val := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (UScalar.cast .U64 pre).val = (UInt64.ofNat pre.val).toBitVec.toNat
      rw [UScalar.cast_val_eq]; simp [UInt64.ofNat, UScalarTy.U64_numBits_eq]
    have h2 : (⟨(2#u64 : U64).bv⟩ : UInt64) = 2 := rfl
    have hbv0 : ∀ y : UInt64, (⟨U64.bv (y.toBitVec#uscalar)⟩ : UInt64) = y := fun _ => rfl
    rw [hbv0, h2, hcast, hdig, biguint_digits_eq_u32Digits] at hbv
    exact u64_high_val hw _ hbv

private theorem decodeName_of_rec_root {b : ByteArray} {dir : Directory} {i p a b1 c d e f : Nat}
    (hrec : record b dir NAMES 8 i = some [0, p, a, b1, c, d, e, f]) :
    decodeName b dir i = some .root := by
  unfold decodeName
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [0, p, a, b1, c, d, e, f] 0 = some 0 := rfl
  rw [h0, Option.bind_some]
  rfl

private theorem decodeName_of_rec_str {b : ByteArray} {dir : Directory} {i p lo hi len d e f : Nat}
    {bs : List UInt8}
    (hrec : record b dir NAMES 8 i = some [1, p, lo, hi, len, d, e, f])
    (hpb : poolBytes b dir lo hi len = some bs) {ds : String} (hu : utf8 bs = some ds) :
    decodeName b dir i = some (.str p ds) := by
  unfold decodeName
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [1, p, lo, hi, len, d, e, f] 0 = some 1 := rfl
  rw [h0, Option.bind_some]
  change (idx [1, p, lo, hi, len, d, e, f] 1).bind (fun p' =>
    (idx [1, p, lo, hi, len, d, e, f] 2).bind (fun lo' =>
    (idx [1, p, lo, hi, len, d, e, f] 3).bind (fun hi' =>
    (idx [1, p, lo, hi, len, d, e, f] 4).bind (fun len' =>
    (poolBytes b dir lo' hi' len').bind (fun bs' =>
    (utf8 bs').bind (fun s' => some (KeyView.str p' s'))))))) = some (KeyView.str p ds)
  have h1 : idx [1, p, lo, hi, len, d, e, f] 1 = some p := rfl
  have h2 : idx [1, p, lo, hi, len, d, e, f] 2 = some lo := rfl
  have h3 : idx [1, p, lo, hi, len, d, e, f] 3 = some hi := rfl
  have h4 : idx [1, p, lo, hi, len, d, e, f] 4 = some len := rfl
  rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
    hpb, Option.bind_some, hu, Option.bind_some]

private theorem decodeName_of_rec_num {b : ByteArray} {dir : Directory} {i p lo hi len d e f : Nat}
    {bs : List UInt8}
    (hrec : record b dir NAMES 8 i = some [2, p, lo, hi, len, d, e, f])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeName b dir i = some (.num p (natOfBytesLE bs)) := by
  unfold decodeName
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h0 : idx [2, p, lo, hi, len, d, e, f] 0 = some 2 := rfl
  rw [h0, Option.bind_some]
  change (idx [2, p, lo, hi, len, d, e, f] 1).bind (fun p' =>
    (idx [2, p, lo, hi, len, d, e, f] 2).bind (fun lo' =>
    (idx [2, p, lo, hi, len, d, e, f] 3).bind (fun hi' =>
    (idx [2, p, lo, hi, len, d, e, f] 4).bind (fun len' =>
    (poolBytes b dir lo' hi' len').bind (fun bs' =>
    some (KeyView.num p' (natOfBytesLE bs'))))))) = some (KeyView.num p (natOfBytesLE bs))
  have h1 : idx [2, p, lo, hi, len, d, e, f] 1 = some p := rfl
  have h2 : idx [2, p, lo, hi, len, d, e, f] 2 = some lo := rfl
  have h3 : idx [2, p, lo, hi, len, d, e, f] 3 = some hi := rfl
  have h4 : idx [2, p, lo, hi, len, d, e, f] 4 = some len := rfl
  rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
    hpb, Option.bind_some]

private theorem decodeDisplay_of_rec {b : ByteArray} {dir : Directory} {i t p a b1 c lo hi len : Nat}
    {bs : List UInt8}
    (hrec : record b dir NAMES 8 i = some [t, p, a, b1, c, lo, hi, len])
    (hpb : poolBytes b dir lo hi len = some bs) :
    decodeDisplay b dir i = utf8 bs := by
  unfold decodeDisplay
  simp only [Option.bind_eq_bind]
  rw [hrec, Option.bind_some]
  have h5 : idx [t, p, a, b1, c, lo, hi, len] 5 = some lo := rfl
  have h6 : idx [t, p, a, b1, c, lo, hi, len] 6 = some hi := rfl
  have h7 : idx [t, p, a, b1, c, lo, hi, len] 7 = some len := rfl
  rw [h5, Option.bind_some, h6, Option.bind_some, h7, Option.bind_some, hpb, Option.bind_some]

theorem write_names_loop_spec {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W) (p0 : snapshot.encode.Pools)
      (nh0 dh0 : alloc.vec.Vec U32)
      (res : (flat.writer.Writer W × snapshot.encode.Pools × alloc.vec.Vec U32 × alloc.vec.Vec U32) ⊕
        (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer W × snapshot.encode.Pools)),
      iter.end.val = arenaLen input.env.names →
      iter.start.val ≤ iter.end.val →
      nh0.val.length = iter.end.val →
      dh0.val.length = iter.end.val →
      snapshot.encode.write_names_loop wi si iter x0 input p0 nh0 dh0 = Result.ok res →
      match res with
      | .inr (r, _, _) => ∀ v, r ≠ .Ok v
      | .inl (x1, p1, nh1, dh1) =>
        PoolExt p0 p1 ∧
        nh1.val.length = iter.end.val ∧ dh1.val.length = iter.end.val ∧
        (∀ i (_hi : i < iter.start.val), ∀ h1 h0, nh1.val[i]'h1 = nh0.val[i]'h0) ∧
        (∀ i (_hi : i < iter.start.val), ∀ h1 h0, dh1.val[i]'h1 = dh0.val[i]'h0) ∧
        (∀ i (hi : i < nh1.val.length) (k : env.NameKey) (kv : KeyView Nat), iter.start.val ≤ i →
          arenaCell input.env.name_keys i = some k → keyView k = some kv →
          (nh1.val[i]'hi).val = keyHash kv) ∧
        (∀ i (hi : i < dh1.val.length) (s : alloc.sync.Arc Str) (ds : String), iter.start.val ≤ i →
          arenaCell input.env.names i = some s → displayView s = some ds →
          (dh1.val[i]'hi).val = strHash ds) ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ NAMES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (NAMES - 1) = secView d0 c0 (NAMES - 1) ++ leBytes32 ws ∧
            ws.length = 8 * (iter.end.val - iter.start.val) ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
              PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
              (∀ i, iter.start.val ≤ i → i < iter.end.val →
                record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * (i - iter.start.val))).take 8))) →
              (∀ i (k : env.NameKey) (kv : KeyView Nat), iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.env.name_keys i = some k → keyView k = some kv →
                decodeName b dir i = some kv) ∧
              (∀ i (s : alloc.sync.Arc Str) (ds : String), iter.start.val ≤ i → i < iter.end.val →
                arenaCell input.env.names i = some s → displayView s = some ds →
                decodeDisplay b dir i = some ds) := by
  partial_induct snapshot.encode.write_names_loop
  intro loop ih iter x0 p0 nh0 dh0 res hend hle hnh0 hdh0 hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨aKeys, haKeys, hcall1⟩ := bind_eq_ok hcall1
    unfold env.Environment.impl.name_keys at haKeys
    cases Result.ok_injective haKeys
    obtain ⟨keyRef, hkeyRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨aNms, haNms, hcall1⟩ := bind_eq_ok hcall1
    unfold env.Environment.impl.names at haNms
    cases Result.ok_injective haNms
    obtain ⟨dispRef, hdispRef, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨nk, hnk, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨pComp, tag, pre, comp⟩, hcomp, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨dispArc, hdispArc, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall1
    obtain ⟨dispBytes, hdispBytes, hcall1⟩ := bind_eq_ok hcall1
    unfold core.str.Str.as_bytes at hdispBytes
    cases Result.ok_injective hdispBytes
    obtain ⟨⟨dispArr, pMid⟩, hdispPool, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i1, hi1, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i2, hi2, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i3, hi3, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i4, hi4, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i5, hi5, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨i6, hi6, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro _ h; cases h
    | Ok _ =>
      obtain ⟨nk1, hnk1, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨hKeyVal, hKeyHash, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨⟨_, backN⟩, himutN, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨dispArc1, hdispArc1, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨hDispVal, hDispHash, hcall1⟩ := bind_eq_ok hcall1
      obtain ⟨⟨_, backD⟩, himutD, hcall1⟩ := bind_eq_ok hcall1
      have hbackN : (backN hKeyVal).val = nh0.val.set iter.start.val hKeyVal := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himutN
        unfold alloc.vec.Vec.index_mut_usize at himutN
        obtain ⟨_, _, himutN⟩ := bind_eq_ok himutN
        cases Result.ok_injective himutN
        exact alloc.vec.Vec.set_val_eq nh0 iter.start hKeyVal
      have hbackD : (backD hDispVal).val = dh0.val.set iter.start.val hDispVal := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himutD
        unfold alloc.vec.Vec.index_mut_usize at himutD
        obtain ⟨_, _, himutD⟩ := bind_eq_ok himutD
        cases Result.ok_injective himutD
        exact alloc.vec.Vec.set_val_eq dh0 iter.start hDispVal
      have hnhMid : (backN hKeyVal).val.length = iter1.end.val := by
        rw [hbackN, List.length_set, hnh0, hend1]
      have hdhMid : (backD hDispVal).val.length = iter1.end.val := by
        rw [hbackD, List.length_set, hdh0, hend1]
      have hih := ih iter1 xmid pMid (backN hKeyVal) (backD hDispVal) res
        (by rw [hend1]; exact hend) (by rw [hend1]; omega) hnhMid hdhMid hcall1
      cases res with
      | inr p => exact hih
      | inl quad =>
        rcases quad with ⟨x1, p1, nh1, dh1⟩
        obtain ⟨hpExtRest, hnh1Len, hdh1Len, hpreN, hpreD, hsufN, hsufD, hbody⟩ := hih
        have hkeyCell : arenaCell input.env.name_keys iter.start.val = some nk :=
          arena_uncached_eq hok.nameKeysUncached (by rw [← hok.namesLenEq]; omega) hkeyRef hnk
        have hdispCell : arenaCell input.env.names iter.start.val = some dispArc :=
          arena_uncached_eq hok.namesUncached (by omega) hdispRef hdispArc
        have hnkEq : nk1 = nk := Result.ok_injective (hnk1.symm.trans hnk)
        subst hnkEq
        have hdispEq : dispArc1 = dispArc := Result.ok_injective (hdispArc1.symm.trans hdispArc)
        subst hdispEq
        obtain ⟨dLo, dHi, dLen, hdArrVal, hdOff, hdLen, hdwb, hdbb, hdwd, hdby⟩ := pools_bytes hdispPool
        have hpExtDisp : PoolExt pComp pMid := ⟨hdwb, hdbb, by rw [hdwd], by rw [hdby]; exact List.prefix_append _ _⟩
        have hcompInfo : PoolExt p0 pComp ∧
            ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8) (kv : KeyView Nat),
              PoolReads b dir Wd Bd → PoolIn Wd Bd pComp →
              keyView nk1 = some kv →
              record b dir NAMES 8 iter.start.val =
                some [tag.val, pre.val, i1.val, i2.val, i3.val, i4.val, i5.val, i6.val] →
              decodeName b dir iter.start.val = some kv := by
          cases nk1 with
          | Root =>
            cases Result.ok_injective hcomp
            have hi1v : i1 = 0#u32 := by simp [Array.index_usize] at hi1; exact hi1.symm
            have hi2v : i2 = 0#u32 := by simp [Array.index_usize] at hi2; exact hi2.symm
            have hi3v : i3 = 0#u32 := by simp [Array.index_usize] at hi3; exact hi3.symm
            refine ⟨PoolExt.refl _, fun b dir Wd Bd kv _ _ hkv hrec => ?_⟩
            simp only [keyView, Option.some.injEq] at hkv
            subst hkv
            exact decodeName_of_rec_root hrec
          | Str pre1 s1 =>
            simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcomp
            obtain ⟨s2, hs2, hcomp⟩ := bind_eq_ok hcomp
            unfold core.str.Str.as_bytes at hs2
            cases Result.ok_injective hs2
            obtain ⟨⟨a2, p2⟩, hp2, hcomp⟩ := bind_eq_ok hcomp
            cases Result.ok_injective hcomp
            obtain ⟨cLo, cHi, cLen, hcArrVal, hcOff, hcLen, hcwb, hcbb, hcwd, hcby⟩ := pools_bytes hp2
            have hi1v : i1 = cLo := by simp [Array.index_usize, hcArrVal] at hi1; exact hi1.symm
            have hi2v : i2 = cHi := by simp [Array.index_usize, hcArrVal] at hi2; exact hi2.symm
            have hi3v : i3 = cLen := by simp [Array.index_usize, hcArrVal] at hi3; exact hi3.symm
            refine ⟨⟨hcwb, hcbb, by rw [hcwd], by rw [hcby]; exact List.prefix_append _ _⟩,
              fun b dir Wd Bd kv hpr hpinC hkv hrec => ?_⟩
            simp only [keyView, Option.map_eq_some_iff] at hkv
            obtain ⟨ds, hds, rfl⟩ := hkv
            rw [hi1v, hi2v, hi3v] at hrec
            have hpb := PoolIn.bytes hpr hpinC cLo.val cHi.val p0.bytes.val.length cLen.val
              (by rw [hcbb, hcOff]) (by rw [hcby, List.length_append, hcLen])
            have hslice : (pComp.bytes.val.drop p0.bytes.val.length).take cLen.val = s1.val := by
              rw [hcby, List.drop_left, hcLen]; exact List.take_length
            rw [hslice] at hpb
            exact decodeName_of_rec_str hrec hpb hds
          | Num pre1 n1 =>
            obtain ⟨v, hv, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨⟨a2, p2⟩, hp2, hcomp⟩ := bind_eq_ok hcomp
            cases Result.ok_injective hcomp
            obtain ⟨cLo, cHi, cLen, hcArrVal, hcOff, hcLen, hcwb, hcbb, hcwd, hcby⟩ := pools_bytes hp2
            have hi1v : i1 = cLo := by simp [Array.index_usize, hcArrVal] at hi1; exact hi1.symm
            have hi2v : i2 = cHi := by simp [Array.index_usize, hcArrVal] at hi2; exact hi2.symm
            have hi3v : i3 = cLen := by simp [Array.index_usize, hcArrVal] at hi3; exact hi3.symm
            have hvBytes : v.val = _root_.num_bigint.biguint.BigUint.littleEndianBytes n1.val := by
              unfold _root_.num_bigint.biguint.BigUint.to_bytes_le at hv
              dsimp only at hv
              split at hv
              · cases Result.ok_injective hv; exact Slice.from_val _ _
              · exact (fail_not_ok hv).elim
            refine ⟨⟨hcwb, hcbb, by rw [hcwd], by rw [hcby]; exact List.prefix_append _ _⟩,
              fun b dir Wd Bd kv hpr hpinC hkv hrec => ?_⟩
            simp only [keyView, Option.some.injEq] at hkv
            subst hkv
            rw [hi1v, hi2v, hi3v] at hrec
            have hpb := PoolIn.bytes hpr hpinC cLo.val cHi.val p0.bytes.val.length cLen.val
              (by rw [hcbb, hcOff]) (by rw [hcby, List.length_append, hcLen])
            have hslice : (pComp.bytes.val.drop p0.bytes.val.length).take cLen.val = v.val := by
              have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
              rw [hcby, List.drop_left, hcLen, hdv]; exact List.take_length
            rw [hslice, hvBytes] at hpb
            rw [decodeName_of_rec_num hrec hpb, natOfBytesLE_littleEndianBytes]
        obtain ⟨hpExtComp, hdecComp⟩ := hcompInfo
        have hi4v : i4 = dLo := by simp [Array.index_usize, hdArrVal] at hi4; exact hi4.symm
        have hi5v : i5 = dHi := by simp [Array.index_usize, hdArrVal] at hi5; exact hi5.symm
        have hi6v : i6 = dLen := by simp [Array.index_usize, hdArrVal] at hi6; exact hi6.symm
        refine ⟨(hpExtComp.trans hpExtDisp).trans hpExtRest,
          by rw [hnh1Len, hend1], by rw [hdh1Len, hend1], ?_, ?_, ?_, ?_, fun d0 c0 hx0 => ?_⟩
        · intro i hi h1 h0
          rw [hpreN i (by omega) h1 (by rw [hnhMid, hend1]; omega)]
          simp only [hbackN, List.getElem_set_ne (by omega : iter.start.val ≠ i)]
        · intro i hi h1 h0
          rw [hpreD i (by omega) h1 (by rw [hdhMid, hend1]; omega)]
          simp only [hbackD, List.getElem_set_ne (by omega : iter.start.val ≠ i)]
        · intro i hi k kv hge hc hkv
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hkeyCell] at hc; cases Option.some.inj hc
            have h0 := hpreN iter.start.val (by omega) hi (by rw [hbackN, List.length_set, hnh0]; exact hlt)
            rw [h0]; simp only [hbackN, List.getElem_set_self]
            exact name_key_stable_hash_eq hKeyHash hkv
          · exact hsufN i hi k kv (by omega) hc hkv
        · intro i hi s ds hge hc hds
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hdispCell] at hc; cases Option.some.inj hc
            have h0 := hpreD iter.start.val (by omega) hi (by rw [hbackD, List.length_set, hdh0]; exact hlt)
            rw [h0]; simp only [hbackD, List.getElem_set_self]
            exact arc_str_stable_hash_eq hDispHash hds
          · exact hsufD i hi s ds (by omega) hc hds
        · obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
          rw [show flat.NAMES.val = NAMES from sec_NAMES_val] at hother1 hsec1
          obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hdecRest⟩ := hbody dmid cmid hxmid
          let w8 : List U32 := [tag, pre, i1, i2, i3, i4, i5, i6]
          have hw8Len : w8.length = 8 := rfl
          refine ⟨d1, c1, w8 ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
            fun j hj => (hother2 j hj).trans (hother1 j hj), ?_, ?_, ?_⟩
          · rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [w8, Array.to_slice, Array.make_val]
          · rw [List.length_append, hw8Len, hlenRest, hst1, hend1]; omega
          · intro b dir Wd Bd hpr hpin hrecs
            have hrecsRest : ∀ j, iter1.start.val ≤ j → j < iter1.end.val →
                record b dir NAMES 8 j = some (wordsN ((wsRest.drop (8 * (j - iter1.start.val))).take 8)) := by
              intro j hj1 hj2
              have hj0 := hrecs j (by omega) (by rw [← hend1]; exact hj2)
              have hsub : 8 * (j - iter.start.val) = 8 + 8 * (j - iter1.start.val) := by omega
              have hdrop8 : (w8 ++ wsRest).drop 8 = wsRest := by simp [w8]
              rw [hsub, ← List.drop_drop, hdrop8] at hj0
              exact hj0
            have hrec0 : record b dir NAMES 8 iter.start.val =
                some [tag.val, pre.val, i1.val, i2.val, i3.val, i4.val, i5.val, i6.val] := by
              have h0 := hrecs iter.start.val (Nat.le_refl _) hlt
              simpa [w8, wordsN] using h0
            obtain ⟨hdecNRest, hdecDRest⟩ := hdecRest b dir Wd Bd hpr hpin hrecsRest
            refine ⟨fun i k kv hge hi hc hkv => ?_, fun i s ds hge hi hc hds => ?_⟩
            · by_cases heq : i = iter.start.val
              · subst heq
                rw [hkeyCell] at hc; cases Option.some.inj hc
                exact hdecComp b dir Wd Bd kv hpr (hpin.of_ext (hpExtDisp.trans hpExtRest)) hkv hrec0
              · exact hdecNRest i k kv (by omega) (by rw [hend1]; exact hi) hc hkv
            · by_cases heq : i = iter.start.val
              · subst heq
                rw [hdispCell] at hc; cases Option.some.inj hc
                rw [hi4v, hi5v, hi6v] at hrec0
                have hpinMid : PoolIn Wd Bd pMid := hpin.of_ext hpExtRest
                have hpb := PoolIn.bytes hpr hpinMid dLo.val dHi.val pComp.bytes.val.length dLen.val
                  (by rw [hdbb, hdOff]) (by rw [hdby, List.length_append, hdLen])
                have hslice : (pMid.bytes.val.drop pComp.bytes.val.length).take dLen.val = dispArc1.val := by
                  rw [hdby, List.drop_left, hdLen]; exact List.take_length
                rw [hslice] at hpb
                rw [decodeDisplay_of_rec hrec0 hpb]
                exact hds
              · exact hdecDRest i s ds (by omega) (by rw [hend1]; exact hi) hc hds
  · obtain ⟨rfl, rfl⟩ := hdone (by omega)
    cases Result.ok_injective hcall1
    refine ⟨PoolExt.refl _, hnh0, hdh0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun i hi _ _ hge _ _ => by omega, fun i hi _ _ hge _ _ => by omega, fun d0 c0 hx0 =>
        ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp; omega, ?_⟩⟩
    intro _ _ _ _ _ _ _
    exact ⟨fun i _ _ h1 h2 => by omega, fun i _ _ h1 h2 => by omega⟩

theorem writeNamesFreshSpec : WriteNamesFreshSpec := by
  intro W wi si abs input x0 x1 p0 p1 tn nh dh hs hok htn hcall
  unfold snapshot.encode.write_names at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨v0, hv0, hs0⟩ := bind_eq_ok hs0
  obtain ⟨v1, hv1, hs0⟩ := bind_eq_ok hs0
  cases Result.ok_injective hs0
  have hv0Len : v0.val.length = tn.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hv0, WP.spec_ok] at hsp; exact hsp.2
  have hv1Len : v1.val.length = tn.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hv1, WP.spec_ok] at hsp; exact hsp.2
  dsimp only at hcall
  obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
  have hspec := write_names_loop_spec wi si abs input hs hok ⟨0#usize, tn⟩ x0 p0 v0 v1 s1
    htn (by simp) hv0Len hv1Len hloop
  cases s1 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk (hspec (nh, dh))
  | inl quad =>
    rcases quad with ⟨x2, p2, nh2, dh2⟩
    obtain ⟨hOk, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
    obtain ⟨hext, hnhLen, hdhLen, -, -, hsufN, hsufD, hbody⟩ := hspec
    refine ⟨hext, hnhLen, hdhLen,
      fun i hi k kv hc hkv => hsufN i hi k kv (Nat.zero_le _) hc hkv,
      fun i hi s ds hc hds => hsufD i hi s ds (Nat.zero_le _) hc hds,
      fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, ws, hx1, hlen, hother, hsec, hwl, hdec⟩ := hbody d0 c0 hx0
    refine ⟨d1, c1, ws, hx1, hlen, hother, hsec, by simpa using hwl, fun b dir Wd Bd hpr hpin _ hrecs => ?_⟩
    obtain ⟨hN, hD⟩ := hdec b dir Wd Bd hpr hpin (fun j _ hj => by simpa using hrecs j hj)
    exact ⟨fun i hi k kv hc hkv => hN i k kv (Nat.zero_le _) hi hc hkv,
      fun i hi s ds hc hds => hD i s ds (Nat.zero_le _) hi hc hds⟩
/-- Generic `storage.table` spec (reused for `LEVEL_TABLE`, `NAME_TABLE`, and `DISPLAY_TABLE` in
both the fresh and extending branches): produces a linear-probing table obeying `TableSlotsOK`. -/
def StorageTableSpec : Prop :=
  ∀ (hashes : Slice U32) (tbl : alloc.vec.Vec U64),
    storage.table hashes = Result.ok tbl →
    TableSlotsOK (tbl.val.map (·.val)) (hashes.val.map (·.val))


private theorem storage_slot_val {hash : U32} {cap s : Usize}
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo)
    (h : storage.slot hash cap = Result.ok s) :
    s.val = slot hash.val cap.val := by
  unfold storage.slot at h
  simp only [lift, Std.bind_ok] at h
  cases Result.ok_injective h
  obtain ⟨k, hk⟩ := hpow
  have hsub : (Usize.wrapping_sub cap 1#usize).val = cap.val - 1 := by
    rw [Usize.wrapping_sub_val_eq]
    have h1 : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
    have hlt : cap.val < 2 ^ UScalarTy.Usize.numBits := cap.bv.isLt
    rw [h1, UScalar.size_def]
    have : (cap.val + (2 ^ UScalarTy.Usize.numBits - 1)) % 2 ^ UScalarTy.Usize.numBits = cap.val - 1 := by
      rw [show cap.val + (2 ^ UScalarTy.Usize.numBits - 1) = (cap.val - 1) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact this
  have hi2 : (UScalar.wrapping_shr_IScalar
      (core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64) 32#i32).val =
      hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32 := by
    have hmul : (core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64).val =
        hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 := by
      rw [core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq]
      have hlt32 : hash.val < 2 ^ 32 := hash.bv.isLt
      have hconst : (11400714819323198485#u64 : U64).val = 0x9e3779b97f4a7c15 := by scalar_tac
      rw [hconst, Nat.mod_eq_of_lt (by omega : hash.val < 2 ^ 64)]
    change ((core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64).bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact congrArg (· / 2 ^ 32) hmul
  have hi3 : (UScalar.cast .Usize (UScalar.wrapping_shr_IScalar
      (core.num.U64.wrapping_mul (UScalar.cast .U64 hash) 11400714819323198485#u64) 32#i32)).val =
      hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32 := by
    rw [UScalar.cast_val_eq, hi2]
    have h32 : hash.val * 0x9e3779b97f4a7c15 % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := by omega
    have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
    exact Nat.mod_eq_of_lt (by omega)
  change ((UScalar.cast .Usize _).val &&& (Usize.wrapping_sub cap 1#usize).val) = _
  rw [hi3, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem table_probe_loop_unbounded (cap : Usize) (slots : alloc.vec.Vec U64)
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo) (hlen : slots.val.length = cap.val) :
    ∀ (s s1 : Usize), s.val < cap.val →
      storage.table_loop0_loop0 cap slots s = Result.ok s1 →
      ∃ k : Nat, s1.val = (s.val + k) % cap.val ∧
        (slots.val[(s.val + k) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val = 0 ∧
        ∀ j < k, (slots.val[(s.val + j) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val ≠ 0 := by
  partial_induct storage.table_loop0_loop0
  intro loop ih s s1 hs hcall
  dsimp only at hcall
  obtain ⟨v, hv, hcall⟩ := bind_eq_ok hcall
  have hvEq : v = slots.val[s.val]'(by omega) := by
    rw [alloc.vec.Vec.index_slice_index] at hv
    unfold alloc.vec.Vec.index_usize at hv
    exact (Result.ok_injective (by simpa [Slice.index_usize, show s.val < slots.val.length by omega] using hv)).symm
  split at hcall
  · rename_i hne
    have hvne : v.val ≠ 0 := by
      intro hz
      have : v = 0#u64 := UScalar.eq_of_val_eq hz
      simp [this] at hne
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨k, hk⟩ := hpow
    have hsNext : ((Usize.wrapping_add s 1#usize) &&& (Usize.wrapping_sub cap 1#usize)).val =
        (s.val + 1) % cap.val := by
      have hadd : (Usize.wrapping_add s 1#usize).val = s.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have h1 : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
        have hlt : cap.val < 2 ^ UScalarTy.Usize.numBits := cap.bv.isLt
        rw [h1, UScalar.size_def, Nat.mod_eq_of_lt (by omega)]
      have hsub : (Usize.wrapping_sub cap 1#usize).val = cap.val - 1 := by
        rw [Usize.wrapping_sub_val_eq]
        have h1 : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
        have hlt : cap.val < 2 ^ UScalarTy.Usize.numBits := cap.bv.isLt
        rw [h1, UScalar.size_def]
        rw [show cap.val + (2 ^ UScalarTy.Usize.numBits - 1) = (cap.val - 1) + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change (Usize.wrapping_add s 1#usize).val &&& (Usize.wrapping_sub cap 1#usize).val = _
      rw [hadd, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨k', hs1, hz, hprev⟩ := ih _ s1 (by rw [hsNext]; exact Nat.mod_lt _ hpos) hcall
    have hmodStep : ((s.val + 1) % cap.val + k') % cap.val = (s.val + (k' + 1)) % cap.val := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k']
    refine ⟨k' + 1, by rw [hs1, hsNext, hmodStep], by simpa only [hsNext, hmodStep] using hz, fun j hj => ?_⟩
    · cases j with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hs]
        rw [← hvEq]; exact hvne
      | succ j' =>
        have hmod : (s.val + (j' + 1)) % cap.val = ((s.val + 1) % cap.val + j') % cap.val := by
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j']
        simpa only [hsNext, hmod] using hprev j' (by omega)
  · rename_i heq
    cases Result.ok_injective hcall
    have hvz : v.val = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      rw [heq]; rfl
    refine ⟨0, by simp [Nat.mod_eq_of_lt hs], ?_, fun j hj => by omega⟩
    simpa [Nat.mod_eq_of_lt hs, ← hvEq] using hvz

private theorem table_probe_loop_spec (cap : Usize) (slots : alloc.vec.Vec U64)
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo) (hlen : slots.val.length = cap.val)
    {s s1 : Usize} (hs : s.val < cap.val)
    (hcall : storage.table_loop0_loop0 cap slots s = Result.ok s1) :
    ∃ k < cap.val, s1.val = (s.val + k) % cap.val ∧
      (slots.val[(s.val + k) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val = 0 ∧
      ∀ j < k, (slots.val[(s.val + j) % cap.val]'(by rw [hlen]; exact Nat.mod_lt _ hpos)).val ≠ 0 := by
  obtain ⟨k, hs1, hz, hprev⟩ := table_probe_loop_unbounded cap slots hpos hpow hlen s s1 hs hcall
  by_cases hlt : k < cap.val
  · exact ⟨k, hlt, hs1, hz, hprev⟩
  · exfalso
    have hmodLt : k % cap.val < k := lt_of_lt_of_le (Nat.mod_lt k hpos) (Nat.le_of_not_lt hlt)
    have hne := hprev (k % cap.val) hmodLt
    have heq : (s.val + k % cap.val) % cap.val = (s.val + k) % cap.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [heq] at hne
    exact hne hz

private structure TablePrefixOK (tbl : List Nat) (hashes : List Nat) (n : Nat) : Prop where
  pos : 0 < tbl.length
  entries : ∀ s (hs : s < tbl.length), tbl[s] ≠ 0 →
    0 < tbl[s] % 2 ^ 32 ∧
    ∃ _hlt : tbl[s] % 2 ^ 32 - 1 < n,
      ∃ hltH : tbl[s] % 2 ^ 32 - 1 < hashes.length,
        tbl[s] / 2 ^ 32 = hashes[tbl[s] % 2 ^ 32 - 1]'hltH
  unique : ∀ s₁ s₂ (h₁ : s₁ < tbl.length) (h₂ : s₂ < tbl.length),
    tbl[s₁] ≠ 0 → tbl[s₂] ≠ 0 → tbl[s₁] % 2 ^ 32 = tbl[s₂] % 2 ^ 32 → s₁ = s₂
  reachable : ∀ i (hi : i < n) (hiH : i < hashes.length),
    ∃ k < tbl.length,
      let s := (slot (hashes[i]'hiH) tbl.length + k) % tbl.length
      have hs : s < tbl.length := Nat.mod_lt _ pos
      tbl[s] ≠ 0 ∧ tbl[s] % 2 ^ 32 = i + 1 ∧
      ∀ j < k, tbl[(slot (hashes[i]'hiH) tbl.length + j) % tbl.length]'(Nat.mod_lt _ pos) ≠ 0
  ordered : ∀ i j (_hi : i < n) (_hj : j < n) (hiH : i < hashes.length) (hjH : j < hashes.length),
    i < j → hashes[i]'hiH = hashes[j]'hjH →
    ∀ k₁ k₂, k₁ < tbl.length → k₂ < tbl.length →
      tbl[(slot (hashes[i]'hiH) tbl.length + k₁) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = i + 1 →
      tbl[(slot (hashes[i]'hiH) tbl.length + k₂) % tbl.length]'(Nat.mod_lt _ pos) % 2 ^ 32 = j + 1 →
      k₁ < k₂

private theorem nat_mul_two_pow_or (k : Nat) : ∀ a b, b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  | succ k ih =>
    intro a b hb
    have h1 : (a * 2 ^ (k + 1)) ||| b = 2 * ((a * 2 ^ k) ||| (b / 2)) + b % 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      have hdiv := Nat.div_add_mod ((a * 2 ^ k * 2) ||| b) 2
      have hq : ((a * 2 ^ k * 2) ||| b) / 2 = (a * 2 ^ k) ||| (b / 2) := by
        rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one,
          Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hr : ((a * 2 ^ k * 2) ||| b) % 2 = b % 2 := by
        have := Nat.or_mod_two_pow (a := a * 2 ^ k * 2) (b := b) (n := 1)
        simpa using this
      rw [hq, hr] at hdiv
      omega
    rw [h1, ih a (b / 2) (by rw [Nat.pow_succ] at hb; omega)]
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hmul : a * 2 ^ k * 2 = 2 * (a * 2 ^ k) := Nat.mul_comm _ 2
    omega

private theorem table_pack_entry (hash id : U32) :
    let e := (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hash) 32#i32) ||| (UScalar.cast .U64 id)
    e.val = hash.val * 2 ^ 32 + id.val := by
  have h1 : (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hash) 32#i32).val = hash.val * 2 ^ 32 := by
    change ((UScalar.cast .U64 hash).bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hlt32 : hash.val < 2 ^ 32 := hash.bv.isLt
    have hc : (UScalar.cast .U64 hash).bv.toNat = hash.val := by
      change (UScalar.cast .U64 hash).val = hash.val
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
    rw [hc, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (UScalar.cast .U64 id).val = id.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    have : id.val < 2 ^ 32 := id.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)
  change (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 hash) 32#i32).val ||| (UScalar.cast .U64 id).val = _
  rw [h1, h2]
  exact nat_mul_two_pow_or 32 hash.val id.val id.bv.isLt

private theorem add_mod_cancel_left {c s a b : Nat} (ha : a < c) (hb : b < c)
    (h : (s + a) % c = (s + b) % c) : a = b := by
  have h1 : (c - s % c + (s + a)) % c = a := by
    have : c - s % c + (s + a) = (s / c + 1) * c + a := by
      have hdm := Nat.div_add_mod s c
      have hml := Nat.mod_lt s (by omega : 0 < c)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / c) c]
      omega
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
  have h2 : (c - s % c + (s + b)) % c = b := by
    have : c - s % c + (s + b) = (s / c + 1) * c + b := by
      have hdm := Nat.div_add_mod s c
      have hml := Nat.mod_lt s (by omega : 0 < c)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / c) c]
      omega
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [← h1, ← h2, Nat.add_mod, h, ← Nat.add_mod]

private theorem tablePrefix_set {table hashes : List Nat} {n capacity start target k entry : Nat}
    (hpref : TablePrefixOK table hashes n) (hLenS : table.length = capacity) (hpos : 0 < capacity)
    (hn : n < hashes.length) (hs0Val : start = slot hashes[n] capacity) (hkLt : k < capacity)
    (hs1Val : target = (start + k) % capacity)
    (hs1Zero : table[(start + k) % capacity]'(by rw [hLenS]; exact Nat.mod_lt _ hpos) = 0)
    (hs1Prev : ∀ j < k, table[(start + j) % capacity]'(by rw [hLenS]; exact Nat.mod_lt _ hpos) ≠ 0)
    (heMod : entry % 2 ^ 32 = n + 1) (heDiv : entry / 2 ^ 32 = hashes[n]) :
    TablePrefixOK (table.set target entry) hashes (n + 1) := by
  have hLenSet : (table.set target entry).length = capacity := by rw [List.length_set, hLenS]
  have hs1Lt : target < capacity := by rw [hs1Val]; exact Nat.mod_lt _ hpos
  have zeroAtTarget : table[target]'(by rw [hLenS]; exact hs1Lt) = 0 := by
    simpa only [hs1Val] using hs1Zero
  have heNe : entry ≠ 0 := by omega
  refine ⟨by rw [hLenSet]; exact hpos, ?_, ?_, ?_, ?_⟩
  · intro s hs hne
    by_cases hss : s = target
    · subst hss
      simp only [List.getElem_set_self, heMod, heDiv]
      exact ⟨by omega, by omega, by omega, by simp⟩
    · have hsOld : s < table.length := by rw [List.length_set] at hs; exact hs
      simp only [List.getElem_set_ne (Ne.symm hss)] at hne ⊢
      obtain ⟨hp, hltN, hltH, hdv⟩ := hpref.entries s hsOld hne
      exact ⟨hp, by omega, hltH, hdv⟩
  · intro sA sB hA hB hneA hneB hmod
    have hsA : sA < table.length := by rw [List.length_set] at hA; exact hA
    have hsB : sB < table.length := by rw [List.length_set] at hB; exact hB
    by_cases hA1 : sA = target <;> by_cases hB1 : sB = target
    · exact hA1.trans hB1.symm
    · subst hA1
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hB1), heMod] at hneB hmod
      obtain ⟨hp, hltN, -⟩ := hpref.entries sB hsB hneB
      omega
    · subst hB1
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hA1), heMod] at hneA hmod
      obtain ⟨hp, hltN, -⟩ := hpref.entries sA hsA hneA
      omega
    · simp only [List.getElem_set_ne (Ne.symm hA1), List.getElem_set_ne (Ne.symm hB1)] at hneA hneB hmod
      exact hpref.unique sA sB hsA hsB hneA hneB hmod
  · intro i hi hiH
    by_cases heq : i = n
    · subst i
      refine ⟨k, by rw [hLenSet]; exact hkLt, ?_, ?_, ?_⟩
      · have hIdx : (slot (hashes[n]'hiH)
            (table.set target entry).length + k) %
            (table.set target entry).length = target := by
          rw [hLenSet, hs1Val, hs0Val]
        simp only [hIdx, List.getElem_set_self]
        exact heNe
      · have hIdx : (slot (hashes[n]'hiH)
            (table.set target entry).length + k) %
            (table.set target entry).length = target := by
          rw [hLenSet, hs1Val, hs0Val]
        simp only [hIdx, List.getElem_set_self]
        exact heMod
      · intro j hj
        have hIdxEq : (slot (hashes[n]'hiH)
            (table.set target entry).length + j) %
            (table.set target entry).length = (start + j) % capacity := by
          rw [hLenSet, hs0Val]
        have hneS1 : (start + j) % capacity ≠ target := by
          intro hEq
          have hne := hs1Prev j hj
          have hEq' : (start + j) % capacity = (start + k) % capacity := hEq.trans hs1Val
          simp only [hEq'] at hne
          exact hne hs1Zero
        have hneS1' : (slot (hashes[n]'hiH)
            (table.set target entry).length + j) %
            (table.set target entry).length ≠ target :=
          hIdxEq ▸ hneS1
        rw [List.getElem_set_ne hneS1'.symm]
        simp only [hIdxEq]
        exact hs1Prev j hj
    · obtain ⟨ki, hkiLt, hkiNe, hkiMod, hkiPrev⟩ := hpref.reachable i (by omega) hiH
      refine ⟨ki, by rw [List.length_set]; exact hkiLt, ?_, ?_, ?_⟩
      · have hneS1 : (slot (hashes[i]'hiH) table.length + ki) %
            table.length ≠ target := by
          intro hEq
          have hZeroS : table[target]'(by rw [hLenS]; exact hs1Lt) = 0 := by
            exact zeroAtTarget
          simp only [hEq] at hkiNe
          exact hkiNe hZeroS
        simp only [List.length_set, List.getElem_set_ne hneS1.symm]
        exact hkiNe
      · have hneS1 : (slot (hashes[i]'hiH) table.length + ki) %
            table.length ≠ target := by
          intro hEq
          have hZeroS : table[target]'(by rw [hLenS]; exact hs1Lt) = 0 := by
            exact zeroAtTarget
          simp only [hEq] at hkiNe
          exact hkiNe hZeroS
        simp only [List.length_set, List.getElem_set_ne hneS1.symm]
        exact hkiMod
      · intro j hj
        have hjNe := hkiPrev j hj
        by_cases hEq : (slot (hashes[i]'hiH) table.length + j) %
            table.length = target
        · simp only [List.length_set, hEq, List.getElem_set_self]; exact heNe
        · simp only [List.length_set, List.getElem_set_ne (Ne.symm hEq)]; exact hjNe
  · intro i j hi hj hiH hjH hij hHashEq k₁ k₂ hk₁ hk₂ hm₁ hm₂
    have hk₁C : k₁ < capacity := hLenSet ▸ hk₁
    have hk₂C : k₂ < capacity := hLenSet ▸ hk₂
    have hget : ∀ (idx : Nat) (hidx : idx < (table.set target entry).length),
        (table.set target entry)[idx]'hidx =
          if idx = target then entry
          else table[idx]'(by rw [List.length_set] at hidx; exact hidx) := by
      intro idx hidx
      split
      · rename_i heq; subst heq; exact List.getElem_set_self ..
      · rename_i hne; exact List.getElem_set_ne (Ne.symm hne) ..
    by_cases hjCur : j = n
    · subst j
      have hiOld : i < n := by omega
      have hSlotSame : slot (hashes[i]'hiH) capacity = start := by
        rw [hHashEq, hs0Val]
      have hm₂' : (table.set target entry)[(start + k₂) % capacity]'(by rw [hLenSet]; exact Nat.mod_lt _ hpos) % 2 ^ 32 = n + 1 := by
        have hidxEq : (slot (hashes[i]'hiH) (table.set target entry).length + k₂) %
            (table.set target entry).length = (start + k₂) % capacity := by
          rw [hLenSet, hSlotSame]
        simpa only [hidxEq] using hm₂
      have hk₂S1 : (start + k₂) % capacity = target := by
        by_contra hne
        rw [hget _ _, ite_eq_right hne] at hm₂'
        have hSlotLt : (start + k₂) % capacity < table.length := by
          rw [hLenS]; exact Nat.mod_lt _ hpos
        have hneZ : table[(start + k₂) % capacity]'hSlotLt ≠ 0 := by
          intro hz; rw [hz] at hm₂'; simp at hm₂'
        obtain ⟨_, hltN, -⟩ := hpref.entries _ hSlotLt hneZ
        omega
      have hk₂Eq : k₂ = k := add_mod_cancel_left hk₂C hkLt (hk₂S1.trans hs1Val)
      have hm₁' : (table.set target entry)[(start + k₁) % capacity]'(by rw [hLenSet]; exact Nat.mod_lt _ hpos) % 2 ^ 32 = i + 1 := by
        have hidxEq : (slot (hashes[i]'hiH) (table.set target entry).length + k₁) %
            (table.set target entry).length = (start + k₁) % capacity := by
          rw [hLenSet, hSlotSame]
        simpa only [hidxEq] using hm₁
      have hk₁NeS1 : (start + k₁) % capacity ≠ target := by
        intro hEq
        rw [hget _ _, ite_eq_left hEq, heMod] at hm₁'
        omega
      rw [hget _ _, ite_eq_right hk₁NeS1] at hm₁'
      have hs₁Lt : (start + k₁) % capacity < table.length := by
        rw [hLenS]; exact Nat.mod_lt _ hpos
      have hs₁Ne : table[(start + k₁) % capacity]'hs₁Lt ≠ 0 := by
        intro hz; rw [hz] at hm₁'; simp at hm₁'
      obtain ⟨ki, hkiLt, hkiNe, hkiMod, hkiPrev⟩ := hpref.reachable i hiOld hiH
      have hkiSlotEq : (slot (hashes[i]'hiH) table.length + ki) %
          table.length = (start + ki) % capacity := by
        rw [hLenS, hSlotSame]
      have hSlotEq : (start + k₁) % capacity = (start + ki) % capacity := by
        rw [← hkiSlotEq]
        exact hpref.unique _ _ hs₁Lt (Nat.mod_lt _ hpref.pos) hs₁Ne hkiNe (hm₁'.trans hkiMod.symm)
      have hk₁Eq : k₁ = ki := add_mod_cancel_left hk₁C (hLenS ▸ hkiLt) hSlotEq
      rw [hk₁Eq, hk₂Eq]
      by_contra hge
      have hleK : k ≤ ki := Nat.le_of_not_lt hge
      have hZeroS : table[(start + k) % capacity]'(by rw [hLenS]; exact Nat.mod_lt _ hpos) = 0 := by
        exact hs1Zero
      rcases Nat.eq_or_lt_of_le hleK with rfl | hltK
      · simp only [hkiSlotEq] at hkiNe
        exact hkiNe hZeroS
      · have hne := hkiPrev k hltK
        have hkSlotEq : (slot (hashes[i]'hiH) table.length + k) %
            table.length = (start + k) % capacity := by
          rw [hLenS, hSlotSame]
        simp only [hkSlotEq] at hne
        exact hne hZeroS
    · have hjOld : j < n := by omega
      have hiOld : i < n := by omega
      have hk₁NeS1 : (slot (hashes[i]'hiH) (table.set target entry).length + k₁) %
          (table.set target entry).length ≠ target := by
        intro hEq
        rw [hget _ _, ite_eq_left hEq, heMod] at hm₁; omega
      have hk₂NeS1 : (slot (hashes[i]'hiH) (table.set target entry).length + k₂) %
          (table.set target entry).length ≠ target := by
        intro hEq
        rw [hget _ _, ite_eq_left hEq, heMod] at hm₂; omega
      rw [hget _ _, ite_eq_right hk₁NeS1] at hm₁
      rw [hget _ _, ite_eq_right hk₂NeS1] at hm₂
      exact hpref.ordered i j hiOld hjOld hiH hjH hij hHashEq k₁ k₂
        (by rw [List.length_set] at hk₁; exact hk₁) (by rw [List.length_set] at hk₂; exact hk₂)
        (by simpa only [List.length_set] using hm₁) (by simpa only [List.length_set] using hm₂)

private theorem table_loop0_spec (hashes : Slice U32) (cap : Usize)
    (hpos : 0 < cap.val) (hpow : cap.val.isPowerOfTwo) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32))
      (slots out : alloc.vec.Vec U64),
      iter.iter.slice = hashes →
      iter.count.val = iter.iter.i →
      iter.iter.i ≤ hashes.val.length →
      slots.val.length = cap.val →
      TablePrefixOK (slots.val.map (·.val)) (hashes.val.map (·.val)) iter.iter.i →
      storage.table_loop0 iter cap slots = Result.ok out →
      TableSlotsOK (out.val.map (·.val)) (hashes.val.map (·.val)) := by
  partial_induct storage.table_loop0
  intro loop ih iter slots out hslice hcnt hle hlen hpref hcall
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
    have hlt' : iter.iter.i < hashes.val.length := by rw [← hslice]; simpa [Slice.len] using hlt
    have hcnt1Val : cnt1.val = iter.iter.i + 1 := by
      have hsp := Usize.add_spec (x := iter.count) (y := 1#usize)
      have h1 : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
      have hltMax : iter.count.val + 1 ≤ Usize.max := by
        have := hashes.property; omega
      have hok := hsp (by omega)
      rw [hcnt1, WP.spec_ok] at hok; omega
    obtain ⟨rTry, hrTry, hcall⟩ := bind_eq_ok hcall
    obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
    have hi1Val : i1.val = iter.iter.i := by
      have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec iter.count
      rw [hrTry, WP.spec_ok] at hsp
      cases rTry with
      | Err _ => simp [core.result.Result.expect] at hi1
      | Ok x =>
        simp only [core.result.Result.expect] at hi1
        cases Result.ok_injective hi1
        by_cases hle32 : iter.count.val ≤ U32.max
        · obtain ⟨x', hx', hxv⟩ := hsp.1 hle32
          cases hx'; exact hxv.trans hcnt
        · exact absurd (hsp.2 (by omega)) (by simp)
    simp only [lift, Std.bind_ok] at hcall
    obtain ⟨id, hid, hcall⟩ := bind_eq_ok hcall
    have hidVal : id.val = iter.iter.i + 1 := by
      have hsp := U32.checked_add_bv_spec i1 1#u32
      cases ho : U32.checked_add i1 1#u32 with
      | none => rw [ho] at hid; simp [core.option.Option.expect] at hid
      | some v =>
        rw [ho] at hid hsp
        simp only [core.option.Option.expect] at hid
        cases Result.ok_injective hid
        have h1 : (1#u32 : U32).val = 1 := U32.ofNatCore_val_eq _
        omega
    obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
    have hhashEq : (iter.iter.slice[iter.iter.i]).val = (hashes.val[iter.iter.i]'hlt').val := by
      subst hslice; rfl
    have hs0Val : s0.val = slot (hashes.val[iter.iter.i]'hlt').val cap.val := by
      rw [storage_slot_val hpos hpow hs0, hhashEq]
    obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨k, hkLt, hs1Val, hs1Zero, hs1Prev⟩ :=
      table_probe_loop_spec cap slots hpos hpow hlen (by rw [hs0Val]; exact Nat.mod_lt _ hpos) hs1
    obtain ⟨⟨_, back⟩, himut, hcall⟩ := bind_eq_ok hcall
    set eVal := (UScalar.wrapping_shl_IScalar (UScalar.cast .U64 iter.iter.slice[iter.iter.i]) 32#i32) |||
      (UScalar.cast .U64 id)
    have hback : (back eVal).val = slots.val.set s1.val eVal := by
      rw [alloc.vec.Vec.index_mut_slice_index] at himut
      unfold alloc.vec.Vec.index_mut_usize at himut
      obtain ⟨_, _, himut⟩ := bind_eq_ok himut
      cases Result.ok_injective himut
      exact alloc.vec.Vec.set_val_eq slots s1 eVal
    have heVal : eVal.val = (hashes.val[iter.iter.i]'hlt').val * 2 ^ 32 + (iter.iter.i + 1) := by
      rw [table_pack_entry, hhashEq, hidVal]
    have hidLt32 : iter.iter.i + 1 < 2 ^ 32 := by rw [← hidVal]; exact id.bv.isLt
    have heMod : eVal.val % 2 ^ 32 = iter.iter.i + 1 := by
      rw [heVal, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidLt32]
    have heDiv : eVal.val / 2 ^ 32 = (hashes.val[iter.iter.i]'hlt').val := by
      rw [heVal, Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hidLt32, Nat.add_zero]
    have hlen1 : (back eVal).val.length = cap.val := by rw [hback, List.length_set, hlen]
    have hmapSet : (back eVal).val.map (·.val) = (slots.val.map (·.val)).set s1.val eVal.val := by
      rw [hback, List.map_set]
    have hpref1 : TablePrefixOK ((back eVal).val.map (·.val)) (hashes.val.map (·.val)) (iter.iter.i + 1) := by
      rw [hmapSet]
      have hLenS : (slots.val.map (·.val)).length = cap.val := by simp [hlen]
      have hashIndex : iter.iter.i < (hashes.val.map (·.val)).length := by simpa using hlt'
      exact tablePrefix_set hpref hLenS hpos hashIndex (by simpa using hs0Val) hkLt hs1Val
        (by simpa only [List.getElem_map] using hs1Zero)
        (fun j hj => by simpa only [List.getElem_map] using hs1Prev j hj)
        heMod (by simpa only [List.getElem_map] using heDiv)
    exact ih { iter := { slice := iter.iter.slice, i := iter.iter.i + 1 }, count := cnt1 }
      (back eVal) out hslice hcnt1Val (by dsimp only; omega) hlen1 hpref1 hcall
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    have hiEq : iter.iter.i = hashes.val.length := by
      have hge' : hashes.val.length ≤ iter.iter.i := by
        rw [← hslice]; exact Nat.le_of_not_lt (by simpa [Slice.len] using hge)
      omega
    refine ⟨hpref.pos, ?_, hpref.unique, ?_, ?_⟩
    · intro s hs hne
      obtain ⟨hp, _, hltH, hdv⟩ := hpref.entries s hs hne
      exact ⟨hp, hltH, hdv⟩
    · intro i hi
      exact hpref.reachable i (by simp [hiEq] at hi ⊢; exact hi) hi
    · intro i j hi hj hij hEq k₁ k₂ hk₁ hk₂ hm₁ hm₂
      exact hpref.ordered i j (by simp [hiEq] at hi ⊢; exact hi)
        (by simp [hiEq] at hj ⊢; exact hj) hi hj hij hEq k₁ k₂ hk₁ hk₂ hm₁ hm₂

theorem storageTableSpec : StorageTableSpec := by
  intro hashes tbl h
  have hcap := table_capacity h
  simp only [capacityOK, decide_eq_true_eq] at hcap
  obtain ⟨hge16, hpow, _⟩ := hcap
  unfold storage.table at h
  have hmul := Usize.checked_mul_bv_spec (Slice.len hashes) 2#usize
  rcases hm : (Slice.len hashes).checked_mul 2#usize with _ | z
  · simp only [lift, Std.bind_ok, hm, core.option.Option.and_then, core.option.Option.expect, ofOption] at h
    obtain ⟨_, hf, _⟩ := bind_eq_ok h
    exact (fail_not_ok hf).elim
  rw [hm] at hmul
  simp only [lift, Std.bind_ok, hm, core.option.Option.and_then,
    core.num.Usize.checked_next_power_of_two.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.num.Usize.checked_next_power_of_two] at h
  split at h
  swap
  · simp only [core.option.Option.expect, ofOption, Std.bind_ok] at h
    obtain ⟨_, hf, _⟩ := bind_eq_ok h
    exact (fail_not_ok hf).elim
  rename_i hp
  simp only [core.option.Option.expect, ofOption, Std.bind_ok] at h
  obtain ⟨slots, hs, h⟩ := bind_eq_ok h
  obtain ⟨it0, hit0, h⟩ := bind_eq_ok h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit0
  cases Result.ok_injective hit0
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
  cases Result.ok_injective hiter
  set cap := core.cmp.impls.OrdUsize.max (Usize.ofNatCore z.val.nextPowerOfTwo hp) 16#usize
  have hsp := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 cap rfl
  rw [hs, WP.spec_ok] at hsp
  have hslotsLen : slots.val.length = cap.val := by rw [hsp.1, List.length_replicate]
  have hlenEq : tbl.val.length = cap.val := (table_loop_length cap _ slots tbl h).trans hslotsLen
  have hpos : 0 < cap.val := by omega
  have hpowCap : cap.val.isPowerOfTwo := by rw [← hlenEq]; exact hpow
  have hpref0 : TablePrefixOK (slots.val.map (·.val)) (hashes.val.map (·.val)) 0 := by
    refine ⟨by rw [List.length_map, hslotsLen]; exact hpos, ?_, ?_, fun _ hi => by omega, fun _ _ hi => by omega⟩
    · intro s hs0 hne
      exfalso; apply hne
      simp only [hsp.1, List.map_replicate, List.getElem_replicate]; rfl
    · intro s₁ _ h₁ _ hne
      exfalso; apply hne
      simp only [hsp.1, List.map_replicate, List.getElem_replicate]; rfl
  exact table_loop0_spec hashes cap hpos hpowCap _ slots tbl rfl rfl (Nat.zero_le _) hslotsLen hpref0 h
/-- Fresh `write_hints_fresh`: writes `HINTS` and `HINT_TABLE` satisfying `BaseHintTableOK` and
`IndexIntegrity`'s `hintIds` validity clause. -/
def WriteHintsFreshSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (x0 x1 : flat.writer.Writer W)
    (nodeCount nameCount totalKeys : U32),
    Leap.Statement.SortUnstableByKeyLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    nodeCount.val = arenaLen input.t.scope.packed →
    nameCount.val = arenaLen input.env.names →
    totalKeys.val = hintKeys nodeCount.val nameCount.val →
    snapshot.encode.write_hints_fresh wi si x0 input nodeCount nameCount totalKeys =
      Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ hintWs tableWs : List U32,
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ HINTS - 1 → j ≠ HINT_TABLE - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 hintWs ∧
        secView d1 c1 (HINT_TABLE - 1) = secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 tableWs ∧
        hintWs.length % 2 = 0 ∧
        tableWs.length = totalKeys.val + 1 ∧
        ∀ (b : ByteArray) (dir : Directory) (V : ImageProjection),
          dir.countOf PACKED_NODES = nodeCount.val →
          dir.countOf NAMES = nameCount.val →
          dir.countOf HINTS = hintWs.length / 2 →
          dir.countOf HINT_TABLE = tableWs.length →
          (∀ j (hj : j < hintWs.length), u32At b dir HINTS j = some (hintWs[j]'hj).val) →
          (∀ j (hj : j < tableWs.length), u32At b dir HINT_TABLE j = some (tableWs[j]'hj).val) →
          (termList input.t.scope).map (·.bind nodeView) = V.nodes.toList.map some →
          V.keys.size = nameCount.val →
          BaseHintTableOK b dir V ∧
          ∃ ids, hintIds b dir = some ids ∧
            ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome


/-! ### 3. Proved assembly of `FreshWriterDecodes` from the section specs -/

theorem arena_cells_of_uncached {T : Type} [Leap.EndStatement.ArenaRecord T] {a : verified_arena.Arena T}
    (hu : ArenaUncachedMatches a) {i : Nat} (hi : i < arenaLen a) :
    ∃ x, arenaCell a i = some x :=
  let ⟨v, hv, _⟩ := hu i hi; ⟨v, hv⟩

theorem decodeAll_of_fn {α : Type} {dec : Nat → Option α} {xs : List α}
    (h : ∀ i (hi : i < xs.length), dec i = some xs[i]) :
    decodeAll dec xs.length = some xs.toArray := by
  unfold decodeAll
  have hm : (List.range xs.length).mapM dec = some xs := by
    have haux : ∀ k (hk : k ≤ xs.length), (List.range k).mapM dec = some (xs.take k) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.mapM_append, ih (by omega)]
        simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
          h k (by omega), Option.pure_def]
        rw [List.take_succ_eq_append_getElem (show k < xs.length by omega)]
    simpa [List.take_length] using haux xs.length (Nat.le_refl _)
  rw [hm]; rfl

theorem mapM_range_of_fn {α : Type} {f : Nat → Option α} {xs : List α}
    (h : ∀ i (hi : i < xs.length), f i = some xs[i]) :
    (List.range xs.length).mapM f = some xs := by
  have haux : ∀ k (hk : k ≤ xs.length), (List.range k).mapM f = some (xs.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
        h k (by omega), Option.pure_def]
      rw [List.take_succ_eq_append_getElem (show k < xs.length by omega)]
  simpa [List.take_length] using haux xs.length (Nat.le_refl _)

private theorem u32Slice_of_drop {b : ByteArray} {dir : Directory} {sec width n : Nat}
    {ws : List U32} (hsec : ∀ j (hj : j < ws.length), u32At b dir sec j = some (ws[j]'hj).val)
    (hhi : width * n ≤ (dir.hi sec - dir.lo sec) / 4)
    (hlen : ws.length = width * n) {i : Nat} (hi : i < n) :
    record b dir sec width i = some (wordsN ((ws.drop (width * i)).take width)) := by
  unfold record u32Slice
  have hle : i * width + width ≤ (dir.hi sec - dir.lo sec) / 4 := by
    have : i * width + width ≤ width * n := by nlinarith
    omega
  rw [ite_eq_left hle]
  have haux : ∀ k (hk : k ≤ width),
      (List.range k).mapM (fun j => u32At b dir sec (i * width + j)) =
      some (wordsN ((ws.drop (width * i)).take k)) := by
    intro k
    induction k with
    | zero => intro _; simp [wordsN]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      have hidx : i * width + k < ws.length := by rw [hlen]; nlinarith
      have hidx' : width * i + k < ws.length := by rw [Nat.mul_comm]; exact hidx
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
        hsec _ hidx, Option.pure_def]
      have htake : (ws.drop (width * i)).take (k + 1) =
          (ws.drop (width * i)).take k ++ [ws[width * i + k]'hidx'] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_drop]
      have heq_idx : i * width + k = width * i + k := by rw [Nat.mul_comm]
      simp only [htake, wordsN, List.map_append, List.map_singleton, heq_idx]
  exact haux width (Nat.le_refl _)

theorem nodup_of_inj_get {α : Type} {xs : List α}
    (hinj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j) :
    xs.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  exact Fin.ext (hinj i j hi hj heq)

theorem attach_map_getElem {n : Nat} {α : Type}
    (f : {i : Nat // i ∈ List.range n} → α) (i : Nat) (hi : i < n) :
    ((List.range n).attach.map f)[i]'(by simp; exact hi) = f ⟨i, List.mem_range.mpr hi⟩ := by
  simp

private theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem writer_successful_result {W A E : Type} (r : core.result.Result A E)
    {next : Result (core.result.Result W E)} {out : W}
    (run : next = Result.ok (.Ok out))
    (refused : ∀ e, r = .Err e → next = Result.ok (.Err e)) :
    ∃ value, r = .Ok value := by
  cases r with
  | Ok value => exact ⟨value, rfl⟩
  | Err failure => exact absurd (Result.ok_injective ((refused failure rfl).symm.trans run)) (by simp)

theorem writer_hint_keys {nodeCount nameCount kSum totalKeys : U32}
    {oSum oTot : Option U32}
    (hoSum : lift (U32.checked_add nodeCount nameCount) = Result.ok oSum)
    (hkSum : core.option.Option.expect oSum (toStr "hint index exhausted") = Result.ok kSum)
    (hoTot : lift (U32.checked_add kSum 1#u32) = Result.ok oTot)
    (htotalKeys : core.option.Option.expect oTot (toStr "hint index exhausted") = Result.ok totalKeys) :
  totalKeys.val = hintKeys nodeCount.val nameCount.val := by
  have hs1 : kSum.val = nodeCount.val + nameCount.val := by
    unfold core.option.Option.expect at hkSum
    cases oSum with
    | none => simp at hkSum
    | some v =>
      cases Result.ok_injective hkSum
      have h := Result.ok_injective hoSum
      have hsp := core.num.checked_add_UScalar_bv_spec nodeCount nameCount
      rw [show core.num.checked_add_UScalar nodeCount nameCount = some kSum from h] at hsp
      exact hsp.2.1
  unfold core.option.Option.expect at htotalKeys
  cases oTot with
  | none => simp at htotalKeys
  | some v =>
    cases Result.ok_injective htotalKeys
    have h := Result.ok_injective hoTot
    have hsp := core.num.checked_add_UScalar_bv_spec kSum 1#u32
    rw [show core.num.checked_add_UScalar kSum 1#u32 = some totalKeys from h] at hsp
    have h1v : (1#u32 : U32).val = 1 := U32.ofNatCore_val_eq _
    simp [hintKeys, hsp.2.1, hs1, h1v]

private theorem written_prefix_sections (views : Nat → Nat → List U8) (payload : Nat → List U8)
    (count : Nat) (empty : ∀ j, views 0 j = List.nil)
    (write : ∀ i, i < count → views (i + 1) i = views i i ++ payload i)
    (frame : ∀ i, i < count → ∀ j, j ≠ i → views (i + 1) j = views i j) :
    ∀ j, j < count → views count j = payload j := by
  have invariant : ∀ i, i ≤ count → ∀ j, views i j = if j < i then payload j else List.nil := by
    intro i
    induction i with
    | zero =>
      intro hi j
      simp only [Nat.not_lt_zero, ↓reduceIte, empty]
    | succ i ih =>
      intro hi j
      have step : i < count := hi
      by_cases same : j = i
      · subst j
        rw [write i step, ih (by omega) i, ite_eq_right (Nat.lt_irrefl i), List.nil_append,
          ite_eq_left (Nat.lt_succ_self i)]
      · rw [frame i step j same, ih (by omega) j]
        have lt : j < i + 1 ↔ j < i := by omega
        simp only [lt]
  intro j hj
  rw [invariant count le_rfl j, ite_eq_left hj]

private theorem written_first_eight_sections
    {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : Nat → List U8}
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : List U8}
    (write₁ : v₁ 0 = List.nil ++ p₀)
    (write₂ : v₂ 1 = v₁ 1 ++ p₁)
    (write₃ : v₃ 2 = v₂ 2 ++ p₂)
    (write₄ : v₄ 3 = v₃ 3 ++ p₃)
    (write₅ : v₅ 4 = v₄ 4 ++ p₄)
    (write₆ : v₆ 5 = v₅ 5 ++ p₅)
    (write₇ : v₇ 6 = v₆ 6 ++ p₆)
    (write₈ : v₈ 7 = v₇ 7 ++ p₇)
    (frame₁ : ∀ j, j ≠ 0 → v₁ j = List.nil)
    (frame₂ : ∀ j, j ≠ 1 → v₂ j = v₁ j)
    (frame₃ : ∀ j, j ≠ 2 → v₃ j = v₂ j)
    (frame₄ : ∀ j, j ≠ 3 → v₄ j = v₃ j)
    (frame₅ : ∀ j, j ≠ 4 → v₅ j = v₄ j)
    (frame₆ : ∀ j, j ≠ 5 → v₆ j = v₅ j)
    (frame₇ : ∀ j, j ≠ 6 → v₇ j = v₆ j)
    (frame₈ : ∀ j, j ≠ 7 → v₈ j = v₇ j) :
    v₈ 0 = p₀ ∧ v₈ 1 = p₁ ∧ v₈ 2 = p₂ ∧ v₈ 3 = p₃ ∧
      v₈ 4 = p₄ ∧ v₈ 5 = p₅ ∧ v₈ 6 = p₆ ∧ v₈ 7 = p₇ := by
  let views : Nat → Nat → List U8 := fun i =>
    (#[Function.const Nat List.nil, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈][i]?).getD
      (Function.const Nat List.nil)
  let payload : Nat → List U8 := fun i => (#[p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇][i]?).getD List.nil
  have withinEight (i : Nat) (hi : i < 8) :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have readback : ∀ j, j < 8 → views 8 j = payload j := by
    apply written_prefix_sections views payload 8 (fun j => rfl)
    · intro i hi
      rcases withinEight i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact write₁
      · exact write₂
      · exact write₃
      · exact write₄
      · exact write₅
      · exact write₆
      · exact write₇
      · exact write₈
    · intro i hi j hne
      rcases withinEight i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact frame₁ j hne
      · exact frame₂ j hne
      · exact frame₃ j hne
      · exact frame₄ j hne
      · exact frame₅ j hne
      · exact frame₆ j hne
      · exact frame₇ j hne
      · exact frame₈ j hne
  exact ⟨readback 0 (by decide), readback 1 (by decide), readback 2 (by decide), readback 3 (by decide),
    readback 4 (by decide), readback 5 (by decide), readback 6 (by decide), readback 7 (by decide)⟩

theorem writtenSections
    {d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 dF : List (List U8)}
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 cF : List U8}
    {packedBytes extraBytes levelArgs masks natBytes stringBytes levelBytes nameBytes declBytes
      wordBytes poolBytes hintBytes hintTable levelTable nameTable displayTable declIndex
      freeNames freeBounds bootstrapBytes : List U8}
    (hv1 : ∀ j, j ≠ PACKED_NODES - 1 → secView d1 c1 j = secView List.nil List.nil j)
    (hs1 : secView d1 c1 (PACKED_NODES - 1) = secView List.nil List.nil (PACKED_NODES - 1) ++ packedBytes)
    (hv2 : ∀ j, j ≠ EXTRA - 1 → secView d2 c2 j = secView d1 c1 j)
    (hs2 : secView d2 c2 (EXTRA - 1) = secView d1 c1 (EXTRA - 1) ++ extraBytes)
    (hv3 : ∀ j, j ≠ LEVEL_ARGS - 1 → secView d3 c3 j = secView d2 c2 j)
    (hs3 : secView d3 c3 (LEVEL_ARGS - 1) = secView d2 c2 (LEVEL_ARGS - 1) ++ levelArgs)
    (hv4 : ∀ j, j ≠ WIDE_MASKS - 1 → secView d4 c4 j = secView d3 c3 j)
    (hs4 : secView d4 c4 (WIDE_MASKS - 1) = secView d3 c3 (WIDE_MASKS - 1) ++ masks)
    (hv5 : ∀ j, j ≠ NATS - 1 → secView d5 c5 j = secView d4 c4 j)
    (hs5 : secView d5 c5 (NATS - 1) = secView d4 c4 (NATS - 1) ++ natBytes)
    (hv6 : ∀ j, j ≠ STRS - 1 → secView d6 c6 j = secView d5 c5 j)
    (hs6 : secView d6 c6 (STRS - 1) = secView d5 c5 (STRS - 1) ++ stringBytes)
    (hv7 : ∀ j, j ≠ LEVELS - 1 → secView d7 c7 j = secView d6 c6 j)
    (hs7 : secView d7 c7 (LEVELS - 1) = secView d6 c6 (LEVELS - 1) ++ levelBytes)
    (hv8 : ∀ j, j ≠ NAMES - 1 → secView d8 c8 j = secView d7 c7 j)
    (hs8 : secView d8 c8 (NAMES - 1) = secView d7 c7 (NAMES - 1) ++ nameBytes)
    (hv9 : ∀ j, secView d9 c9 j =
      if j = flat.DECLS.val - 1 then secView d8 c8 j ++ declBytes else secView d8 c8 j)
    (hv10 : ∀ j, secView d10 c10 j =
      if j = flat.WORDS.val - 1 then secView d9 c9 j ++ wordBytes else secView d9 c9 j)
    (hv11 : ∀ j, secView d11 c11 j =
      if j = flat.BYTES.val - 1 then secView d10 c10 j ++ poolBytes else secView d10 c10 j)
    (hv12 : ∀ j, j ≠ HINTS - 1 → j ≠ HINT_TABLE - 1 → secView d12 c12 j = secView d11 c11 j)
    (hs12a : secView d12 c12 (HINTS - 1) = secView d11 c11 (HINTS - 1) ++ hintBytes)
    (hs12b : secView d12 c12 (HINT_TABLE - 1) = secView d11 c11 (HINT_TABLE - 1) ++ hintTable)
    (hv13 : ∀ j, secView d13 c13 j =
      if j = flat.LEVEL_TABLE.val - 1 then secView d12 c12 j ++ levelTable else secView d12 c12 j)
    (hv14 : ∀ j, secView d14 c14 j =
      if j = flat.NAME_TABLE.val - 1 then secView d13 c13 j ++ nameTable else secView d13 c13 j)
    (hv15 : ∀ j, secView d15 c15 j =
      if j = flat.DISPLAY_TABLE.val - 1 then secView d14 c14 j ++ displayTable else secView d14 c14 j)
    (hv16 : ∀ j, secView d16 c16 j =
      if j = flat.DECL_INDEX.val - 1 then secView d15 c15 j ++ declIndex else secView d15 c15 j)
    (hv17 : ∀ j, secView d17 c17 j =
      if j = flat.FREE_NAMES.val - 1 then secView d16 c16 j ++ freeNames else secView d16 c16 j)
    (hv18 : ∀ j, secView d18 c18 j =
      if j = flat.FREE_BOUNDS.val - 1 then secView d17 c17 j ++ freeBounds else secView d17 c17 j)
    (hv19 : ∀ j, secView dF cF j =
      if j = flat.BOOTSTRAP.val - 1 then secView d18 c18 j ++ bootstrapBytes else secView d18 c18 j)
    (hsec : ∀ j < 20, (closedSecs dF cF).getD j List.nil = secView dF cF j) :
    (closedSecs dF cF).getD (PACKED_NODES - 1) List.nil = packedBytes ∧
    (closedSecs dF cF).getD (EXTRA - 1) List.nil = extraBytes ∧
    (closedSecs dF cF).getD (LEVEL_ARGS - 1) List.nil = levelArgs ∧
    (closedSecs dF cF).getD (WIDE_MASKS - 1) List.nil = masks ∧
    (closedSecs dF cF).getD (NATS - 1) List.nil = natBytes ∧
    (closedSecs dF cF).getD (STRS - 1) List.nil = stringBytes ∧
    (closedSecs dF cF).getD (LEVELS - 1) List.nil = levelBytes ∧
    (closedSecs dF cF).getD (NAMES - 1) List.nil = nameBytes ∧
    (closedSecs dF cF).getD (DECLS - 1) List.nil = declBytes ∧
    (closedSecs dF cF).getD (WORDS - 1) List.nil = wordBytes ∧
    (closedSecs dF cF).getD (BYTES - 1) List.nil = poolBytes ∧
    (closedSecs dF cF).getD (HINTS - 1) List.nil = hintBytes ∧
    (closedSecs dF cF).getD (HINT_TABLE - 1) List.nil = hintTable ∧
    (closedSecs dF cF).getD (LEVEL_TABLE - 1) List.nil = levelTable ∧
    (closedSecs dF cF).getD (NAME_TABLE - 1) List.nil = nameTable ∧
    (closedSecs dF cF).getD (DISPLAY_TABLE - 1) List.nil = displayTable ∧
    (closedSecs dF cF).getD (DECL_INDEX - 1) List.nil = declIndex ∧
    (closedSecs dF cF).getD (FREE_NAMES - 1) List.nil = freeNames ∧
    (closedSecs dF cF).getD (FREE_BOUNDS - 1) List.nil = freeBounds ∧
    (closedSecs dF cF).getD (BOOTSTRAP - 1) List.nil = bootstrapBytes := by
  -- Exact bytes of every section 0..19 in `closedSecs dF cF`
  have hv_all : ∀ j,
      secView dF cF j =
        if j = 19 then secView d18 c18 19 ++ bootstrapBytes
        else if j = 18 then secView d17 c17 18 ++ freeBounds
        else if j = 17 then secView d16 c16 17 ++ freeNames
        else if j = 16 then secView d15 c15 16 ++ declIndex
        else if j = 15 then secView d14 c14 15 ++ displayTable
        else if j = 14 then secView d13 c13 14 ++ nameTable
        else if j = 13 then secView d12 c12 13 ++ levelTable
        else secView d12 c12 j := by
    intro j
    by_cases h19 : j = 19
    · subst h19; simp only [hv19 19, sec_BOOTSTRAP_val, ↓reduceIte]
    rw [hv19 j, sec_BOOTSTRAP_val, ite_eq_right h19, ite_eq_right h19]
    by_cases h18 : j = 18
    · subst h18; simp only [hv18 18, sec_FREE_BOUNDS_val, ↓reduceIte]
    rw [hv18 j, sec_FREE_BOUNDS_val, ite_eq_right h18, ite_eq_right h18]
    by_cases h17 : j = 17
    · subst h17; simp only [hv17 17, sec_FREE_NAMES_val, ↓reduceIte]
    rw [hv17 j, sec_FREE_NAMES_val, ite_eq_right h17, ite_eq_right h17]
    by_cases h16 : j = 16
    · subst h16; simp only [hv16 16, sec_DECL_INDEX_val, ↓reduceIte]
    rw [hv16 j, sec_DECL_INDEX_val, ite_eq_right h16, ite_eq_right h16]
    by_cases h15 : j = 15
    · subst h15; simp only [hv15 15, sec_DISPLAY_TABLE_val, ↓reduceIte]
    rw [hv15 j, sec_DISPLAY_TABLE_val, ite_eq_right h15, ite_eq_right h15]
    by_cases h14 : j = 14
    · subst h14; simp only [hv14 14, sec_NAME_TABLE_val, ↓reduceIte]
    rw [hv14 j, sec_NAME_TABLE_val, ite_eq_right h14, ite_eq_right h14]
    by_cases h13 : j = 13
    · subst h13; simp only [hv13 13, sec_LEVEL_TABLE_val, ↓reduceIte]
    rw [hv13 j, sec_LEVEL_TABLE_val, ite_eq_right h13, ite_eq_right h13]
  have hv_lo : ∀ j, j < 11 → secView d12 c12 j =
      if j = 10 then secView d10 c10 10 ++ poolBytes
      else if j = 9 then secView d9 c9 9 ++ wordBytes
      else if j = 8 then secView d8 c8 8 ++ declBytes
      else secView d8 c8 j := by
    intro j hj
    rw [hv12 j (by simp [HINTS]; omega) (by simp [HINT_TABLE]; omega)]
    by_cases h10 : j = 10
    · subst h10; simp only [hv11 10, sec_BYTES_val, ↓reduceIte]
    rw [hv11 j, sec_BYTES_val, ite_eq_right h10, ite_eq_right h10]
    by_cases h9' : j = 9
    · subst h9'; simp only [hv10 9, sec_WORDS_val, ↓reduceIte]
    rw [hv10 j, sec_WORDS_val, ite_eq_right h9', ite_eq_right h9']
    by_cases h8' : j = 8
    · subst h8'; simp only [hv9 8, sec_DECLS_val, ↓reduceIte]
    rw [hv9 j, sec_DECLS_val, ite_eq_right h8', ite_eq_right h8']
  have hsec_empty_up_to_8 : ∀ j, 8 ≤ j → secView d8 c8 j = List.nil := by
    intro j hj
    rw [hv8 j (by simp [NAMES]; omega), hv7 j (by simp [LEVELS]; omega),
      hv6 j (by simp [STRS]; omega), hv5 j (by simp [NATS]; omega),
      hv4 j (by simp [WIDE_MASKS]; omega), hv3 j (by simp [LEVEL_ARGS]; omega),
      hv2 j (by simp [EXTRA]; omega), hv1 j (by simp [PACKED_NODES]; omega), secView_nil]
  have hsec_empty_up_to_12 : ∀ j, 13 ≤ j → secView d12 c12 j = List.nil := by
    intro j hj
    rw [hv12 j (by simp [HINTS]; omega) (by simp [HINT_TABLE]; omega), hv11 j, hv10 j, hv9 j]
    simp only [sec_BYTES_val, sec_WORDS_val, sec_DECLS_val,
      show j ≠ 10 by omega, show j ≠ 9 by omega, show j ≠ 8 by omega, ↓reduceIte]
    exact hsec_empty_up_to_8 j (by omega)
  have hF8 : ∀ j, j < 8 → (closedSecs dF cF).getD j List.nil = secView d8 c8 j := by
    intro j hj
    rw [hsec j (by omega), hv_all j]
    simp only [show j ≠ 19 by omega, show j ≠ 18 by omega, show j ≠ 17 by omega,
      show j ≠ 16 by omega, show j ≠ 15 by omega, show j ≠ 14 by omega, show j ≠ 13 by omega,
      ↓reduceIte]
    rw [hv_lo j (by omega)]
    simp only [show j ≠ 10 by omega, show j ≠ 9 by omega, show j ≠ 8 by omega, ↓reduceIte]
  obtain ⟨h0, h1Bytes, h2Bytes, h3Bytes, h4Bytes, h5Bytes, h6Bytes, h7Bytes⟩ :=
    written_first_eight_sections (by simpa only [show PACKED_NODES - 1 = 0 from rfl, secView_nil] using hs1) hs2 hs3 hs4 hs5 hs6 hs7 hs8
      (fun j hj => by simpa only [secView_nil] using hv1 j hj) hv2 hv3 hv4 hv5 hv6 hv7 hv8
  have hsec0 : (closedSecs dF cF).getD (PACKED_NODES - 1) List.nil = packedBytes :=
    (hF8 0 (by decide)).trans h0
  have hsec1 : (closedSecs dF cF).getD (EXTRA - 1) List.nil = extraBytes :=
    (hF8 1 (by decide)).trans h1Bytes
  have hsec2 : (closedSecs dF cF).getD (LEVEL_ARGS - 1) List.nil = levelArgs :=
    (hF8 2 (by decide)).trans h2Bytes
  have hsec3 : (closedSecs dF cF).getD (WIDE_MASKS - 1) List.nil = masks :=
    (hF8 3 (by decide)).trans h3Bytes
  have hsec4 : (closedSecs dF cF).getD (NATS - 1) List.nil = natBytes :=
    (hF8 4 (by decide)).trans h4Bytes
  have hsec5 : (closedSecs dF cF).getD (STRS - 1) List.nil = stringBytes :=
    (hF8 5 (by decide)).trans h5Bytes
  have hsec6 : (closedSecs dF cF).getD (LEVELS - 1) List.nil = levelBytes :=
    (hF8 6 (by decide)).trans h6Bytes
  have hsec7 : (closedSecs dF cF).getD (NAMES - 1) List.nil = nameBytes :=
    (hF8 7 (by decide)).trans h7Bytes
  have hsec8 : (closedSecs dF cF).getD (DECLS - 1) List.nil = declBytes := by
    rw [show DECLS - 1 = 8 from rfl, hsec 8 (by decide), hv_all 8]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hv_lo 8 (by decide), hsec_empty_up_to_8 8 (by omega), List.nil_append]
  have hsec9 : (closedSecs dF cF).getD (WORDS - 1) List.nil = wordBytes := by
    rw [show WORDS - 1 = 9 from rfl, hsec 9 (by decide), hv_all 9]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv_lo 9 (by decide), hv9 9, sec_DECLS_val,
      hsec_empty_up_to_8 9 (by omega), List.nil_append]
  have hsec10 : (closedSecs dF cF).getD (BYTES - 1) List.nil = poolBytes := by
    rw [show BYTES - 1 = 10 from rfl, hsec 10 (by decide), hv_all 10]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv_lo 10 (by decide), hv10 10, sec_WORDS_val,
      hv9 10, sec_DECLS_val, hsec_empty_up_to_8 10 (by omega), List.nil_append]
  have hsec11 : (closedSecs dF cF).getD (HINTS - 1) List.nil = hintBytes := by
    rw [show HINTS - 1 = 11 from rfl, hsec 11 (by decide), hv_all 11]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (11 : Nat) = HINTS - 1 from rfl, hs12a, hv11 _, hv10 _, hv9 _]
    simp only [HINTS, sec_BYTES_val, sec_WORDS_val, sec_DECLS_val, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte, hsec_empty_up_to_8 11 (by omega), List.nil_append]
  have hsec12 : (closedSecs dF cF).getD (HINT_TABLE - 1) List.nil = hintTable := by
    rw [show HINT_TABLE - 1 = 12 from rfl, hsec 12 (by decide), hv_all 12]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (12 : Nat) = HINT_TABLE - 1 from rfl, hs12b, hv11 _, hv10 _, hv9 _]
    simp only [HINT_TABLE, sec_BYTES_val, sec_WORDS_val, sec_DECLS_val, Nat.reduceSub, Nat.reduceEqDiff,
      ↓reduceIte, hsec_empty_up_to_8 12 (by omega), List.nil_append]
  have hsec13 : (closedSecs dF cF).getD (LEVEL_TABLE - 1) List.nil = levelTable := by
    rw [show LEVEL_TABLE - 1 = 13 from rfl, hsec 13 (by decide), hv_all 13]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hsec_empty_up_to_12 13 (by omega), List.nil_append]
  have hsec14 : (closedSecs dF cF).getD (NAME_TABLE - 1) List.nil = nameTable := by
    rw [show NAME_TABLE - 1 = 14 from rfl, hsec 14 (by decide), hv_all 14]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv13 14, sec_LEVEL_TABLE_val,
      hsec_empty_up_to_12 14 (by omega), List.nil_append]
  have hsec15 : (closedSecs dF cF).getD (DISPLAY_TABLE - 1) List.nil = displayTable := by
    rw [show DISPLAY_TABLE - 1 = 15 from rfl, hsec 15 (by decide), hv_all 15]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv14 15, sec_NAME_TABLE_val, hv13 15,
      sec_LEVEL_TABLE_val, hsec_empty_up_to_12 15 (by omega), List.nil_append]
  have hsec16 : (closedSecs dF cF).getD (DECL_INDEX - 1) List.nil = declIndex := by
    rw [show DECL_INDEX - 1 = 16 from rfl, hsec 16 (by decide), hv_all 16]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv15 16, sec_DISPLAY_TABLE_val, hv14 16,
      sec_NAME_TABLE_val, hv13 16, sec_LEVEL_TABLE_val, hsec_empty_up_to_12 16 (by omega), List.nil_append]
  have hsec17 : (closedSecs dF cF).getD (FREE_NAMES - 1) List.nil = freeNames := by
    rw [show FREE_NAMES - 1 = 17 from rfl, hsec 17 (by decide), hv_all 17]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv16 17, sec_DECL_INDEX_val, hv15 17,
      sec_DISPLAY_TABLE_val, hv14 17, sec_NAME_TABLE_val, hv13 17, sec_LEVEL_TABLE_val,
      hsec_empty_up_to_12 17 (by omega), List.nil_append]
  have hsec18 : (closedSecs dF cF).getD (FREE_BOUNDS - 1) List.nil = freeBounds := by
    rw [show FREE_BOUNDS - 1 = 18 from rfl, hsec 18 (by decide), hv_all 18]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv17 18, sec_FREE_NAMES_val, hv16 18,
      sec_DECL_INDEX_val, hv15 18, sec_DISPLAY_TABLE_val, hv14 18, sec_NAME_TABLE_val,
      hv13 18, sec_LEVEL_TABLE_val, hsec_empty_up_to_12 18 (by omega), List.nil_append]
  have hsec19 : (closedSecs dF cF).getD (BOOTSTRAP - 1) List.nil = bootstrapBytes := by
    rw [show BOOTSTRAP - 1 = 19 from rfl, hsec 19 (by decide), hv_all 19]
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, hv18 19, sec_FREE_BOUNDS_val, hv17 19, sec_FREE_NAMES_val,
      hv16 19, sec_DECL_INDEX_val, hv15 19, sec_DISPLAY_TABLE_val, hv14 19, sec_NAME_TABLE_val,
      hv13 19, sec_LEVEL_TABLE_val, hsec_empty_up_to_12 19 (by omega), List.nil_append]
  exact ⟨hsec0, hsec1, hsec2, hsec3, hsec4, hsec5, hsec6, hsec7, hsec8, hsec9, hsec10, hsec11, hsec12, hsec13, hsec14, hsec15, hsec16, hsec17, hsec18, hsec19⟩

theorem writtenSection32 {fp : U64} {source : U64 × U64} {c : U64}
    {secs : List (List U8)} {B : ByteArray} {dir : Directory} {id stride count : Nat}
    {ws : List U32}
    (bytes : B = bytesOfL (streamOf fp source c secs)) (directory : streamDir c.val secs = dir)
    (allSections : secs.length = 20) (size : (streamOf fp source c secs).length ≤ Usize.max)
    (first : 1 ≤ id) (last : id ≤ 20)
    (sectionBytes : secs.getD (id - 1) List.nil = leBytes32 ws)
    (width : widths.getD (id - 1) 0 = 4 * stride) (positive : 0 < stride)
    (length : ws.length = stride * count) :
    dir.countOf id = count ∧
      (∀ j (hj : j < ws.length), u32At B dir id j = some (ws[j]'hj).val) ∧
      (dir.hi id - dir.lo id) / 4 = ws.length := by
  have sectionLength : (leBytes32 ws).length = widths.getD (id - 1) 0 * count := by
    rw [leBytes32_length, length, width, Nat.mul_assoc]
  have divides : (leBytes32 ws).length % widths.getD (id - 1) 0 = 0 := by
    rw [sectionLength, Nat.mul_mod_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [← directory, streamDir_count _ _ _ first last, sectionBytes, sectionLength,
      Nat.mul_div_cancel_left _ (by rw [width]; omega)]
  · intro j hj
    rw [bytes, ← directory]
    exact u32At_sec allSections size first last sectionBytes divides hj
  · rw [← directory, streamDir_lo _ _ _ first last,
      streamDir_hi _ _ _ first last (sectionBytes ▸ divides), sectionBytes, leBytes32_length]
    omega

theorem writtenSection64 {fp : U64} {source : U64 × U64} {c : U64}
    {secs : List (List U8)} {B : ByteArray} {dir : Directory} {id : Nat} {ws : List U64}
    (bytes : B = bytesOfL (streamOf fp source c secs)) (directory : streamDir c.val secs = dir)
    (allSections : secs.length = 20) (size : (streamOf fp source c secs).length ≤ Usize.max)
    (first : 1 ≤ id) (last : id ≤ 20)
    (sectionBytes : secs.getD (id - 1) List.nil = leBytes64 ws)
    (width : widths.getD (id - 1) 0 = 8) :
    dir.countOf id = ws.length ∧
      ∀ j (hj : j < ws.length), u64At B dir id j = some (ws[j]'hj).val := by
  refine ⟨?_, ?_⟩
  · rw [← directory, streamDir_count _ _ _ first last, sectionBytes, leBytes64_length, width]
    omega
  · intro j hj
    rw [bytes, ← directory]
    exact u64At_sec allSections size first last sectionBytes (by rw [leBytes64_length, width]; omega) hj

theorem decodeAll_indexed {A : Type} {n : Nat} {dec : Nat → Option A}
    (value : ∀ i, i < n → A) (decode : ∀ i (hi : i < n), dec i = some (value i hi)) :
    decodeAll dec n = some ((List.range n).attach.map
      (fun ⟨i, hi⟩ => value i (List.mem_range.mp hi))).toArray := by
  let values := (List.range n).attach.map (fun ⟨i, hi⟩ => value i (List.mem_range.mp hi))
  have length : values.length = n := by simp [values]
  have run : decodeAll dec values.length = some values.toArray := by
    apply decodeAll_of_fn
    intro i hi
    have within : i < n := length ▸ hi
    exact (decode i within).trans (congrArg some
      (attach_map_getElem (fun ⟨j, hj⟩ => value j (List.mem_range.mp hj)) i within)).symm
  exact (congrArg (decodeAll dec) length.symm).trans run

theorem writerPairsRead {B : ByteArray} {dir : Directory} {id : Nat} {ws : List U32}
    {pairs : List (Nat × Nat)}
    (count : dir.countOf id = pairs.length)
    (length : ws.length = 2 * pairs.length)
    (read : ∀ j (hj : j < ws.length), u32At B dir id j = some (ws[j]'hj).val)
    (values : ∀ k (hk : k < pairs.length) (h₁ : 2 * k < ws.length) (h₂ : 2 * k + 1 < ws.length),
      (ws[2 * k]'h₁).val = pairs[k].1 ∧ (ws[2 * k + 1]'h₂).val = pairs[k].2) :
    (List.range (dir.countOf id)).mapM
      (fun k => do
        let first ← u32At B dir id (2 * k)
        let second ← u32At B dir id (2 * k + 1)
        pure (first, second)) = some pairs := by
  rw [count]
  apply mapM_range_of_fn
  intro k hk
  rw [read (2 * k) (by omega), read (2 * k + 1) (by omega)]
  obtain ⟨first, second⟩ := values k hk (by omega) (by omega)
  simp [first, second]

private theorem writerArenaRows {T A : Type} [Leap.EndStatement.ArenaRecord T]
    {arena : verified_arena.Arena T} {n : Nat} {project : Option T → Option A}
    (length : arenaLen arena = n) (value : ∀ i, i < n → A)
    (source : ∀ i (hi : i < n), project (arenaCell arena i) = some (value i hi)) :
    (arenaList arena).map project =
      ((List.range n).attach.map (fun row => value row.val (List.mem_range.mp row.property))).map some := by
  apply List.ext_getElem (by simp [arenaList, length])
  intro i hi keyBound
  have within : i < n := by simpa [arenaList, length] using hi
  rw [List.getElem_map (f := some),
    attach_map_getElem (fun row => value row.val (List.mem_range.mp row.property)) i within]
  simpa only [arenaList, List.getElem_map, List.getElem_range] using source i within

private theorem writerLevelRows (input : parse.Input)
    (present : ∀ i, i < arenaLen input.t.u.levels → ∃ u, arenaCell input.t.u.levels i = some u) :
    (arenaList input.t.u.levels).map (·.map levelView) =
      ((List.range (arenaLen input.t.u.levels)).attach.map
        (fun ⟨i, hi⟩ => levelView (present i (List.mem_range.mp hi)).choose)).map some := by
  apply writerArenaRows rfl (fun i hi => levelView (present i hi).choose)
  intro i hi
  exact congrArg (Option.map levelView) (present i hi).choose_spec

theorem writerDeclRows {B : ByteArray} {dir : Directory} {es : List (U32 × env.Decl)}
    (count : dir.countOf DECLS = es.length)
    (hdecodeD : ∀ i (hi : i < es.length), ∃ row,
      decodeDecl B dir i = some (es[i].1.val, row) ∧
        declK row = some { es[i].2 with «name» := es[i].1 }) :
    ∃ declPairs : Array (Nat × RowView Nat),
      decodeAll (decodeDecl B dir) (dir.countOf DECLS) = some declPairs ∧
      ∃ size : (declPairs.map Prod.snd).size = es.length,
        ∀ i (hi : i < es.length),
          declK ((declPairs.map Prod.snd)[i]'(size.symm ▸ hi)) =
            some { es[i].2 with «name» := es[i].1 } ∧
          ((declPairs.map Prod.snd)[i]'(size.symm ▸ hi)).name = es[i].1.val := by
  let declPairs : List (Nat × RowView Nat) :=
    (List.range es.length).attach.map fun ⟨i, hi⟩ => ((es[i]'(List.mem_range.mp hi)).1.val, (hdecodeD i (List.mem_range.mp hi)).choose)
  have hdpLen : declPairs.length = es.length := by simp [declPairs]
  have hdecAllDecls : decodeAll (decodeDecl B dir) (dir.countOf DECLS) = some declPairs.toArray := by
    rw [count]
    exact decodeAll_indexed (fun i hi => ((es[i]'hi).1.val, (hdecodeD i hi).choose))
      (fun i hi => (hdecodeD i hi).choose_spec.1)
  let declArr : Array (RowView Nat) := declPairs.toArray.map (·.2)
  have hdeclSize : declArr.size = es.length := by simp [declArr, hdpLen]
  have hdeclK : ∀ i (hi : i < es.length),
      declK (declArr[i]'(by omega)) = some { es[i].2 with «name» := es[i].1 } ∧
      (declArr[i]'(by omega)).name = es[i].1.val := by
    intro i hi
    have hget : declArr[i]'(by omega) = (hdecodeD i hi).choose := by simp only [declArr, Array.getElem_map, List.getElem_toArray]; exact congrArg Prod.snd (attach_map_getElem _ i hi)
    rw [hget]
    have hk := (hdecodeD i hi).choose_spec.2
    refine ⟨hk, ?_⟩
    have hv := declK_some hk
    have := congrArg (fun r : RowView Nat => r.name) hv
    simpa [declV] using this.symm
  exact ⟨declPairs.toArray, hdecAllDecls, hdeclSize, hdeclK⟩

private theorem writerDeclNames {es : List (U32 × env.Decl)} {decls : Array (RowView Nat)}
    (size : decls.size = es.length)
    (rowName : ∀ i (hi : i < es.length),
      (decls[i]'(size.symm ▸ hi)).name = es[i].1.val) :
    decls.toList.map (·.name) = es.map (·.1.val) := by
  refine List.ext_getElem (by simp [size]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map, Array.getElem_toList]
  exact rowName i (by simp only [List.length_map] at hi₂; exact hi₂)

theorem writerDeclOrder {es : List (U32 × env.Decl)} {decls : Array (RowView Nat)}
    (size : decls.size = es.length)
    (ascending : (es.map fun e => e.1.val).Pairwise (· < ·))
    (rowName : ∀ i (hi : i < es.length),
      (decls[i]'(size.symm ▸ hi)).name = es[i].1.val) :
    decls.toList.Pairwise (fun left right => left.name < right.name) :=
  List.pairwise_map.mp (writerDeclNames size rowName ▸ ascending)

theorem writerDeclIndex {B : ByteArray} {dir : Directory} {count : Nat}
    {es : List (U32 × env.Decl)} {decls : Array (RowView Nat)} {words : List U32}
    (directoryCount : dir.countOf DECL_INDEX = count)
    (length : words.length = count)
    (written : wordsN words = idxAfter (List.replicate count 0) 0 es)
    (read : ∀ i (hi : i < words.length), u32At B dir DECL_INDEX i = some (words[i]'hi).val)
    (unique : (es.map (·.1.val)).Nodup)
    (keys : ∀ e ∈ es, e.1.val < count)
    (size : decls.size = es.length)
    (rowName : ∀ i (hi : i < es.length),
      (decls[i]'(size.symm ▸ hi)).name = es[i].1.val) :
    (∀ row ∈ decls, row.name < dir.countOf DECL_INDEX) ∧
      ∀ k < dir.countOf DECL_INDEX, u32At B dir DECL_INDEX k = some (declIndexWord decls k) := by
  constructor
  · intro row member
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp member
    have entry : j < es.length := size ▸ hj
    rw [directoryCount, rowName j entry]
    exact keys es[j] (List.getElem_mem entry)
  · intro k hk
    have within : k < count := directoryCount ▸ hk
    have word : k < words.length := length.symm ▸ within
    have index : (wordsN words)[k]? = some (words[k]'word).val := by
      simp only [wordsN, List.getElem?_map, List.getElem?_eq_getElem word, Option.map_some]
    rw [written, idxAfter_get es _ 0 unique
      (fun e he => by simpa only [List.length_replicate] using keys e he) k] at index
    have find : es.findIdx? (fun e => decide (e.1.val = k)) = decls.findIdx? (·.name = k) := by
      have toList : decls.findIdx? (·.name = k) =
          decls.toList.findIdx? (fun row => decide (row.name = k)) := by
        cases decls
        simp
      calc
        _ = (es.map (·.1.val)).findIdx? (fun n => decide (n = k)) := (List.findIdx?_map (p := fun n => decide (n = k))).symm
        _ = (decls.toList.map (·.name)).findIdx? (fun n => decide (n = k)) :=
          congrArg (List.findIdx? (fun n => decide (n = k))) (writerDeclNames size rowName).symm
        _ = _ := (List.findIdx?_map (p := fun n => decide (n = k))).trans toList.symm
    rw [read k word]
    unfold declIndexWord
    rw [← find]
    cases run : es.findIdx? (fun e => decide (e.1.val = k)) with
    | some j => rw [run] at index; simpa using index.symm
    | none => rw [run] at index; simp [within] at index; exact congrArg some index

theorem writerDeclLookup (input : parse.Input) (hok : WriterStoreOK input)
    {es : List (U32 × env.Decl)} {decls : Array (RowView Nat)} (hdeclSize : decls.size = es.length)
    (hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none))
    (hdeclK : ∀ i (hi : i < es.length),
      declK (decls[i]'(hdeclSize.symm ▸ hi)) = some { es[i].2 with «name» := es[i].1 } ∧
      (decls[i]'(hdeclSize.symm ▸ hi)).name = es[i].1.val) :
    ∀ k : U32, observe (lookupDeclInMap input.env.decls k) =
      match decls.find? (·.name = k.val) with
      | some row => match declK row with | some d => .present d | none => .nonreturn
      | none => .absent := by
  intro k
  cases hfd : decls.find? (·.name = k.val) with
  | none =>
    have hnot : ∀ d, (k, d) ∉ es := by
      intro d hd
      obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd
      have hnone := Array.find?_eq_none.mp hfd (decls[j]'(by simp [hdeclSize]; exact hj))
        (Array.getElem_mem _)
      have hn := (hdeclK j hj).2
      rw [hjd] at hn
      simp [hn] at hnone
    rw [(hlook k).2 hnot]; rfl
  | some row =>
    have hmem := Array.mem_of_find?_eq_some hfd
    have hnm : row.name = k.val := by simpa using Array.find?_some hfd
    obtain ⟨j, hj, hrow⟩ := Array.mem_iff_getElem.mp hmem
    subst hrow
    have hje : j < es.length := by simp [hdeclSize] at hj; exact hj
    obtain ⟨hdk, hdn⟩ := hdeclK j hje
    have hkeq' : es[j].1 = k := UScalar.eq_of_val_eq (hdn.symm.trans hnm)
    have hlook' := (hlook k).1 es[j].2 (by rw [← hkeq']; exact List.getElem_mem hje)
    rw [hlook']; simp only [hdk]; rw [hkeq']
    have hnameEq : { es[j].2 with «name» := k } = es[j].2 := by
      have := hok.writerInput.keyName k es[j].2 hlook'
      cases hdd' : es[j].2
      simp only [hdd'] at this ⊢
      congr 1; exact this.symm
    rw [hnameEq]; rfl

private theorem writerPackedRecord {B : ByteArray} {dir : Directory}
    {store : scope_backend.Storage} {words : List U32}
    (read : ∀ j (hj : j < words.length), u32At B dir PACKED_NODES j = some (words[j]'hj).val)
    (range : (dir.hi PACKED_NODES - dir.lo PACKED_NODES) / 4 = words.length)
    (length : words.length = 4 * arenaLen store.packed)
    (raw : ∀ i < arenaLen store.packed, ∀ (p : scope_backend.PackedNode),
      arenaCell store.packed i = some p →
        ∃ ws, p.to_raw_words = Result.ok ws ∧ (words.drop (4 * i)).take 4 = ws.val) :
    ∀ i < arenaLen store.packed, ∀ (p : scope_backend.PackedNode) (ws : Array U32 4#usize),
      arenaCell store.packed i = some p → p.to_raw_words = Result.ok ws →
      record B dir PACKED_NODES 4 i = some (wordsN ws.val) := by
  intro i hi p ws cell encoded
  obtain ⟨encodedWords, run, contents⟩ := raw i hi p cell
  cases Result.ok_injective (run.symm.trans encoded)
  rw [← contents]
  exact u32Slice_of_drop read (by rw [range, length]) length hi

private theorem writerExtraRecord {B : ByteArray} {dir : Directory}
    {store : scope_backend.Storage} {words : List U32}
    (read : ∀ j (hj : j < words.length), u32At B dir EXTRA j = some (words[j]'hj).val)
    (range : (dir.hi EXTRA - dir.lo EXTRA) / 4 = words.length)
    (length : words.length = 2 * arenaLen store.extra)
    (raw : ∀ i < arenaLen store.extra, ∀ (pair : Array U32 2#usize),
      arenaCell store.extra i = some pair → (words.drop (2 * i)).take 2 = pair.val) :
    ∀ i < arenaLen store.extra, ∀ (pair : Array U32 2#usize),
      arenaCell store.extra i = some pair → record B dir EXTRA 2 i = some (wordsN pair.val) := by
  intro i hi pair cell
  rw [← raw i hi pair cell]
  exact u32Slice_of_drop read (by rw [range, length]) length hi

theorem writerProjectionRead {f : ImageFormat} {B : ByteArray} {dir : Directory}
    {keys : Array (KeyView Nat)} {display : Array String} {levels : Array (LevelView Nat)}
    {nodes : Array (NodeView Nat)} {metadata : Array WireMeta} {declPairs : Array (Nat × RowView Nat)}
    {bounds : List (Nat × Nat)} {bootBytes : List UInt8} {registry : Option RegistryProjection}
    (directory : loadDirectory f B = .ok dir)
    (keyRead : decodeAll (decodeName B dir) (dir.countOf NAMES) = some keys)
    (displayRead : decodeAll (decodeDisplay B dir) (dir.countOf NAMES) = some display)
    (levelRead : decodeAll (decodeLevel B dir) (dir.countOf LEVELS) = some levels)
    (natRead : ∃ values, decodeAll (decodeNat B dir) (dir.countOf NATS) = some values)
    (stringRead : ∃ values, decodeAll (decodeStr B dir) (dir.countOf STRS) = some values)
    (boundRead : freeBoundPairs B dir = some bounds)
    (boundsOK : freeBoundsOK (dir.countOf PACKED_NODES) bounds = true)
    (nodeRead : decodeAll (decodeNode B dir) (dir.countOf PACKED_NODES) = some nodes)
    (metaRead : decodeAll (decodeMeta B dir) (dir.countOf PACKED_NODES) = some metadata)
    (declRead : decodeAll (decodeDecl B dir) (dir.countOf DECLS) = some declPairs)
    (bootstrapRead : sectionBytes B dir BOOTSTRAP = some bootBytes)
    (registryRead : (if f.bootstrap then
      (decodeRegistry bootBytes (dir.countOf DECLS) (dir.countOf NAMES)).map some
      else if bootBytes = List.nil then some none else none) = some registry) :
    decodeProjection f B = some ⟨keys, display, levels, nodes, metadata, declPairs.map Prod.snd,
      dir.count, registry⟩ := by
  obtain ⟨nats, natsRead⟩ := natRead
  obtain ⟨strings, stringsRead⟩ := stringRead
  unfold decodeProjection
  rw [directory]
  simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, keyRead, displayRead, levelRead,
    natsRead, stringsRead, boundRead, boundsOK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nodeRead,
    metaRead, declRead, bootstrapRead]
  by_cases enabled : f.bootstrap = true
  · rw [ite_eq_left enabled] at registryRead ⊢
    rw [registryRead]
    rfl
  · rw [ite_eq_right enabled] at registryRead ⊢
    by_cases empty : bootBytes = List.nil
    · rw [ite_eq_left empty] at registryRead ⊢
      cases Option.some.inj registryRead
      rfl
    · rw [ite_eq_right empty] at registryRead
      cases registryRead

theorem mapM_some_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → List.Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil] at h
    cases Option.some.inj h; exact .nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact .cons hb (mapM_some_forall₂ hbs)

/-- Each element of a `decodeAll` decodes at its index. -/

theorem decodeAll_at {α : Type} {dec : Nat → Option α} {n : Nat} {arr : Array α}
    (h : decodeAll dec n = some arr) :
    arr.size = n ∧ ∀ i (hi : i < arr.size), dec i = some (arr[i]'hi) := by
  unfold decodeAll at h
  obtain ⟨l, hl, harr⟩ := Option.map_eq_some_iff.mp h
  subst harr
  have hf := mapM_some_forall₂ hl
  have hlen := hf.length_eq
  simp only [List.length_range] at hlen
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  have hi' : i < l.length := by simpa using hi
  have := (List.forall₂_iff_get.mp hf).2 i (by simp; omega) hi'
  simpa using this

theorem writerTableRead {K : Type} [DecidableEq K] {B : ByteArray} {dir : Directory}
    {id n : Nat} {dec : Nat → Option K} {hash : K → Nat} {tbl : alloc.vec.Vec U64}
    {hashes : alloc.vec.Vec U32} {entries : Array K}
    (tableSpec : StorageTableSpec)
    (tableRun : storage.table (alloc.vec.Vec.deref hashes) = Result.ok tbl)
    (decoded : decodeAll dec n = some entries)
    (count : dir.countOf id = tbl.val.length)
    (read : ∀ i (hi : i < tbl.val.length), u64At B dir id i = some (tbl.val[i]'hi).val)
    (length : hashes.val.length = entries.size)
    (hashesAgree : ∀ i (hi : i < entries.size),
      (hashes.val[i]'(length.symm ▸ hi)).val = hash entries[i]) :
    BaseHashTableOK B dir id entries hash ∧
      ∀ {pageLen : Nat} (key : K), hashLookup pageLen B dir id dec n (hash key) (· = key) = firstIndex entries (· = key) := by
  have layout := tableSpec (alloc.vec.Vec.deref hashes) tbl tableRun
  rw [vec_deref_val] at layout
  have tableCount : dir.countOf id = (tbl.val.map (·.val)).length :=
    by simpa only [List.length_map] using count
  have tableRead : ∀ i (hi : i < (tbl.val.map (·.val)).length),
      u64At B dir id i = some (tbl.val.map (·.val))[i] := by
    intro i hi
    rw [List.getElem_map]
    exact read i (by simpa only [List.length_map] using hi)
  have hashCount : (hashes.val.map (·.val)).length = entries.size := by simpa only [List.length_map] using length
  have hashRead : ∀ i (hi : i < entries.size),
      (hashes.val.map (·.val))[i]'(hashCount.symm ▸ hi) = hash entries[i] := by
    intro i hi
    rw [List.getElem_map]
    exact hashesAgree i hi
  obtain ⟨entryCount, entryRead⟩ := decodeAll_at decoded
  refine ⟨baseHashTableOK_of_slots layout tableCount tableRead hashCount hashRead, ?_⟩
  intro pageLen key
  rw [← entryCount]
  exact hashLookup_of_slots layout tableCount tableRead entryRead hashCount hashRead key

private theorem writerFreshLookups (input : parse.Input) (hok : WriterStoreOK input)
    (vSrc : alloc.vec.Vec (U32 × storage.producer.SortedSource)) {es : List (U32 × env.Decl)}
    (sorted : storage.producer.Map.sorted_sources_uncached U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 core.clone.CloneU32 DeclInst
      input.env.decls = Result.ok vSrc)
    (hS : List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead input.env.decls p.1 p.2 e.2) es vSrc.val) :
    (es.map fun e => e.1.val).Pairwise (· < ·) ∧
      ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) := by
  obtain ⟨hasc, hres, habs⟩ := sorted_sources_agrees input.env.decls vSrc hok.writerInput.flat sorted
  have hkeq : es.map (·.1) = vSrc.val.map (·.1) := by
    suffices ∀ (l1 : List (U32 × env.Decl)) (l2 : List (U32 × storage.producer.SortedSource)),
        List.Forall₂ (fun e p => e.1 = p.1 ∧ SourceRead input.env.decls p.1 p.2 e.2) l1 l2 →
          l1.map (·.1) = l2.map (·.1) from this _ _ hS
    intro l1 l2 hl; induction hl with | nil => rfl | cons he _ ih => simp [he.1, ih]
  have hasc' : (es.map fun e => e.1.val).Pairwise (· < ·) := by
    have : es.map (fun e => e.1.val) = vSrc.val.map (fun e => e.1.val) := by
      rw [show (fun e : U32 × env.Decl => e.1.val) = (fun k : U32 => k.val) ∘ Prod.fst from rfl,
        ← List.map_map, hkeq, List.map_map]; rfl
    rw [this]; exact hasc
  have hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) := by
    intro k
    refine ⟨fun d hd => ?_, fun hn => habs k (fun s hs => ?_)⟩
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hd
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hjv : j < vSrc.val.length := hF2.1 ▸ hj
      obtain ⟨hk1, er, a, her, ha, had⟩ := hF2.2 j hj hjv
      obtain ⟨er', d', her', ha', hl⟩ := hres vSrc.val[j] (List.getElem_mem hjv)
      simp only [List.get_eq_getElem] at hk1 her ha had
      rw [hjd] at hk1 had; simp only at hk1 had
      rw [her] at her'; cases Result.ok_injective her'
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hk1, ← had]; exact hl
    · obtain ⟨j, hj, hjd⟩ := List.getElem_of_mem hs
      have hF2 := (List.forall₂_iff_get.mp hS)
      have hje : j < es.length := hF2.1.symm ▸ hj
      have hk1 := (hF2.2 j hje hj).1
      simp only [List.get_eq_getElem] at hk1; rw [hjd] at hk1; simp only at hk1
      exact hn es[j].2 (by rw [← hk1]; exact List.getElem_mem hje)
  exact ⟨hasc', hlook⟩

theorem writerFreeRows (input : parse.Input) (hok : WriterStoreOK input)
    {nodesArr : Array (NodeView Nat)} {fnPairs : List (Nat × Nat)}
    (hnodesRows : (termList input.t.scope).map (·.bind nodeView) = nodesArr.toList.map some)
    (carried : fnPairs.Perm ((List.range (arenaLen input.t.scope.packed)).filterMap fun i =>
      match termCell input.t.scope i with
      | some (.Free v) => some (v.val, i)
      | _ => none)) :
    (freeSpec nodesArr).Pairwise (fun left right => left.1 ≠ right.1) ∧ fnPairs.Perm (freeSpec nodesArr) := by
  have hfreeSpecEq : freeSpec nodesArr =
      (List.range (arenaLen input.t.scope.packed)).filterMap fun i =>
        match termCell input.t.scope i with
        | some (.Free v) => some (v.val, i)
        | _ => none := by
    have hnSize : nodesArr.size = arenaLen input.t.scope.packed := by
      have := congrArg List.length hnodesRows
      simp [termList] at this; exact this.symm
    unfold freeSpec
    rw [hnSize]
    refine List.filterMap_congr fun i hi => ?_
    have hi' : i < arenaLen input.t.scope.packed := List.mem_range.mp hi
    have hget := congrArg (fun l => l[i]?) hnodesRows
    simp only [termList, List.getElem?_map, List.getElem?_range hi', Option.map_some,
      Array.getElem?_toList] at hget
    rw [Array.getElem?_eq_getElem (by rw [hnSize]; exact hi'), Option.map_some] at hget
    rw [Array.getElem?_eq_getElem (show i < nodesArr.size by omega)]
    cases htc : termCell input.t.scope i with
    | none => rw [htc] at hget; simp at hget
    | some nd =>
      rw [htc] at hget
      have hiN : i < nodesArr.size := by rw [hnSize]; exact hi'
      have hnv : nodeView nd = some (nodesArr[i]'hiN) := by simpa using hget
      cases nd <;> simp only [nodeView, Option.some.injEq] at hnv <;> rw [← hnv]
  have hfreePairwise : (freeSpec nodesArr).Pairwise (fun p q => p.1 ≠ q.1) := by
    rw [hfreeSpecEq]
    have hpw : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < arenaLen input.t.scope.packed) →
        (l.filterMap fun i =>
          match termCell input.t.scope i with
          | some (.Free v) => some (v.val, i)
          | _ => none).Pairwise (fun p q => p.1 ≠ q.1) := by
      intro l hl hlt
      induction l with
      | nil => exact List.Pairwise.nil
      | cons i rest ih =>
        rw [List.nodup_cons] at hl
        simp only [List.filterMap_cons]
        cases htc : termCell input.t.scope i with
        | none => exact ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
        | some nd =>
          cases nd with
          | Free v =>
            refine List.pairwise_cons.mpr ⟨?_, ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))⟩
            intro q hq heq
            obtain ⟨j, hj, hqj⟩ := List.mem_filterMap.mp hq
            cases htcj : termCell input.t.scope j with
            | none => rw [htcj] at hqj; cases hqj
            | some nd' =>
              cases nd' with
              | Free v' =>
                rw [htcj] at hqj; cases Option.some.inj hqj
                simp only at heq
                have hv : v = v' := UScalar.eq_of_val_eq heq
                have hij := hok.freeUnique i j v (hlt i (List.mem_cons_self ..))
                  (hlt j (List.mem_cons_of_mem _ hj)) htc (hv ▸ htcj)
                exact hl.1 (hij ▸ hj)
              | _ => rw [htcj] at hqj; cases hqj
          | _ => exact ih hl.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
    exact hpw _ List.nodup_range (fun _ hi => List.mem_range.mp hi)
  exact ⟨hfreePairwise, hfreeSpecEq ▸ carried⟩

theorem writerRegistryRead {input : parse.Input} {B : ByteArray} {boot : Bool}
    {reg : Option RegistryProjection} {V : ImageProjection} {source : U64 × U64} {fp : U64}
    {bootstrapBytes : List U8} {dir : Directory} {es : List (U32 × env.Decl)}
    (hload : loadDirectory (formatOfWith boot source fp) B = .ok dir)
    (hrows : WriterRowsWith input reg V.rows)
    (hdeclsAsc : V.decls.toList.Pairwise (fun left right => left.name < right.name))
    (hcD : dir.countOf DECLS = es.length) (hdeclSize : V.decls.size = es.length)
    (nameCount : dir.countOf NAMES = V.display.size)
    (hdeclK : ∀ j (hj : j < es.length),
      declK (V.decls[j]'(hdeclSize.symm ▸ hj)) = some { es[j].2 with «name» := es[j].1 } ∧
      (V.decls[j]'(hdeclSize.symm ▸ hj)).name = es[j].1.val)
    (hboot :
      match boot, reg with
      | false, none => bootstrapBytes = List.nil
      | true, some R =>
        ∀ d V,
          loadDirectory (formatOfWith true source fp) B = .ok d →
          WriterRowsWith input (some R) V.rows →
          V.decls.toList.Pairwise (fun left right => left.name < right.name) →
          d.countOf DECLS = V.decls.size →
          d.countOf NAMES = V.display.size →
          (∀ row ∈ V.decls, row.name < 2 ^ 32) →
          (∀ row ∈ V.decls, (declK row).isSome) →
          decodeRegistry (u8ListToUInt8 bootstrapBytes) (d.countOf DECLS) (d.countOf NAMES) = some R ∧
          RegistryOwnership V R ∧ RegistryLevelsClosed V R
      | _, _ => False) :
    (if boot then (decodeRegistry (u8ListToUInt8 bootstrapBytes) (dir.countOf DECLS) (dir.countOf NAMES)).map some
      else if u8ListToUInt8 bootstrapBytes = List.nil then some none else none) = some reg ∧
      ∀ R, reg = some R → RegistryOwnership V R ∧ RegistryLevelsClosed V R := by
  cases boot with
  | false =>
    cases reg with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, hboot, u8ListToUInt8, List.map_nil]
      exact ⟨trivial, fun R h => by cases h⟩
    | some R => exact absurd hboot id
  | true =>
    cases reg with
    | none => exact absurd hboot id
    | some R =>
      obtain ⟨hdecR, hownR, hlvR⟩ := hboot dir V hload hrows hdeclsAsc (hcD.trans hdeclSize.symm)
        nameCount
        (fun row hrow => by
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hrow
          have hje : j < es.length := by simp [hdeclSize] at hj; exact hj
          rw [(hdeclK j hje).2]; exact es[j].1.hBounds)
        (fun row hrow => by
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hrow
          have hje : j < es.length := by simp [hdeclSize] at hj; exact hj
          exact Option.isSome_iff_exists.mpr ⟨_, (hdeclK j hje).1⟩)
      simp only [↓reduceIte, hdecR, Option.map_some]
      exact ⟨trivial, fun R' hR => by cases Option.some.inj hR; exact ⟨hownR, hlvR⟩⟩

theorem writerDecodedNames (input : parse.Input) (hok : WriterStoreOK input)
    {B : ByteArray} {dir : Directory} {tn : Usize} (htnVal : tn.val = arenaLen input.env.names)
    (hcNames : dir.countOf NAMES = tn.val)
    (hdecName : ∀ i < tn.val, ∀ k kv, arenaCell input.env.name_keys i = some k →
      keyView k = some kv → decodeName B dir i = some kv)
    (hdecDisp : ∀ i < tn.val, ∀ s ds, arenaCell input.env.names i = some s →
      displayView s = some ds → decodeDisplay B dir i = some ds) :
    ∃ (keyList : Array (KeyView Nat)) (dispList : Array String),
      decodeAll (decodeName B dir) (dir.countOf NAMES) = some keyList ∧
      decodeAll (decodeDisplay B dir) (dir.countOf NAMES) = some dispList ∧
      (arenaList input.env.name_keys).map (·.bind keyView) = keyList.toList.map some ∧
      (arenaList input.env.names).map (·.bind displayView) = dispList.toList.map some ∧
      ∃ (keyLength : keyList.size = tn.val) (displayLength : dispList.size = tn.val),
        (∀ i (hi : i < tn.val), ∃ k, arenaCell input.env.name_keys i = some k ∧
          keyView k = some (keyList[i]'(keyLength.symm ▸ hi))) ∧
        ∀ i (hi : i < tn.val), ∃ s, arenaCell input.env.names i = some s ∧
          displayView s = some (dispList[i]'(displayLength.symm ▸ hi)) := by
  have hkeysExist : ∀ i (hi : i < tn.val),
      ∃ k kv, arenaCell input.env.name_keys i = some k ∧ keyView k = some kv := by
    intro i hi
    have hi' : i < arenaLen input.env.name_keys := by rw [← hok.namesLenEq, ← htnVal]; exact hi
    obtain ⟨k, hk⟩ := arena_cells_of_uncached hok.nameKeysUncached hi'
    obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp (hok.utf8.2 i k hk)
    exact ⟨k, kv, hk, hkv⟩
  have hdispExist : ∀ i (hi : i < tn.val),
      ∃ s ds, arenaCell input.env.names i = some s ∧ displayView s = some ds := by
    intro i hi
    have hi' : i < arenaLen input.env.names := by rw [← htnVal]; exact hi
    obtain ⟨s, hs⟩ := arena_cells_of_uncached hok.namesUncached hi'
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp (hok.utf8.1 i s hs)
    exact ⟨s, ds, hs, hds⟩
  let keyList : List (KeyView Nat) :=
    (List.range tn.val).attach.map fun ⟨i, hi⟩ => (hkeysExist i (List.mem_range.mp hi)).choose_spec.choose
  let dispList : List String :=
    (List.range tn.val).attach.map fun ⟨i, hi⟩ => (hdispExist i (List.mem_range.mp hi)).choose_spec.choose
  have hkeyLen : keyList.length = tn.val := by simp [keyList]
  have hdispLen : dispList.length = tn.val := by simp [dispList]
  have hdecAllKeys : decodeAll (decodeName B dir) (dir.countOf NAMES) = some keyList.toArray := by
    rw [hcNames]
    apply decodeAll_indexed (fun i hi => (hkeysExist i hi).choose_spec.choose)
    intro i hi
    obtain ⟨hc, hkv⟩ := (hkeysExist i hi).choose_spec.choose_spec
    exact hdecName i hi _ _ hc hkv
  have hdecAllDisp : decodeAll (decodeDisplay B dir) (dir.countOf NAMES) = some dispList.toArray := by
    rw [hcNames]
    apply decodeAll_indexed (fun i hi => (hdispExist i hi).choose_spec.choose)
    intro i hi
    obtain ⟨hc, hds⟩ := (hdispExist i hi).choose_spec.choose_spec
    exact hdecDisp i hi _ _ hc hds
  have hkeysRows : (arenaList input.env.name_keys).map (·.bind keyView) = keyList.toArray.toList.map some := by
    refine writerArenaRows (hok.namesLenEq.symm.trans htnVal.symm)
      (fun i hi => (hkeysExist i hi).choose_spec.choose) ?_
    intro i hi
    obtain ⟨hc, hkv⟩ := (hkeysExist i hi).choose_spec.choose_spec
    exact (congrArg (·.bind keyView) hc).trans hkv
  have hdispRows : (arenaList input.env.names).map (·.bind displayView) = dispList.toArray.toList.map some := by
    refine writerArenaRows htnVal.symm (fun i hi => (hdispExist i hi).choose_spec.choose) ?_
    intro i hi
    obtain ⟨hc, hds⟩ := (hdispExist i hi).choose_spec.choose_spec
    exact (congrArg (·.bind displayView) hc).trans hds
  refine ⟨keyList.toArray, dispList.toArray, hdecAllKeys, hdecAllDisp, hkeysRows, hdispRows,
    hkeyLen, hdispLen, ?_, ?_⟩
  · intro i hi
    obtain ⟨entry, view⟩ := (hkeysExist i hi).choose_spec.choose_spec
    refine ⟨_, entry, view.trans ?_⟩
    exact congrArg some (attach_map_getElem (fun row =>
      (hkeysExist row.val (List.mem_range.mp row.property)).choose_spec.choose) i hi).symm
  · intro i hi
    obtain ⟨entry, view⟩ := (hdispExist i hi).choose_spec.choose_spec
    refine ⟨_, entry, view.trans ?_⟩
    exact congrArg some (attach_map_getElem (fun row =>
      (hdispExist row.val (List.mem_range.mp row.property)).choose_spec.choose) i hi).symm

theorem writerDecodedLevels (input : parse.Input) (hok : WriterStoreOK input)
    {B : ByteArray} {dir : Directory} (hcLevels : dir.countOf LEVELS = arenaLen input.t.u.levels)
    (hdecLvl : ∀ i < arenaLen input.t.u.levels, ∀ u, arenaCell input.t.u.levels i = some u →
      decodeLevel B dir i = some (levelView u)) :
    ∃ levels : Array (LevelView Nat),
      decodeAll (decodeLevel B dir) (dir.countOf LEVELS) = some levels ∧
      (arenaList input.t.u.levels).map (·.map levelView) = levels.toList.map some ∧
      ∃ length : levels.size = arenaLen input.t.u.levels,
        ∀ i (hi : i < arenaLen input.t.u.levels), ∃ u, arenaCell input.t.u.levels i = some u ∧
          levelView u = levels[i]'(length.symm ▸ hi) := by
  have hlvlsExist : ∀ i (hi : i < arenaLen input.t.u.levels),
      ∃ u, arenaCell input.t.u.levels i = some u :=
    fun i hi => arena_cells_of_uncached hok.levelsUncached hi
  let lvlList : List (LevelView Nat) :=
    (List.range (arenaLen input.t.u.levels)).attach.map fun ⟨i, hi⟩ =>
      levelView (hlvlsExist i (List.mem_range.mp hi)).choose
  have hlvlLen : lvlList.length = arenaLen input.t.u.levels := by simp [lvlList]
  have hdecAllLvls : decodeAll (decodeLevel B dir) (dir.countOf LEVELS) = some lvlList.toArray := by
    rw [hcLevels]
    exact decodeAll_indexed (fun i hi => levelView (hlvlsExist i hi).choose)
      (fun i hi => hdecLvl i hi _ (hlvlsExist i hi).choose_spec)
  have hlvlsRows : (arenaList input.t.u.levels).map (·.map levelView) = lvlList.toArray.toList.map some :=
    writerLevelRows input hlvlsExist
  refine ⟨lvlList.toArray, hdecAllLvls, hlvlsRows, hlvlLen, ?_⟩
  intro i hi
  refine ⟨_, (hlvlsExist i hi).choose_spec, ?_⟩
  exact (attach_map_getElem (fun row =>
    levelView (hlvlsExist row.val (List.mem_range.mp row.property)).choose) i hi).symm

private theorem freshWriterFromWrites (hPacked : WritePackedNodesFreshSpec) (hExtra : WriteExtraFreshSpec)
  (hLevelArgs : WriteLevelArgsFreshSpec) (hWideMasks : WriteWideMasksFreshSpec) (hNats : WriteNatsFreshSpec)
  (hStrs : WriteStrsFreshSpec) (hDecode : PackedDecodeRoundTripSpec) (hLevels : WriteLevelsFreshSpec)
  (hNames : WriteNamesFreshSpec) (hTable : StorageTableSpec) (hHints : WriteHintsFreshSpec) (hkl : Leap.Statement.SortUnstableByKeyLaw)
  {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink) (input : parse.Input)
  (bootstrap : Slice U8) (sections : Slice (U32 × Array U8 32#usize)) (tailBytes : List U8)
  (source : U64 × U64) (w : W) (val : flat.writer.Writer W) {fp : U64} (boot : Bool)
  (reg : Option RegistryProjection) (hs : SinkFollows wi si abs) (hfp : flat.fingerprint = Result.ok fp)
  (hok : WriterStoreOK input)
  (hstream : ∀ (x19 x20 : flat.writer.Writer W) d19 c19,
    WriterAt abs x19 d19 c19 →
    parse.artifact.io.bootstrap.stream_bootstrap_modules wi si x19 input sections = Result.ok (.Ok (), x20) →
    ∃ dF cF, WriterAt abs x20 dF cF ∧
      ∀ j, secView dF cF j =
        if j = flat.BOOTSTRAP.val - 1 then secView d19 c19 j ++ tailBytes else secView d19 c19 j)
  (hchk :
    ∀ (c : U64) (secs : List (List U8)),
      secs.length = 20 →
        (abs w).bytes = streamOf fp source c secs → DirChecks (streamDir (↑c) secs) (bytesOfL (abs w).bytes))
  (hboot :
    match boot, reg with
    | false, none => bootstrap.val ++ tailBytes = List.nil
    | true, some R =>
      ∀ (d : Directory) (V : ImageProjection),
        loadDirectory (formatOfWith true source fp) (bytesOfL (abs w).bytes) = Except.ok d →
          WriterRowsWith input (some R) V.rows →
            List.Pairwise (fun a b => a.name < b.name) V.decls.toList →
              d.countOf DECLS = V.decls.size →
                d.countOf NAMES = V.display.size →
                  (∀ row ∈ V.decls, row.name < 2 ^ 32) →
                    (∀ row ∈ V.decls, (declK row).isSome = true) →
                      decodeRegistry (u8ListToUInt8 (bootstrap.val ++ tailBytes)) (d.countOf DECLS) (d.countOf NAMES) = some R ∧
                        RegistryOwnership V R ∧ RegistryLevelsClosed V R
    | _, _ => False)
  (hx0 : WriterAt abs val List.nil List.nil) (pool0 : snapshot.encode.Pools)
  (hp0 : snapshot.encode.Pools.new 0#u32 0#u64 = Result.ok pool0)
  (x1 : flat.writer.Writer W) (fnames fbounds : alloc.vec.Vec U32)
  (h1 : snapshot.encode.write_packed_nodes wi si val input none = Result.ok (.Ok (fnames, fbounds), x1))
  (x2 : flat.writer.Writer W)
  (h2 : snapshot.encode.write_extra wi si x1 input none = Result.ok (.Ok (), x2))
  (x3 : flat.writer.Writer W)
  (h3 : snapshot.encode.write_level_args wi si x2 input none = Result.ok (.Ok (), x3))
  (x4 : flat.writer.Writer W)
  (h4 : snapshot.encode.write_wide_masks wi si x3 input none = Result.ok (.Ok (), x4))
  (x5 : flat.writer.Writer W) (pool1 : snapshot.encode.Pools)
  (h5 : snapshot.encode.write_nats wi si x4 input none pool0 = Result.ok (.Ok (), x5, pool1))
  (x6 : flat.writer.Writer W) (pool2 : snapshot.encode.Pools)
  (h6 : snapshot.encode.write_strs wi si x5 input none pool1 = Result.ok (.Ok (), x6, pool2))
  (x7 : flat.writer.Writer W) (lh : alloc.vec.Vec U32)
  (h7 : snapshot.encode.write_levels wi si x6 input none = Result.ok (.Ok lh, x7)) (tn : Usize)
  (htnVal : tn.val = arenaLen input.env.names) (x8 : flat.writer.Writer W) (pool3 : snapshot.encode.Pools)
  (nh dh : alloc.vec.Vec U32)
  (h8 : snapshot.encode.write_names wi si x7 input none pool2 tn = Result.ok (.Ok (nh, dh), x8, pool3))
  (x9 : flat.writer.Writer W) (pool4 : snapshot.encode.Pools) (idx : alloc.vec.Vec U32)
  (h9 : snapshot.encode.write_decls wi si x8 input none pool3 tn = Result.ok (.Ok idx, x9, pool4))
  (x10 : flat.writer.Writer W)
  (h10 : flat.writer.Writer.u32s wi si x9 flat.WORDS pool4.words.deref = Result.ok (.Ok (), x10))
  (x11 : flat.writer.Writer W)
  (h11 : flat.writer.Writer.put wi si x10 flat.BYTES pool4.bytes.deref = Result.ok (.Ok (), x11))
  (nodeCount nameCount : U32)
  (hnameCount : snapshot.encode.narrow tn = Result.ok nameCount) (hnodeCountVal : nodeCount.val = arenaLen input.t.scope.packed)
  (hnameCountVal : nameCount.val = arenaLen input.env.names) (totalKeys : U32)
  (htotVal : totalKeys.val = hintKeys nodeCount.val nameCount.val) (x12 : flat.writer.Writer W)
  (h12 :
    snapshot.encode.write_hints_fresh wi si x11 input nodeCount nameCount totalKeys =
      Result.ok (.Ok (), x12))
  (ltbl : alloc.vec.Vec U64) (hltbl : storage.table lh.deref = Result.ok ltbl) (x13 : flat.writer.Writer W)
  (h13 : flat.writer.Writer.u64s wi si x12 flat.LEVEL_TABLE ltbl.deref = Result.ok (.Ok (), x13))
  (ntbl : alloc.vec.Vec U64) (hntbl : storage.table nh.deref = Result.ok ntbl) (x14 : flat.writer.Writer W)
  (h14 : flat.writer.Writer.u64s wi si x13 flat.NAME_TABLE ntbl.deref = Result.ok (.Ok (), x14))
  (dtbl : alloc.vec.Vec U64) (hdtbl : storage.table dh.deref = Result.ok dtbl) (x15 : flat.writer.Writer W)
  (h15 : flat.writer.Writer.u64s wi si x14 flat.DISPLAY_TABLE dtbl.deref = Result.ok (.Ok (), x15))
  (x16 : flat.writer.Writer W)
  (h16 : flat.writer.Writer.u32s wi si x15 flat.DECL_INDEX idx.deref = Result.ok (.Ok (), x16))
  (x17 : flat.writer.Writer W)
  (h17 : flat.writer.Writer.u32s wi si x16 flat.FREE_NAMES fnames.deref = Result.ok (.Ok (), x17))
  (x18 : flat.writer.Writer W)
  (h18 :
    flat.writer.Writer.u32s wi si x17 flat.FREE_BOUNDS fbounds.deref = Result.ok (.Ok (), x18))
  (x19 : flat.writer.Writer W)
  (h19 : flat.writer.Writer.put wi si x18 flat.BOOTSTRAP bootstrap = Result.ok (.Ok (), x19))
  (x20 : flat.writer.Writer W)
  (h20s : parse.artifact.io.bootstrap.stream_bootstrap_modules wi si x19 input sections = Result.ok (.Ok (), x20))
  (hfin : flat.writer.Writer.finish wi si x20 input.count source = Result.ok (.Ok w)) :
    ∃ d V,
      loadDirectory (formatOfWith boot source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      decodeProjection (formatOfWith boot source fp) (bytesOfL (abs w).bytes) = some V ∧
      DerivedAgree (formatOfWith boot source fp) (bytesOfL (abs w).bytes) V ∧
      EncoderTablesOK (bytesOfL (abs w).bytes) d V ∧
      WriterRowsWith input reg V.rows ∧
      WriterSectionsAgree input (bytesOfL (abs w).bytes) d (u8ListToUInt8 (bootstrap.val ++ tailBytes)) := by
  -- Apply all 10 fresh section specs + FreshProof's decls visit
  obtain ⟨d1, c1, packedWs, hx1, _, hv1, hs1, hpl, hpRaw, ⟨fnPairs, hfnLen, hfnGet, hfnPerm⟩,
    ⟨fbPairs, hfbLen, hfbGet, hfbOK, hfbMem⟩⟩ := hPacked wi si abs input val x1 fnames fbounds hs hok h1 _ _ hx0
  obtain ⟨d2, c2, extraWs, hx2, _, hv2, hs2, hel, heGet⟩ := hExtra wi si abs input x1 x2 hs hok h2 _ _ hx1
  obtain ⟨d3, c3, laWs, hx3, _, hv3, hs3, hlal, hlaGet⟩ := hLevelArgs wi si abs input x2 x3 hs hok h3 _ _ hx2
  obtain ⟨d4, c4, wmWs, hx4, _, hv4, hs4, hwml, hwmGet⟩ := hWideMasks wi si abs input x3 x4 hs hok h4 _ _ hx3
  obtain ⟨hpe5, hNatsW⟩ := hNats wi si abs input x4 x5 pool0 pool1 hs hok h5
  obtain ⟨d5, c5, natWs, hx5, _, hv5, hs5, hnatl, hnatDec⟩ := hNatsW _ _ hx4
  obtain ⟨hpe6, hStrsW⟩ := hStrs wi si abs input x5 x6 pool1 pool2 hs hok h6
  obtain ⟨d6, c6, strWs, hx6, _, hv6, hs6, hstrl, hstrDec⟩ := hStrsW _ _ hx5
  obtain ⟨hlhLen, hlhHash, hLevelsW⟩ := hLevels wi si abs input x6 x7 lh hs hok h7
  obtain ⟨d7, c7, lvlWs, hx7, _, hv7, hs7, hlvll, hlvlDec⟩ := hLevelsW _ _ hx6
  obtain ⟨hpe8, hnhLen, hdhLen, hnhHash, hdhHash, hNamesW⟩ :=
    hNames wi si abs input x7 x8 pool2 pool3 tn nh dh hs hok htnVal h8
  obtain ⟨d8, c8, nmWs, hx8, _, hv8, hs8, hnml, hnmDec⟩ := hNamesW _ _ hx7
  -- Decls visit (reusing FreshProof)
  obtain ⟨vSrc, idx0, hvSrc, hidx0, hloop⟩ := decls_fresh h9
  obtain ⟨hasc, -, -⟩ := sorted_sources_agrees input.env.decls vSrc hok.writerInput.flat hvSrc
  have hkeys0 := decls_loop0_keys _ _ _ _ _ _ hloop
  simp only [hidx0, List.length_replicate] at hkeys0
  have htn32 : tn.val < 2 ^ 32 := by rw [← narrow_val hnameCount]; exact nameCount.bv.isLt
  have hvlen := ascending_length_le _ tn.val hasc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hkeys0 e he)
  simp only [List.length_map] at hvlen
  have hwr := decls_loop0_writes hs _ _ _ _ _ _ hloop
  simp only at hwr
  obtain ⟨es, recs, hS, hF, hext9, hidxA, hkeys, d9, c9, hx9, -, hv9⟩ :=
    hwr d8 c8 hx8 (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega)
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hx9 h10
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hx10 h11
  obtain ⟨d12, c12, hintWs, htblWs, hx12, _, hv12, hs12a, hs12b, hhintEven, hhtblLen, hHintsPost⟩ :=
    hHints wi si abs input x11 x12 nodeCount nameCount totalKeys hkl hs hok hnodeCountVal hnameCountVal
      htotVal h12 _ _ hx11
  obtain ⟨d13, c13, hx13, hv13⟩ := u64s_view hs hx12 h13
  obtain ⟨d14, c14, hx14, hv14⟩ := u64s_view hs hx13 h14
  obtain ⟨d15, c15, hx15, hv15⟩ := u64s_view hs hx14 h15
  obtain ⟨d16, c16, hx16, -, -, hv16⟩ := u32s_view hs hx15 h16
  obtain ⟨d17, c17, hx17, -, -, hv17⟩ := u32s_view hs hx16 h17
  obtain ⟨d18, c18, hx18, -, -, hv18⟩ := u32s_view hs hx17 h18
  obtain ⟨d19, c19, hx19, -, -, hv19'⟩ := put_view hs hx18 h19
  obtain ⟨dF, cF, hxF, hv20⟩ := hstream x19 x20 d19 c19 hx19 h20s
  have hv19 : ∀ j, secView dF cF j =
      if j = flat.BOOTSTRAP.val - 1 then secView d18 c18 j ++ (bootstrap.val ++ tailBytes)
      else secView d18 c18 j := by
    intro j
    rw [hv20 j, hv19' j]
    split
    · exact List.append_assoc _ _ _
    · rfl
  -- Finished stream and directory
  obtain ⟨hw, h20, hint, hm⟩ := writer_finish_ok hs hxF hfp hfin
  have hb : (abs w).bytes = streamOf fp source (u64of input.count.val) (closedSecs dF cF) := by
    rw [hw]; rfl
  have hcv : (u64of input.count.val).val = input.count.val := by
    rw [u64of_val]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le input.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [h])))
  have hchk' := hchk (u64of input.count.val) (closedSecs dF cF) h20 hb
  rw [hcv] at hchk'
  obtain ⟨-, hloadFalse⟩ := writer_stream_loads hs hxF hfp hfin hchk'
  set B := bytesOfL (abs w).bytes
  set dir := streamDir input.count.val (closedSecs dF cF)
  have hload : loadDirectory (formatOfWith boot source fp) B = .ok dir := by
    rw [loadDirectory_formatOfWith boot source fp B]; exact hloadFalse
  have hmax : (streamOf fp source (u64of input.count.val) (closedSecs dF cF)).length ≤ Usize.max := by
    have hiu : Isize.max.toNat ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    rw [streamOf_length _ _ _ _ h20]; exact hm.trans hiu
  have hdd : streamDir (u64of input.count.val).val (closedSecs dF cF) = dir := by rw [hcv]
  have hBdef : B = bytesOfL (abs w).bytes := rfl
  have hdcount : dir.count = input.count.val := rfl
  clear_value B dir
  have hsec : ∀ j, j < 20 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  obtain ⟨hsec0, hsec1, hsec2, hsec3, hsec4, hsec5, hsec6, hsec7, hsec8, hsec9, hsec10, hsec11, hsec12,
    hsec13, hsec14, hsec15, hsec16, hsec17, hsec18, hsec19⟩ :=
    writtenSections hv1 hs1 hv2 hs2 hv3 hs3 hv4 hs4 hv5 hs5 hv6 hs6 hv7 hs7 hv8 hs8
      hv9 hv10 hv11 hv12 hs12a hs12b hv13 hv14 hv15 hv16 hv17 hv18 hv19 hsec
  simp only [vec_deref_val] at hsec9 hsec10 hsec13 hsec14 hsec15 hsec16 hsec17 hsec18
  -- PoolReads and PoolIn at base 0
  have hreads : PoolReads B dir (wordsN pool4.words.val) (bytesN pool4.bytes.val) := by
    simp only [hBdef, hb]; rw [← hdd]; exact stream_poolReads h20 hmax hsec9 hsec10
  have hb0 : pool4.words_base.val = 0 ∧ pool4.bytes_base.val = 0 := by
    unfold snapshot.encode.Pools.new at hp0
    cases Result.ok_injective hp0
    have e := ((hpe5.trans hpe6).trans hpe8).trans hext9
    exact ⟨by rw [e.1]; rfl, by rw [e.2.1]; rfl⟩
  have hin4 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool4 :=
    ⟨by rw [hb0.1]; simp, by rw [hb0.2]; simp, by rw [hb0.1]; exact Nat.zero_le _, by rw [hb0.2]; exact Nat.zero_le _⟩
  have hin3 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool3 := hin4.of_ext hext9
  have hin2 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool2 := hin3.of_ext hpe8
  have hin1 : PoolIn (wordsN pool4.words.val) (bytesN pool4.bytes.val) pool1 := hin2.of_ext hpe6
  have streamBytes := congrArg bytesOfL hb
  obtain ⟨hcPacked, hu32Packed, hrangePacked⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec0 (stride := 4) rfl
      (by decide) hpl
  obtain ⟨hcExtra, hu32Extra, hrangeExtra⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec1 (stride := 2) rfl
      (by decide) hel
  obtain ⟨hcLA, hu32LA, -⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec2 (stride := 1) rfl
      (by decide) (by simpa only [Nat.one_mul] using hlal)
  obtain ⟨hcWM, hu64WM⟩ :=
    writtenSection64 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec3 rfl
  obtain ⟨hcNats, hu32Nats, hrangeNats⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec4 (stride := 3) rfl
      (by decide) hnatl
  obtain ⟨hcStrs, hu32Strs, hrangeStrs⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec5 (stride := 3) rfl
      (by decide) hstrl
  obtain ⟨hcLevels, hu32Levels, hrangeLevels⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec6 (stride := 3) rfl
      (by decide) hlvll
  obtain ⟨hcNames, hu32Names, hrangeNames⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec7 (stride := 8) rfl
      (by decide) hnml
  obtain ⟨hcHints, hu32Hints, -⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec11 (count := hintWs.length / 2) (stride := 2) rfl
      (by decide) (by omega)
  obtain ⟨hcHtbl, hu32Htbl, -⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec12 (count := htblWs.length) (stride := 1) rfl
      (by decide) (by rw [Nat.one_mul])
  obtain ⟨hcLtbl, hu64Ltbl⟩ :=
    writtenSection64 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec13 rfl
  obtain ⟨hcNtbl, hu64Ntbl⟩ :=
    writtenSection64 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec14 rfl
  obtain ⟨hcDtbl, hu64Dtbl⟩ :=
    writtenSection64 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec15 rfl
  obtain ⟨hcFNames, hu32FNames, -⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec17 (stride := 2) rfl
      (by decide) hfnLen
  obtain ⟨hcFBounds, hu32FBounds, -⟩ :=
    writtenSection32 (hBdef.trans streamBytes) hdd h20 hmax (by decide) (by decide) hsec18 (stride := 2) rfl
      (by decide) hfbLen
  clear * - hBdef hDecode hTable input bootstrap tailBytes source w val fp boot reg hs hok lh tn htnVal nh dh pool4
    idx nodeCount nameCount hnodeCountVal hnameCountVal ltbl hltbl ntbl hntbl dtbl hdtbl hpl hpRaw
    fnPairs hfnLen hfnGet hfnPerm fbPairs hfbLen hfbGet hfbOK hfbMem hel heGet hlaGet hwmGet hnatl
    hnatDec hstrl hstrDec hlhLen hlhHash hlvll hlvlDec hnhLen hdhLen hnhHash hdhHash hnml hnmDec vSrc
    idx0 hidx0 es recs hvSrc hS hF hidxA hkeys hHintsPost dF cF hw h20 hb B hboot dir hload hmax
    hdd hdcount hsec8 hsec16 hsec19 hreads hin4 hin3 hin2 hin1 hcPacked hu32Packed hrangePacked hcExtra
    hu32Extra hrangeExtra hcLA hu32LA hlal hcWM hu64WM hwml hcNats hu32Nats hrangeNats hcStrs hu32Strs hrangeStrs
    hcLevels hu32Levels hrangeLevels hcNames hu32Names hrangeNames hcHints hu32Hints hcHtbl hu32Htbl
    hcLtbl hu64Ltbl hcNtbl hu64Ntbl hcDtbl hu64Dtbl hcFNames hu32FNames hcFBounds hu32FBounds
  -- Decode NATS, STRS, FREE_BOUNDS, FREE_NAMES
  have hdecNat : ∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
      arenaCell input.t.scope.nats i = some n → decodeNat B dir i = some n.val :=
    hnatDec B dir _ _ hreads hin1 hcNats (fun i hi => u32Slice_of_drop hu32Nats (by rw [hrangeNats, hnatl]) hnatl hi)
  have hdecStr : ∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
      arenaCell input.t.scope.strs i = some s → decodeStr B dir i = some s :=
    hstrDec B dir _ _ hreads hin2 hcStrs (fun i hi => u32Slice_of_drop hu32Strs (by rw [hrangeStrs, hstrl]) hstrl hi)
  have hdecAllNats : ∃ natsArr, decodeAll (decodeNat B dir) (dir.countOf NATS) = some natsArr := by
    have decode i (hi : i < arenaLen input.t.scope.nats) : ∃ v, decodeNat B dir i = some v := by
      obtain ⟨n, hn⟩ := arena_cells_of_uncached hok.natsUncached hi
      exact ⟨n.val, hdecNat i hi n hn⟩
    rw [hcNats]
    exact ⟨_, decodeAll_indexed (fun i hi => (decode i hi).choose)
      (fun i hi => (decode i hi).choose_spec)⟩
  have hdecAllStrs : ∃ strsArr, decodeAll (decodeStr B dir) (dir.countOf STRS) = some strsArr := by
    have decode i (hi : i < arenaLen input.t.scope.strs) : ∃ v, decodeStr B dir i = some v := by
      obtain ⟨s, hs⟩ := arena_cells_of_uncached hok.strsUncached hi
      exact ⟨s, hdecStr i hi s hs⟩
    rw [hcStrs]
    exact ⟨_, decodeAll_indexed (fun i hi => (decode i hi).choose)
      (fun i hi => (decode i hi).choose_spec)⟩
  have hfbPairsDec : freeBoundPairs B dir = some fbPairs :=
    writerPairsRead hcFBounds hfbLen hu32FBounds hfbGet
  have hfnPairsDec : freeNamePairs B dir = some fnPairs :=
    writerPairsRead hcFNames hfnLen hu32FNames hfnGet
  -- Decode LEVELS
  have hdecLvl : ∀ i (_ : i < arenaLen input.t.u.levels) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u → decodeLevel B dir i = some (levelView u) :=
    hlvlDec B dir hcLevels (fun i hi => u32Slice_of_drop hu32Levels (by rw [hrangeLevels, hlvll]) hlvll hi)
  obtain ⟨levelsView, hdecAllLvls, hlvlsRows, hlvlLen, levelSource⟩ :=
    writerDecodedLevels input hok hcLevels hdecLvl
  -- Decode NAMES (keys and display)
  obtain ⟨hdecName, hdecDisp⟩ := hnmDec B dir _ _ hreads hin3 hcNames
    (fun i hi => u32Slice_of_drop hu32Names (by rw [hrangeNames, hnml]) hnml hi)
  obtain ⟨keysView, displayViewRows, hdecAllKeys, hdecAllDisp, hkeysRows, hdispRows,
    hkeyLen, hdispLen, keySource, displaySource⟩ :=
    writerDecodedNames input hok htnVal hcNames hdecName hdecDisp
  -- Decode DECLS (reusing FreshProof)
  have hrl : recs.length = es.length := hF.length_eq
  have hallD : ∀ i (hi : i < recs.length),
      (recs[i]'hi).length = 8 ∧ RecReads pool4 (es[i]'(hrl ▸ hi)).1 (es[i]'(hrl ▸ hi)).2 (recs[i]'hi) :=
    fun i hi => (List.forall₂_iff_get.mp hF).2 i hi (hrl ▸ hi)
  have hl8 : ∀ r ∈ recs, r.length = 8 := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr; exact (hallD i hi).1
  have hflen := flatten_length8 recs hl8
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrecD : ∀ i (hi : i < recs.length), record B dir DECLS 8 i = some (wordsN recs[i]) := by
    intro i hi; unfold record; simp only [hBdef, hb]
    rw [← hdd, u32Slice_sec h20 hmax (by decide) (by decide) hsec8 hdivD (by rw [hflen]; omega),
      Nat.mul_comm, flatten_record recs hl8 i hi]
  have hdecodeD : ∀ i (hi : i < es.length), ∃ row, decodeDecl B dir i = some (es[i].1.val, row) ∧
      declK row = some { es[i].2 with «name» := es[i].1 } :=
    fun i hi => (hallD i (by omega)).2 _ _ _ _ i hreads hin4 (hrecD i (by omega))
  have hcD : dir.countOf DECLS = es.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec8, leBytes32_length, hflen, ← hrl]
    simp [DECLS, widths]; omega
  obtain ⟨declPairs, hdecAllDecls, hdeclSize, hdeclK⟩ := writerDeclRows hcD hdecodeD
  let declArr := declPairs.map (·.2)
  have hpackRec := writerPackedRecord hu32Packed hrangePacked hpl hpRaw
  have hextraRec := writerExtraRecord hu32Extra hrangeExtra hel heGet
  obtain ⟨nodesArr, metaArr, hdecNodes, hdecMeta, hnodesRows, hmetaAgree⟩ :=
    hDecode input B dir keysView displayViewRows levelsView declArr input.count.val reg
      fbPairs hok hcPacked hcExtra hcLA (hcWM.trans hwml) hcNats hcStrs hpackRec hextraRec
      (fun i hi w hw => (hu32LA i (hlal.symm ▸ hi)).trans
        (congrArg (fun word => some word.val) (hlaGet i (hlal.symm ▸ hi) w hw)))
      (fun i hi w hw => (hu64WM i (hwml.symm ▸ hi)).trans
        (congrArg (fun word => some word.val) (hwmGet i (hwml.symm ▸ hi) w hw)))
      hdecNat hdecStr hfbPairsDec hfbOK hfbMem hlvlsRows
  -- Assemble the projection V and WriterRowsWith
  let V : ImageProjection := ⟨keysView, displayViewRows, levelsView, nodesArr,
    metaArr, declArr, input.count.val, reg⟩
  have hVk : V.keys = keysView := rfl
  have hVd : V.display = displayViewRows := rfl
  have hVl : V.levels = levelsView := rfl
  have hVn : V.nodes = nodesArr := rfl
  have hVdc : V.decls = declArr := rfl
  -- Decls pairwise ascending and lookup matching (from FreshProof)
  obtain ⟨hasc', hlook⟩ := writerFreshLookups input hok vSrc hvSrc hS
  have hdeclsAsc : V.decls.toList.Pairwise (fun r s => r.name < s.name) :=
    writerDeclOrder hdeclSize hasc' (fun i hi => (hdeclK i hi).2)
  have hdeclEq := writerDeclLookup input hok hdeclSize hlook hdeclK
  have hrows : WriterRowsWith input reg V.rows :=
    ⟨hkeysRows, hdispRows, hlvlsRows, hnodesRows, hdeclEq, rfl, rfl⟩
  -- Bootstrap section decode + RegistryOwnership/RegistryLevelsClosed
  have hbootSec : sectionBytes B dir BOOTSTRAP = some (u8ListToUInt8 (bootstrap.val ++ tailBytes)) := by
    simp only [hBdef, hb]; rw [← hdd, ← bytesN_eq_u8ListToUInt8]
    have hdivB : ((closedSecs dF cF).getD (BOOTSTRAP - 1) List.nil).length % widths.getD (BOOTSTRAP - 1) 0 = 0 := by
      rw [show widths.getD (BOOTSTRAP - 1) 0 = 1 by decide]; exact Nat.mod_one _
    have hsb := sectionBytes_sec h20 hmax (by decide) (by decide) hdivB
    rw [hsec19] at hsb; exact hsb
  have hbootDec := writerRegistryRead hload hrows hdeclsAsc hcD hdeclSize
    (hcNames.trans hdispLen.symm) hdeclK hboot
  have hdecProj : decodeProjection (formatOfWith boot source fp) B = some V := by
    have result := writerProjectionRead hload hdecAllKeys hdecAllDisp hdecAllLvls hdecAllNats hdecAllStrs
      hfbPairsDec (hcPacked.symm ▸ hfbOK) hdecNodes hdecMeta hdecAllDecls hbootSec hbootDec.1
    rw [hdcount] at result
    exact result
  have levelHashes : ∀ i (hi : i < levelsView.size),
      (lh.val[i]'((hlhLen.trans hlvlLen.symm).symm ▸ hi)).val = levelHash levelsView[i] := by
    intro i hi
    have within : i < arenaLen input.t.u.levels := hlvlLen ▸ hi
    obtain ⟨u, cell, view⟩ := levelSource i within
    exact (hlhHash i (hlhLen.symm ▸ within) u cell).trans (congrArg levelHash view)
  have nameHashes : ∀ i (hi : i < keysView.size),
      (nh.val[i]'((hnhLen.trans hkeyLen.symm).symm ▸ hi)).val = keyHash keysView[i] := by
    intro i hi
    have within : i < tn.val := hkeyLen ▸ hi
    obtain ⟨k, cell, view⟩ := keySource i within
    exact hnhHash i (hnhLen.symm ▸ within) k keysView[i] cell view
  have displayHashes : ∀ i (hi : i < displayViewRows.size),
      (dh.val[i]'((hdhLen.trans hdispLen.symm).symm ▸ hi)).val = strHash displayViewRows[i] := by
    intro i hi
    have within : i < tn.val := hdispLen ▸ hi
    obtain ⟨nameCell, cell, view⟩ := displaySource i within
    exact hdhHash i (hdhLen.symm ▸ within) nameCell displayViewRows[i] cell view
  obtain ⟨hbaseL, hlookL⟩ := writerTableRead hTable hltbl hdecAllLvls hcLtbl hu64Ltbl
    (hlhLen.trans hlvlLen.symm) levelHashes
  obtain ⟨hbaseN, hlookN⟩ := writerTableRead hTable hntbl hdecAllKeys hcNtbl hu64Ntbl
    (hnhLen.trans hkeyLen.symm) nameHashes
  obtain ⟨hbaseD, hlookD⟩ := writerTableRead hTable hdtbl hdecAllDisp hcDtbl hu64Dtbl
    (hdhLen.trans hdispLen.symm) displayHashes
  -- Hints postcondition
  have hHn : dir.countOf PACKED_NODES = nodeCount.val := hcPacked.trans hnodeCountVal.symm
  have hHm : dir.countOf NAMES = nameCount.val := hcNames.trans (htnVal.trans hnameCountVal.symm)
  have hHr : (termList input.t.scope).map (·.bind nodeView) = V.nodes.toList.map some := by
    rw [hVn]; exact hnodesRows
  have hHk : V.keys.size = nameCount.val := by
    rw [hVk, hkeyLen, htnVal, hnameCountVal]
  have hHP := hHintsPost B dir V hHn hHm hcHints hcHtbl
  have hHP2 := hHP hu32Hints
  have hHP3 := hHP2 hu32Htbl
  obtain ⟨hbaseH, hhintIds⟩ := hHP3 hHr hHk
  have indexWords : wordsN idx.val = idxAfter (List.replicate tn.val 0) 0 es := by
    simpa only [hidx0, wordsN, List.map_replicate, show (0#u32 : U32).val = 0 from rfl,
      show (0#usize : Usize).val = 0 from rfl] using hidxA
  have indexLength : idx.val.length = tn.val := by
    simpa only [wordsN, List.length_map, idxAfter_length, List.length_replicate]
      using congrArg List.length indexWords
  obtain ⟨hcI, indexRead, -⟩ := writtenSection32 (hBdef.trans (congrArg bytesOfL hb))
    hdd h20 hmax (by decide) (by decide) hsec16 (stride := 1) rfl (by decide)
    (by simpa only [Nat.one_mul] using indexLength)
  have nameBounds : ∀ e ∈ es, e.1.val < tn.val := fun e he => by
    simpa only [hidx0, List.length_replicate] using hkeys e he
  obtain ⟨hdeclBound, hdeclIdx⟩ := writerDeclIndex hcI indexLength indexWords indexRead
    (hasc'.imp Nat.ne_of_lt) nameBounds hdeclSize (fun i hi => (hdeclK i hi).2)
  -- FREE_NAMES and key Nodup
  have hkeysNodup : V.keys.toList.Nodup := by
    apply nodup_of_inj_get
    intro i j hi hj heq
    have withinI : i < tn.val := hkeyLen ▸ (Array.length_toList ▸ hi)
    have withinJ : j < tn.val := hkeyLen ▸ (Array.length_toList ▸ hj)
    obtain ⟨ki, cellI, viewI⟩ := keySource i withinI
    obtain ⟨kj, cellJ, viewJ⟩ := keySource j withinJ
    simp only [Array.getElem_toList, hVk] at heq
    have equal : ki = kj := keyView_injective viewI (heq ▸ viewJ)
    exact hok.nameKeysNodup i j ki (hok.namesLenEq ▸ (htnVal ▸ withinI))
      (hok.namesLenEq ▸ (htnVal ▸ withinJ)) cellI (equal ▸ cellJ)
  obtain ⟨hfreePairwise, hfnAgree⟩ := writerFreeRows input hok hnodesRows hfnPerm
  -- Final assembly
  refine ⟨dir, V, hload, hdecProj, ?_, ⟨hbaseL, hbaseN, hbaseD, hbaseH⟩, hrows,
    ⟨hcPacked, hcExtra, hcLA, hcWM.trans hwml, hcNats, hcStrs, hcLevels, hcNames.trans htnVal,
     hpackRec, hextraRec,
     fun i hi w hw => (hu32LA i (hlal.symm ▸ hi)).trans
       (congrArg (fun word => some word.val) (hlaGet i (hlal.symm ▸ hi) w hw)),
     fun i hi w hw => (hu64WM i (hwml.symm ▸ hi)).trans
       (congrArg (fun word => some word.val) (hwmGet i (hwml.symm ▸ hi) w hw)),
     hdecNat, hdecStr, hbootSec⟩⟩
  refine ⟨⟨dir, hload, hkeysNodup, hlookN, hlookD, hlookL, hdeclsAsc, hdeclBound, hdeclIdx,
    hhintIds, hfreePairwise, fnPairs, hfnPairsDec, hfnAgree⟩, hmetaAgree, hbootDec.2⟩

/-- Complete assembly of `FreshWriterDecodes` from the 10 decomposed fresh section/table/hints specs
plus `FreshProof`'s declaration visit (`decls_fresh`, `decls_loop0_writes`, `sorted_sources_agrees`). -/
theorem fresh_writer_decodes_of_sections
    (hPacked : WritePackedNodesFreshSpec)
    (hExtra : WriteExtraFreshSpec)
    (hLevelArgs : WriteLevelArgsFreshSpec)
    (hWideMasks : WriteWideMasksFreshSpec)
    (hNats : WriteNatsFreshSpec)
    (hStrs : WriteStrsFreshSpec)
    (hDecode : PackedDecodeRoundTripSpec)
    (hLevels : WriteLevelsFreshSpec)
    (hNames : WriteNamesFreshSpec)
    (hTable : StorageTableSpec)
    (hHints : WriteHintsFreshSpec) :
    FreshWriterDecodes := by
  intro hkl W wi si abs input bootstrap sections tailBytes source w0 w val fp boot reg hs hfp hok hnew hbody hstream hchk hboot
  have hx0 := writer_new hs hnew
  unfold encodeBody at hbody
  obtain ⟨pool0, hp0, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r1, x1⟩, h1, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨fv, rfl⟩ := writer_successful_result r1 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨fnames, fbounds⟩ := fv
  obtain ⟨⟨r2, x2⟩, h2, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r2 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨⟨r3, x3⟩, h3, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r3 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨⟨r4, x4⟩, h4, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r4 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨⟨r5, x5, pool1⟩, h5, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r5 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨⟨r6, x6, pool2⟩, h6, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r6 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨⟨r7, x7⟩, h7, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨lh, rfl⟩ := writer_successful_result r7 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨aNm, haNm, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  have haNmEq : aNm = input.env.names := by
    unfold env.Environment.impl.names at haNm; exact (Result.ok_injective haNm).symm
  subst haNmEq
  obtain ⟨tn, htn, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  have htnVal := arena_len_of_bounded hok.namesBound htn
  obtain ⟨⟨r8, x8, pool3⟩, h8, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨hashes, rfl⟩ := writer_successful_result r8 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨nh, dh⟩ := hashes
  obtain ⟨⟨r9, x9, pool4⟩, h9, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨idx, rfl⟩ := writer_successful_result r9 hbody (by intro failure refused; rw [refused]; rfl)
  simp only [Std.bind_ok] at hbody
  obtain ⟨⟨r10, x10⟩, h10, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r10 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨s2, hs2, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  cases Result.ok_injective hs2
  obtain ⟨⟨r11, x11⟩, h11, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r11 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨s4, hs4, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  have hs4Eq : s4 = input.t.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs4
    exact (Result.ok_injective hs4).symm
  subst hs4Eq
  obtain ⟨nlen, hnlen, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  have hnlenVal : nlen.val = arenaLen input.t.scope.packed :=
    arena_len_of_bounded hok.termStoreWF.packed.bounded hnlen
  obtain ⟨nodeCount, hnodeCount, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨nameCount, hnameCount, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  have hnodeCountVal : nodeCount.val = arenaLen input.t.scope.packed := by
    rw [← hnlenVal]; exact narrow_val hnodeCount
  have hnameCountVal : nameCount.val = arenaLen input.env.names := by
    rw [← htnVal]; exact narrow_val hnameCount
  obtain ⟨oSum, hoSum, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨kSum, hkSum, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨oTot, hoTot, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨totalKeys, htotalKeys, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  have htotVal := writer_hint_keys hoSum hkSum hoTot htotalKeys
  obtain ⟨s5, hs5, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    cases Result.ok_injective hs5
    exact absurd (Result.ok_injective hbody) (by simp)
  | Ok _ =>
  cases Result.ok_injective hs5
  obtain ⟨ltbl, hltbl, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r13, x13⟩, h13, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r13 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨ntbl, hntbl, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r14, x14⟩, h14, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r14 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨dtbl, hdtbl, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r15, x15⟩, h15, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r15 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r16, x16⟩, h16, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r16 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r17, x17⟩, h17, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r17 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r18, x18⟩, h18, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r18 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨_, -, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨r19, x19⟩, h19, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r19 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨⟨r20, x20⟩, h20s, hfin⟩ := bind_eq_ok hbody
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r20 hfin (by intro failure refused; rw [refused]; rfl)
  exact freshWriterFromWrites hPacked hExtra hLevelArgs hWideMasks hNats hStrs hDecode hLevels hNames
    hTable hHints hkl wi si abs input bootstrap sections tailBytes source w val boot reg hs hfp hok hstream hchk hboot hx0 pool0
    hp0 x1 fnames fbounds h1 x2 h2 x3 h3 x4 h4 x5 pool1 h5 x6 pool2 h6 x7 lh h7 tn htnVal x8 pool3 nh
    dh h8 x9 pool4 idx h9 x10 h10 x11 h11 nodeCount nameCount hnameCount hnodeCountVal
    hnameCountVal totalKeys htotVal x12 h12 ltbl hltbl x13 h13 ntbl hntbl x14 h14 dtbl hdtbl x15
    h15 x16 h16 x17 h17 x18 h18 x19 h19 x20 h20s hfin

/-! ### 4. Proved section specs: `writePackedNodesFreshSpec`, `packedDecodeRoundTripSpec`, `writeHintsFreshSpec` -/

namespace PackedNodesFreshProof

section packed_nodes

theorem opt_some_bind_p {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

theorem list_mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a tl ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp [ih hbs]

theorem list_mapM_getElem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {i : Nat} (hi : i < xs.length) (hi' : i < ys.length) :
    f (xs[i]'hi) = some (ys[i]'hi') := by
  induction xs generalizing ys i with
  | nil => cases hi
  | cons a tl ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    cases i with
    | zero => exact hb
    | succ i' => exact ih hbs (by simpa using hi) (by simpa using hi')

theorem option_expect_some {T : Type} {o : Option T} {msg : Str} {x : T}
    (h : core.option.Option.expect o msg = Result.ok x) : o = some x := by
  unfold core.option.Option.expect at h
  cases o with
  | none => exact (fail_not_ok h).elim
  | some y => cases Result.ok_injective h; rfl

theorem sec_PACKED_NODES_val : flat.PACKED_NODES.val = PACKED_NODES := by
  unfold flat.PACKED_NODES PACKED_NODES; scalar_tac

theorem sec_FREE_NAMES_val : flat.FREE_NAMES.val = FREE_NAMES := by
  unfold flat.FREE_NAMES FREE_NAMES; scalar_tac

theorem sec_FREE_BOUNDS_val : flat.FREE_BOUNDS.val = FREE_BOUNDS := by
  unfold flat.FREE_BOUNDS FREE_BOUNDS; scalar_tac

theorem inlineFree_val (p : scope_backend.PackedNode) :
    (Layered.Terms.inlineFree p).val = p.flags.val / 2 := by
  unfold Layered.Terms.inlineFree
  rw [Layered.Terms.free_shift_val]
  change (p.flags.bv >>> (1 % 8)).toNat = p.flags.val / 2
  rw [BitVec.toNat_ushiftRight, show 1 % 8 = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rfl

theorem inlineFree_le_sat (p : scope_backend.PackedNode) :
    (Layered.Terms.inlineFree p).val ≤ scope_backend.FREE_SAT.val := by
  rw [inlineFree_val, Layered.Terms.free_sat_val]
  have hb : p.flags.val < 256 := by have := p.flags.hBounds; simpa [UScalarTy.numBits] using this
  have : (127#u8 : U8).val = 127 := U8.ofNatCore_val_eq _
  omega

theorem is_free_saturated_iff (p : scope_backend.PackedNode) :
    scope_backend.PackedNode.is_free_saturated p = Result.ok (decide (¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT)) := by
  unfold scope_backend.PackedNode.is_free_saturated
  rw [Layered.Terms.inline_free_eq, Std.bind_ok]
  congr 1
  have hle := inlineFree_le_sat p
  by_cases h : Layered.Terms.inlineFree p < scope_backend.FREE_SAT
  · have hlt : (Layered.Terms.inlineFree p).val < scope_backend.FREE_SAT.val := h
    have hne : Layered.Terms.inlineFree p ≠ scope_backend.FREE_SAT := fun he => by
      have := congrArg UScalar.val he; omega
    simp [h, hne]
  · have hge : ¬ (Layered.Terms.inlineFree p).val < scope_backend.FREE_SAT.val := h
    have heq : Layered.Terms.inlineFree p = scope_backend.FREE_SAT := UScalar.eq_of_val_eq (by omega)
    simp [heq]

theorem packedKind_eq_free (pk : scope_backend.PackedKind) :
    (pk = scope_backend.PackedKind.Free →
      scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk scope_backend.PackedKind.Free = Result.ok true) ∧
    (pk ≠ scope_backend.PackedKind.Free →
      scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk scope_backend.PackedKind.Free = Result.ok false) := by
  cases pk <;> constructor <;> intro h <;> first | rfl | exact absurd rfl h | cases h

theorem cast_u32_of_usize_val {u : Usize} (h : u.val ≤ U32.max) :
    (UScalar.cast UScalarTy.U32 u).val = u.val := by
  rw [UScalar.cast_val_eq]
  have hlt : u.val < 2 ^ UScalarTy.U32.numBits := by
    simp only [U32.max, U32.numBits, UScalarTy.numBits] at h ⊢; omega
  exact Nat.mod_eq_of_lt hlt

theorem termCell_free_iff {s : scope_backend.Storage} {i : Nat} {p : scope_backend.PackedNode}
    (hp : arenaCell s.packed i = some p) :
    (p.kind = .Free → termCell s i = some (.Free p.a)) ∧
    (p.kind ≠ .Free → ∀ v, termCell s i ≠ some (.Free v)) := by
  unfold termCell
  rw [hp, opt_some_bind_p]
  constructor
  · intro hk; simp [hk]
  · intro hne v h
    cases hk : p.kind <;> rw [hk] at h
    · cases h
    · exact absurd hk hne
    · cases h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
    · cases h
    · cases h
    · cases h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h

theorem freeBoundsOK_go_append (mid hi : Nat) (hmid : mid ≤ hi) :
    ∀ (a b : List (Nat × Nat)) (prev : Option Nat),
      (∀ p, prev = some p → p < mid) →
      freeBoundsOK.go mid prev a = true →
      freeBoundsOK.go hi none b = true →
      (∀ q ∈ b, mid ≤ q.1) →
      freeBoundsOK.go hi prev (a ++ b) = true := by
  intro a
  induction a with
  | nil =>
    intro b prev hprev _ hb hge
    cases b with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨id, bd⟩
      simp only [List.nil_append, freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      have hidGe : mid ≤ id := hge (id, bd) (List.mem_cons_self ..)
      refine ⟨⟨hb.1.1, hb.1.2.1, fun p hp => Nat.lt_of_lt_of_le (hprev p hp) hidGe⟩, hb.2⟩
  | cons hd tl ih =>
    intro b prev hprev ha hb hge
    rcases hd with ⟨id, bd⟩
    simp only [List.cons_append, freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    refine ⟨⟨Nat.lt_of_lt_of_le ha.1.1 hmid, ha.1.2.1, ha.1.2.2⟩, ?_⟩
    exact ih b (some id) (fun p hp => by cases Option.some.inj hp; exact ha.1.1) ha.2 hb hge

theorem freeBoundsOK_go_cons_strict (hi : Nat) (id bd : Nat) (rest : List (Nat × Nat))
    (hid : id < hi) (hbd : freeSat ≤ bd)
    (hrest : freeBoundsOK.go hi none rest = true)
    (hgt : ∀ q ∈ rest, id < q.1) :
    freeBoundsOK.go hi none ((id, bd) :: rest) = true := by
  simp only [freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hid, hbd, fun _ h => by cases h⟩, ?_⟩
  cases rest with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨id2, bd2⟩
    simp only [freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
    refine ⟨⟨hrest.1.1, hrest.1.2.1, fun p hp => by cases Option.some.inj hp; exact hgt (id2, bd2) (List.mem_cons_self ..)⟩, hrest.2⟩

theorem range'_add_one (a b : Nat) :
    List.range' a (b + 1) = List.range' a b ++ [a + b] := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [List.range'_succ, ih (a + 1)]
    conv => rhs; rw [List.range'_succ, List.cons_append]
    simp [show a + 1 + b = a + (b + 1) by omega]

theorem range'_zero_eq_range (n : Nat) : List.range' 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [range'_add_one, List.range_succ, ih, Nat.zero_add]

theorem list_range_split (n m : Nat) (h : n ≤ m) :
    List.range m = List.range n ++ List.range' n (m - n) := by
  have haux : ∀ k, List.range (n + k) = List.range n ++ List.range' n k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, range'_add_one, List.append_assoc]
  have hm : m = n + (m - n) := by omega
  conv => lhs; rw [hm]
  exact haux (m - n)

/-- Shared loop 1 specification for both fresh (`n = 0`) and extending (`n = base.PACKED_NODES`). -/
theorem write_packed_nodes_loop1_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (hs : SinkFollows wi si abs) (hok : WriterStoreOK input) :
    ∀ (iter : core.ops.range.Range Usize) (x0 : flat.writer.Writer W)
      (fn0 fb0 : alloc.vec.Vec U32)
      (res : (flat.writer.Writer W × alloc.vec.Vec U32 × alloc.vec.Vec U32) ⊕
        (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error × flat.writer.Writer W)),
      iter.end.val = arenaLen input.t.scope.packed →
      iter.start.val ≤ iter.end.val →
      snapshot.encode.write_packed_nodes_loop1 wi si iter x0 input fn0 fb0 = Result.ok res →
      match res with
      | .inr (r, _) => ∀ v, r ≠ .Ok v
      | .inl (x1, fn1, fb1) =>
        (∃ fnSuf : List U32,
          fn1.val = fn0.val ++ fnSuf ∧
          let fnPairs := (List.range' iter.start.val (iter.end.val - iter.start.val)).filterMap fun i =>
            match termCell input.t.scope i with
            | some (.Free v) => some (v.val, i)
            | _ => none
          fnSuf.length = 2 * fnPairs.length ∧
          ∀ k (hk : k < fnPairs.length) (h0 : 2 * k < fnSuf.length) (h1 : 2 * k + 1 < fnSuf.length),
            (fnSuf[2 * k]'h0).val = fnPairs[k].1 ∧ (fnSuf[2 * k + 1]'h1).val = fnPairs[k].2) ∧
        (∃ fbSuf : List U32, ∃ fbPairs : List (Nat × Nat),
          fb1.val = fb0.val ++ fbSuf ∧
          fbSuf.length = 2 * fbPairs.length ∧
          (∀ k (hk : k < fbPairs.length) (h0 : 2 * k < fbSuf.length) (h1 : 2 * k + 1 < fbSuf.length),
            (fbSuf[2 * k]'h0).val = fbPairs[k].1 ∧ (fbSuf[2 * k + 1]'h1).val = fbPairs[k].2) ∧
          freeBoundsOK.go (arenaLen input.t.scope.packed) none fbPairs = true ∧
          (∀ q ∈ fbPairs, iter.start.val ≤ q.1) ∧
          (∀ i (_hi1 : iter.start.val ≤ i) (_hi2 : i < iter.end.val) (p : scope_backend.PackedNode) (e f : U32),
            e.val = i → arenaCell input.t.scope.packed i = some p →
            ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
            scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
            (i, f.val) ∈ fbPairs)) ∧
        ∀ d0 c0, WriterAt abs x0 d0 c0 →
          ∃ d1 c1, ∃ ws : List U32,
            WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
            (∀ j, j ≠ PACKED_NODES - 1 → secView d1 c1 j = secView d0 c0 j) ∧
            secView d1 c1 (PACKED_NODES - 1) = secView d0 c0 (PACKED_NODES - 1) ++ leBytes32 ws ∧
            ws.length = 4 * (iter.end.val - iter.start.val) ∧
            ∀ i (p : scope_backend.PackedNode), iter.start.val ≤ i → i < iter.end.val →
              arenaCell input.t.scope.packed i = some p →
              ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
                (ws.drop (4 * (i - iter.start.val))).take 4 = rw.val := by
  partial_induct snapshot.encode.write_packed_nodes_loop1
  intro loop ih iter x0 fn0 fb0 res hend hle hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨hstep, hdone⟩ := range_next_usize hnext
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨rfl, hst1, hend1⟩ := hstep hlt
    obtain ⟨p, hp, hcall1⟩ := bind_eq_ok hcall1
    have hpCell : arenaCell input.t.scope.packed iter.start.val = some p := by
      unfold scope_backend.Storage.packed_uncached at hp
      obtain ⟨er, hg, hr⟩ := bind_eq_ok hp
      exact arena_uncached_eq hok.packedUncached (by omega) hg hr
    obtain ⟨pk, hpk, hcall1⟩ := bind_eq_ok hcall1
    unfold scope_backend.PackedNode.impl.kind at hpk; cases Result.ok_injective hpk
    obtain ⟨bF, hbF, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨⟨fnMid, iter2⟩, hfnStep, hcall2⟩ := bind_eq_ok hcall1
    have hidxU32 : (UScalar.cast UScalarTy.U32 iter.start).val = iter.start.val :=
      cast_u32_of_usize_val (by have := hok.packedBound; omega)
    have hfnSpec : iter2 = iter1 ∧
        (p.kind = .Free → fnMid.val = fn0.val ++ [p.a, UScalar.cast .U32 iter.start]) ∧
        (p.kind ≠ .Free → fnMid.val = fn0.val) := by
      by_cases hfk : p.kind = .Free
      · rw [(packedKind_eq_free p.kind).1 hfk] at hbF; cases Result.ok_injective hbF
        simp only [↓reduceIte] at hfnStep
        obtain ⟨u, hu, hfnStep⟩ := bind_eq_ok hfnStep
        unfold scope_backend.PackedNode.unary at hu; cases Result.ok_injective hu
        obtain ⟨i3, hi3, hfnStep⟩ := bind_eq_ok hfnStep
        simp only [lift] at hi3; cases Result.ok_injective hi3
        obtain ⟨b1, hb1, hfnStep⟩ := bind_eq_ok hfnStep
        have htcF : termCell input.t.scope iter.start.val = some (.Free p.a) :=
          (termCell_free_iff hpCell).1 hfk
        have hcanon : scope_backend.Storage.is_canonical_free input.t.scope p.a (UScalar.cast .U32 iter.start) = Result.ok true :=
          (hok.freeCanon (UScalar.cast .U32 iter.start) p.a (by rw [hidxU32]; omega)).1 (by rw [hidxU32]; exact htcF)
        rw [hcanon] at hb1; cases Result.ok_injective hb1
        simp only [↓reduceIte] at hfnStep
        obtain ⟨v1, hv1, hfnStep⟩ := bind_eq_ok hfnStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfnStep)
        obtain ⟨u2, hu2, hv1⟩ := bind_eq_ok hv1
        unfold scope_backend.PackedNode.unary at hu2; cases Result.ok_injective hu2
        obtain ⟨i5, hi5, hv1⟩ := bind_eq_ok hv1
        simp only [lift] at hi5; cases Result.ok_injective hi5
        obtain ⟨sl, hsl, hv1⟩ := bind_eq_ok hv1
        simp only [lift] at hsl; cases Result.ok_injective hsl
        have hext := Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hv1
        refine ⟨rfl, fun _ => by simpa [Array.to_slice] using hext, fun h => absurd hfk h⟩
      · rw [(packedKind_eq_free p.kind).2 hfk] at hbF; cases Result.ok_injective hbF
        simp only [Bool.false_eq_true, ↓reduceIte] at hfnStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfnStep)
        exact ⟨rfl, fun h => absurd h hfk, fun _ => rfl⟩
    obtain ⟨hiterEq, hfnFree, hfnNotFree⟩ := hfnSpec
    subst iter2
    obtain ⟨bSat, hbSat, hcall1⟩ := bind_eq_ok hcall2
    rw [is_free_saturated_iff] at hbSat; cases Result.ok_injective hbSat
    obtain ⟨fbMid, hfbStep, hcall1⟩ := bind_eq_ok hcall1
    have hfbSpec :
        (¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
          ∃ bd : U32,
            scope_backend.Storage.free_bound_lookup input.t.scope (UScalar.cast .U32 iter.start) = Result.ok (some bd) ∧
            freeSat ≤ bd.val ∧
            fbMid.val = fb0.val ++ [UScalar.cast .U32 iter.start, bd]) ∧
        (Layered.Terms.inlineFree p < scope_backend.FREE_SAT → fbMid.val = fb0.val) := by
      by_cases hsat : Layered.Terms.inlineFree p < scope_backend.FREE_SAT
      · simp only [hsat, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hfbStep
        cases Result.ok_injective hfbStep
        exact ⟨fun h => absurd hsat h, fun _ => rfl⟩
      · simp only [hsat, not_false_eq_true, decide_true, ↓reduceIte] at hfbStep
        obtain ⟨i2, hi2, hfbStep⟩ := bind_eq_ok hfbStep
        simp only [lift] at hi2; cases Result.ok_injective hi2
        obtain ⟨o1, ho1, hfbStep⟩ := bind_eq_ok hfbStep
        obtain ⟨bd, hbd, hfbStep⟩ := bind_eq_ok hfbStep
        have hoSome : o1 = some bd := option_expect_some hbd
        rw [hoSome] at ho1
        obtain ⟨i3, hi3, hfbStep⟩ := bind_eq_ok hfbStep
        simp only [lift] at hi3; cases Result.ok_injective hi3
        obtain ⟨sl, hsl, hfbStep⟩ := bind_eq_ok hfbStep
        simp only [lift] at hsl; cases Result.ok_injective hsl
        have hext := Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hfbStep
        obtain ⟨p', raw', hp', _, _, _, hsatDec⟩ := hok.termDecodes (UScalar.cast .U32 iter.start) (by rw [hidxU32]; omega)
        rw [hidxU32, hpCell] at hp'; cases Option.some.inj hp'
        obtain ⟨f0, hf0, h127, _⟩ := hsatDec hsat
        have hbdEq : f0 = bd := Option.some.inj (Result.ok_injective (hf0.symm.trans ho1))
        subst hbdEq
        exact ⟨fun _ => ⟨f0, ho1, by simpa [freeSat] using h127, by simpa [Array.to_slice] using hext⟩,
          fun h => absurd h hsat⟩
    obtain ⟨rwArr, hrw, hcall1⟩ := bind_eq_ok hcall1
    obtain ⟨slW, hslW, hcall1⟩ := bind_eq_ok hcall1
    simp only [lift] at hslW; cases Result.ok_injective hslW
    obtain ⟨⟨r, xmid⟩, hput, hcall1⟩ := bind_eq_ok hcall1
    cases r with
    | Err _ =>
      cases Result.ok_injective hcall1
      intro v hv; cases hv
    | Ok _ =>
      have hih := ih iter1 xmid fnMid fbMid res (by rw [hend1]; exact hend) (by rw [hend1]; omega) hcall1
      cases res with
      | inr p => exact hih
      | inl t =>
        rcases t with ⟨x1, fn1, fb1⟩
        obtain ⟨hfnIH, hfbIH, hwrIH⟩ := hih
        constructor
        · obtain ⟨fnSufR, hfn1Eq, hfnRLen, hfnRAt⟩ := hfnIH
          have hrangeStep : List.range' iter.start.val (iter.end.val - iter.start.val) =
              iter.start.val :: List.range' iter1.start.val (iter1.end.val - iter1.start.val) := by
            have hsub : iter.end.val - iter.start.val = (iter1.end.val - iter1.start.val) + 1 := by
              rw [hend1]; omega
            rw [hsub, List.range'_succ, hst1]
          by_cases hfk : p.kind = .Free
          · have htcF : termCell input.t.scope iter.start.val = some (.Free p.a) :=
              (termCell_free_iff hpCell).1 hfk
            refine ⟨[p.a, UScalar.cast .U32 iter.start] ++ fnSufR,
              by rw [hfn1Eq, hfnFree hfk, List.append_assoc], ?_, ?_⟩
            · simp only [hrangeStep, List.filterMap_cons, htcF, List.length_cons, List.length_append]
              rw [hfnRLen]; dsimp only [List.length]; omega
            · intro k hk h0 h1
              simp only [hrangeStep, List.filterMap_cons, htcF] at hk ⊢
              cases k with
              | zero =>
                simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.getElem_cons_zero,
                  List.getElem_cons_succ, hidxU32, and_self]
              | succ k' =>
                have hk' : k' < ((List.range' iter1.start.val (iter1.end.val - iter1.start.val)).filterMap fun i =>
                    match termCell input.t.scope i with
                    | some (.Free v) => some (v.val, i)
                    | _ => none).length := by simp [List.length_cons] at hk; exact hk
                have h0' : 2 * k' < fnSufR.length := by rw [hfnRLen]; omega
                have h1' : 2 * k' + 1 < fnSufR.length := by rw [hfnRLen]; omega
                have hpair := hfnRAt k' hk' h0' h1'
                simpa [Nat.mul_succ, Nat.add_assoc] using hpair
          · have htcNF : (match termCell input.t.scope iter.start.val with
                | some (.Free v) => some (v.val, iter.start.val)
                | _ => none) = none := by
              cases htc : termCell input.t.scope iter.start.val with
              | none => rfl
              | some nd =>
                cases nd with
                | Free v => exact absurd htc ((termCell_free_iff hpCell).2 hfk v)
                | _ => rfl
            refine ⟨fnSufR, by rw [hfn1Eq, hfnNotFree hfk], ?_, ?_⟩
            · simp only [hrangeStep, List.filterMap_cons, htcNF]; exact hfnRLen
            · intro k hk h0 h1
              simp only [hrangeStep, List.filterMap_cons, htcNF] at hk ⊢
              exact hfnRAt k hk h0 h1
        constructor
        · obtain ⟨fbSufR, fbPairsR, hfb1Eq, hfbRLen, hfbRAt, hfbROK, hfbRGe, hfbRCov⟩ := hfbIH
          by_cases hsat : Layered.Terms.inlineFree p < scope_backend.FREE_SAT
          · refine ⟨fbSufR, fbPairsR, by rw [hfb1Eq, hfbSpec.2 hsat], hfbRLen, hfbRAt, hfbROK,
              fun q hq => by have := hfbRGe q hq; omega, fun i hi1 hi2 p' e f he hp' hsat' hf => ?_⟩
            by_cases heq : i = iter.start.val
            · subst heq; rw [hpCell] at hp'; cases Option.some.inj hp'; exact absurd hsat hsat'
            · exact hfbRCov i (by omega) (by rw [hend1]; exact hi2) p' e f he hp' hsat' hf
          · obtain ⟨bd, hbdLk, hbdSat, hfbMidEq⟩ := hfbSpec.1 hsat
            refine ⟨[UScalar.cast .U32 iter.start, bd] ++ fbSufR, (iter.start.val, bd.val) :: fbPairsR,
              by rw [hfb1Eq, hfbMidEq, List.append_assoc],
              by rw [List.length_append, List.length_cons, hfbRLen]; dsimp only [List.length]; omega,
              fun k hk h0 h1 => ?_,
              freeBoundsOK_go_cons_strict (arenaLen input.t.scope.packed) iter.start.val bd.val fbPairsR
                (by omega) hbdSat hfbROK (fun q hq => by have := hfbRGe q hq; omega),
              fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq
                · exact Nat.le_refl _
                · have := hfbRGe q hq; omega,
              fun i hi1 hi2 p' e f he hp' hsat' hf => ?_⟩
            · cases k with
              | zero =>
                simp only [Nat.mul_zero, Nat.zero_add, List.cons_append, List.getElem_cons_zero,
                  List.getElem_cons_succ, hidxU32, and_self]
              | succ k' =>
                have hk' : k' < fbPairsR.length := by simpa [List.length_cons] using hk
                have h0' : 2 * k' < fbSufR.length := by rw [hfbRLen]; omega
                have h1' : 2 * k' + 1 < fbSufR.length := by rw [hfbRLen]; omega
                simpa [Nat.mul_succ, Nat.add_assoc] using hfbRAt k' hk' h0' h1'
            · by_cases heq : i = iter.start.val
              · subst heq
                have heEq : e = UScalar.cast .U32 iter.start := UScalar.eq_of_val_eq (by rw [he, hidxU32])
                rw [heEq] at hf
                have hfEq : bd = f := Option.some.inj (Result.ok_injective (hbdLk.symm.trans hf))
                subst hfEq
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hfbRCov i (by omega) (by rw [hend1]; exact hi2) p' e f he hp' hsat' hf)
        · intro d0 c0 hx0
          obtain ⟨dmid, cmid, hxmid, hdm0, hother1, hsec1⟩ := writer_u32s_view hs hx0 hput
          rw [show flat.PACKED_NODES.val = PACKED_NODES from sec_PACKED_NODES_val] at hother1 hsec1
          obtain ⟨d1, c1, wsRest, hx1, hdm1, hother2, hsec2, hlenRest, hcellRest⟩ := hwrIH dmid cmid hxmid
          have hrwLen : rwArr.val.length = 4 := rwArr.property
          refine ⟨d1, c1, rwArr.val ++ wsRest, hx1, Nat.le_trans hdm0 hdm1,
            fun j hj => (hother2 j hj).trans (hother1 j hj),
            by rw [hsec2, hsec1, List.append_assoc, leBytes32_append]; simp [Array.to_slice],
            by rw [List.length_append, hrwLen, hlenRest, hst1, hend1]; omega,
            fun i p' hge hi hcell => ?_⟩
          by_cases heq : i = iter.start.val
          · subst heq
            rw [hpCell] at hcell; cases Option.some.inj hcell
            refine ⟨rwArr, hrw, ?_⟩
            simp only [Nat.sub_self, Nat.mul_zero, List.drop_zero]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          · have hsub : 4 * (i - iter.start.val) = 4 + 4 * (i - iter1.start.val) := by omega
            obtain ⟨rw', hrw', htake⟩ := hcellRest i p' (by omega) (by rw [hend1]; exact hi) hcell
            refine ⟨rw', hrw', ?_⟩
            rw [hsub, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hrwLen, Nat.add_sub_cancel_left]
            exact htake
  · obtain ⟨ho, _⟩ := hdone (by omega)
    rw [ho] at hcall1
    cases Result.ok_injective hcall1
    have hsub0 : iter.end.val - iter.start.val = 0 := by omega
    refine ⟨⟨[], by simp, by simp [hsub0], fun k hk => by simp [hsub0] at hk⟩,
      ⟨[], [], by simp, rfl, (fun k hk => by simp at hk), rfl, (fun _ h => by cases h),
        (fun i hi1 hi2 _ _ _ _ _ _ _ => by omega)⟩,
      fun d0 c0 hx0 => ⟨d0, c0, [], hx0, Nat.le_refl _, (fun _ _ => rfl), by simp [leBytes32],
        by simp [hsub0], (fun i _ hge hi _ => by omega)⟩⟩

theorem writePackedNodesFreshSpec : WritePackedNodesFreshSpec := by
  intro W wi si abs input x0 x1 fnames fbounds hs hok hcall d0 c0 hx0
  unfold snapshot.encode.write_packed_nodes at hcall
  simp only [Std.bind_ok] at hcall
  obtain ⟨sc, hsc, hcall⟩ := bind_eq_ok hcall
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsc; cases Result.ok_injective hsc
  obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
  have hnVal : n.val = arenaLen input.t.scope.packed := by
    unfold scope_backend.Storage.node_len at hn
    exact arena_len_of_bounded hok.termStoreWF.packed.bounded hn
  obtain ⟨s2, hloop, hcall⟩ := bind_eq_ok hcall
  have h0val : (0#usize : Usize).val = 0 := Usize.ofNatCore_val_eq _
  have hspec := write_packed_nodes_loop1_spec wi si abs input hs hok
    { start := 0#usize, «end» := n } x0 (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) s2
    hnVal (by dsimp only; omega) hloop
  cases s2 with
  | inr p =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk (hspec (fnames, fbounds))
  | inl t =>
    rcases t with ⟨x2, fn1, fb1⟩
    obtain ⟨hOk, hxEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hOk)
    subst hxEq
    obtain ⟨⟨fnSuf, hfn1Eq, hfnLen, hfnAt⟩, ⟨fbSuf, fbPairs, hfb1Eq, hfbLen, hfbAt, hfbOK, -, hfbCov⟩, hwr⟩ := hspec
    obtain ⟨d1, c1, ws, hx1, hd01, hother, hsec, hwsLen, hwsAt⟩ := hwr d0 c0 hx0
    have hfnNil : (alloc.vec.Vec.new U32).val = [] := rfl
    rw [hfnNil, List.nil_append] at hfn1Eq hfb1Eq
    have hrangeEq : List.range' (0#usize : Usize).val (n.val - (0#usize : Usize).val) =
        List.range (arenaLen input.t.scope.packed) := by
      rw [h0val, Nat.sub_zero, hnVal, range'_zero_eq_range]
    refine ⟨d1, c1, ws, hx1, hd01, hother, hsec,
      by rw [hwsLen, h0val, Nat.sub_zero, hnVal],
      fun i hi p hp => by
        have hws' := hwsAt i p (by dsimp only; omega) (by dsimp only; omega) hp
        simpa [h0val] using hws',
      ⟨(List.range (arenaLen input.t.scope.packed)).filterMap (fun i =>
          match termCell input.t.scope i with
          | some (.Free v) => some (v.val, i)
          | _ => none),
        by rw [hfn1Eq, hfnLen]; dsimp only; rw [hrangeEq],
        fun k hk h0 h1 => by
          have hk' : k < ((List.range' (0#usize : Usize).val (n.val - (0#usize : Usize).val)).filterMap fun i =>
              match termCell input.t.scope i with
              | some (.Free v) => some (v.val, i)
              | _ => none).length := by rwa [hrangeEq]
          have h0' : 2 * k < fnSuf.length := by rwa [← hfn1Eq]
          have h1' : 2 * k + 1 < fnSuf.length := by rwa [← hfn1Eq]
          have hp := hfnAt k hk' h0' h1'
          have haux : ∀ (l : List U32) (hl : l = fnSuf) (r : List Nat) (hr : r = List.range (arenaLen input.t.scope.packed))
              (h0l : 2 * k < l.length) (h1l : 2 * k + 1 < l.length)
              (hkr : k < (r.filterMap fun i => match termCell input.t.scope i with | some (.Free v) => some (v.val, i) | _ => none).length),
              (l[2 * k]'h0l).val = (fnSuf[2 * k]'h0').val ∧ (l[2 * k + 1]'h1l).val = (fnSuf[2 * k + 1]'h1').val ∧
              ((r.filterMap fun i => match termCell input.t.scope i with | some (.Free v) => some (v.val, i) | _ => none)[k]'hkr) =
              (((List.range (arenaLen input.t.scope.packed)).filterMap fun i => match termCell input.t.scope i with | some (.Free v) => some (v.val, i) | _ => none)[k]'hk) := by
            rintro _ rfl _ rfl _ _ _; exact ⟨rfl, rfl, rfl⟩
          have ⟨ha, hb, hc⟩ := haux fn1.val hfn1Eq _ hrangeEq h0 h1 hk'
          exact ⟨ha.trans (hp.1.trans (congrArg Prod.fst hc)), hb.trans (hp.2.trans (congrArg Prod.snd hc))⟩,
        List.Perm.refl _⟩,
      ⟨fbPairs, by rw [hfb1Eq, hfbLen],
        fun k hk h0 h1 => by simpa [hfb1Eq] using hfbAt k hk (by rwa [← hfb1Eq]) (by rwa [← hfb1Eq]),
        hfbOK,
        fun i hi p e f he hp hsat hf => hfbCov i (by dsimp only; omega) (by dsimp only; omega) p e f he hp hsat hf⟩⟩


end packed_nodes

end PackedNodesFreshProof

theorem writePackedNodesFreshSpec : WritePackedNodesFreshSpec :=
  PackedNodesFreshProof.writePackedNodesFreshSpec

namespace PackedDecodeRTProof

section packed_rt

private def kindNat : scope_backend.PackedKind → Nat
  | .Bound => 0
  | .Free => 1
  | .«Sort» => 2
  | .Const => 3
  | .App => 4
  | .Lam => 5
  | .Pi => 6
  | .Let => 7
  | .Proj => 8
  | .Nat => 9
  | .Str => 10

private theorem packedKind_to_u8_val (k : scope_backend.PackedKind) :
    ∃ u : U8, scope_backend.PackedKind.to_u8 k = Result.ok u ∧ u.val = kindNat k := by
  cases k <;> exact ⟨_, rfl, by decide⟩

private theorem opt_some_bind {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem nat_or_shift_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h1and : ∀ n, (1 &&& n != 0) = decide (n % 2 = 1) := by
    intro n
    have hmod : 1 &&& n = n % 2 := by
      rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod n 1
    rw [hmod]
    have hlt2 : n % 2 < 2 := Nat.mod_lt n (by decide)
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hadd : (a + b * 2 ^ k).testBit i =
      if i < k then a.testBit i else b.testBit (i - k) := by
    rw [Nat.testBit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      h1and, h1and, h1and]
    by_cases hi : i < k
    · rw [ite_eq_left hi]
      have hdiv : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hmul : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hdiv, show b * (2 ^ i * 2 ^ (k - i)) = 2 ^ i * (b * 2 ^ (k - i)) by ring,
          Nat.add_mul_div_left _ _ hpos]
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have heven : (b * 2 ^ (k - i)) % 2 = 0 := by
        rw [h2, show b * (2 * 2 ^ (k - i - 1)) = 2 * (b * 2 ^ (k - i - 1)) by ring, Nat.mul_mod_right]
      rw [hmul, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · rw [ite_eq_right hi]
      have hdiv : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]
      have hposK : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [hdiv, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hposK, Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hadd]
  by_cases hi : i < k
  · rw [ite_eq_left hi]
    have hmul0 : (b * 2 ^ k).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1and]
      have hdiv : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      rw [hdiv, show b * (2 ^ i * 2 ^ (k - i)) = (b * 2 ^ (k - i)) * 2 ^ i by ring, Nat.mul_div_cancel _ hpos]
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have heven : (b * 2 ^ (k - i)) % 2 = 0 := by
        rw [h2, show b * (2 * 2 ^ (k - i - 1)) = 2 * (b * 2 ^ (k - i - 1)) by ring, Nat.mul_mod_right]
      simp [heven]
    simp [hmul0]
  · rw [ite_eq_right hi]
    have ha0 : a.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    have hmul : (b * 2 ^ k).testBit i = b.testBit (i - k) := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]
      have hposK : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [hdiv, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hposK]
    simp [ha0, hmul]

private theorem packedNode_to_raw_words_spec (p : scope_backend.PackedNode) :
    ∃ rw : Array U32 4#usize,
      scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
      wordsN rw.val = [p.a.val, p.b.val, p.u.val, kindNat p.kind + p.flags.val * 256 + p.rng.val * 65536] := by
  obtain ⟨k8, hk8, hkVal⟩ := packedKind_to_u8_val p.kind
  have hklt : k8.val < 256 := by have := k8.hBounds; simpa [UScalarTy.numBits] using this
  have hflt : p.flags.val < 256 := by have := p.flags.hBounds; simpa [UScalarTy.numBits] using this
  have hrlt : p.rng.val < 65536 := by have := p.rng.hBounds; simpa [UScalarTy.numBits] using this
  have hcastk : (core.convert.num.FromU32U8.from k8).val = k8.val := by
    unfold core.convert.num.FromU32U8.from
    change (BitVec.setWidth 32 k8.bv).toNat = k8.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hcastf : (UScalar.cast UScalarTy.U32 p.flags).val = p.flags.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hcastr : (UScalar.cast UScalarTy.U32 p.rng).val = p.rng.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hshf : (UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.flags) 8#i32).val = p.flags.val * 256 := by
    change ((UScalar.cast UScalarTy.U32 p.flags).bv <<< (8 % 32)).toNat = p.flags.val * 256
    rw [BitVec.toNat_shiftLeft]
    have hv : (UScalar.cast UScalarTy.U32 p.flags).bv.toNat = p.flags.val := hcastf
    rw [hv, show 8 % 32 = 8 by decide, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hshr : (UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.rng) 16#i32).val = p.rng.val * 65536 := by
    change ((UScalar.cast UScalarTy.U32 p.rng).bv <<< (16 % 32)).toNat = p.rng.val * 65536
    rw [BitVec.toNat_shiftLeft]
    have hv : (UScalar.cast UScalarTy.U32 p.rng).bv.toNat = p.rng.val := hcastr
    rw [hv, show 16 % 32 = 16 by decide, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hor1 : (core.convert.num.FromU32U8.from k8 ||| UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.flags) 8#i32).val =
      k8.val + p.flags.val * 256 := by
    rw [UScalar.val_or, hcastk, hshf]
    simpa [Nat.shiftLeft_eq] using nat_or_shift_eq_add k8.val p.flags.val 8 (by omega)
  have hor2 : ((core.convert.num.FromU32U8.from k8 ||| UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.flags) 8#i32) |||
      UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.rng) 16#i32).val =
      kindNat p.kind + p.flags.val * 256 + p.rng.val * 65536 := by
    rw [UScalar.val_or, hor1, hshr, hkVal]
    simpa [Nat.shiftLeft_eq] using nat_or_shift_eq_add (kindNat p.kind + p.flags.val * 256) p.rng.val 16 (by rw [← hkVal]; omega)
  let mwU32 : U32 :=
    (core.convert.num.FromU32U8.from k8 ||| UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.flags) 8#i32) |||
      UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.rng) 16#i32
  refine ⟨Aeneas.Std.Array.make 4#usize ([p.a, p.b, p.u, mwU32]), ?_, ?_⟩
  · unfold scope_backend.PackedNode.to_raw_words
    rw [hk8]; simp only [lift, Std.bind_ok]; rfl
  · simp only [wordsN, Aeneas.Std.Array.make, Aeneas.Std.Array.from_val, List.map_cons, List.map_nil, mwU32, hor2]

private theorem u32_and_wideBit_zero_iff (x : U32) :
    (x &&& 2147483648#u32) = 0#u32 ↔ x.val / wideBit % 2 = 0 := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hwb : (2147483648#u32 : U32).val = 2 ^ 31 := by decide
  have h0 : (0#u32 : U32).val = 0 := by decide
  have hand : (x &&& 2147483648#u32).val = if x.val < 2 ^ 31 then 0 else 2 ^ 31 := by
    rw [UScalar.val_and, hwb]
    have htest : ∀ k, (x.val &&& 2 ^ 31).testBit k = (if x.val < 2 ^ 31 then 0 else 2 ^ 31).testBit k := by
      intro k
      rw [Nat.testBit_and]
      by_cases hk : k = 31
      · subst hk
        simp only [Nat.testBit_two_pow_self, Bool.and_true]
        split
        · rename_i hlt; simp [Nat.testBit_eq_false_of_lt hlt, Nat.zero_testBit]
        · rename_i hge
          have hbit : x.val.testBit 31 = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show x.val / 2 ^ 31 = 1 by omega]; rfl
          rw [hbit]; decide
      · have hne : (2 ^ 31).testBit k = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk)
        rw [hne, Bool.and_false]
        split
        · simp [Nat.zero_testBit]
        · exact hne.symm
    exact Nat.eq_of_testBit_eq htest
  unfold wideBit
  constructor
  · intro h
    have hv := congrArg UScalar.val h
    rw [hand, h0] at hv
    split at hv <;> omega
  · intro h
    apply UScalar.eq_of_val_eq
    rw [hand, h0, ite_eq_left (by omega)]

private theorem u32_and_low31_val (x : U32) :
    (x &&& 2147483647#u32).val = x.val % wideBit := by
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hm : (2147483647#u32 : U32).val = 2 ^ 31 - 1 := by decide
  rw [UScalar.val_and, hm, wideBit, Nat.and_two_pow_sub_one_eq_mod]

private theorem u32_and_hex_wide_eq (x : U32) :
    (x &&& 0x80000000#u32) = (x &&& 2147483648#u32) := rfl

private theorem inlineFree_val (p : scope_backend.PackedNode) :
    (Layered.Terms.inlineFree p).val = p.flags.val / 2 := by
  unfold Layered.Terms.inlineFree
  rw [Layered.Terms.free_shift_val]
  change (p.flags.bv >>> (1 % 8)).toNat = p.flags.val / 2
  rw [BitVec.toNat_ushiftRight, show 1 % 8 = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rfl

private theorem list_mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a tl ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp [ih hbs]

private theorem list_mapM_getElem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {i : Nat} (hi : i < xs.length) (hi' : i < ys.length) :
    f (xs[i]'hi) = some (ys[i]'hi') := by
  induction xs generalizing ys i with
  | nil => cases hi
  | cons a tl ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    cases i with
    | zero => exact hb
    | succ i' => exact ih hbs (by simpa using hi) (by simpa using hi')

private theorem list_mapM_of_forall {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length) (hi' : i < ys.length), f (xs[i]'hi) = some (ys[i]'hi')) :
    xs.mapM f = some ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a tl ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have h0 : f a = some b := by simpa using h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have htl := ih (by simpa using hlen) (fun i hi hi' => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi'))
      simp only [List.mapM_cons, h0, opt_some_bind, htl]; rfl

private theorem u8_and_one_zero_iff (x : U8) :
    (x &&& 1#u8) = 0#u8 ↔ x.val % 2 = 0 := by
  have h1 : (1#u8 : U8).val = 1 := by decide
  have h0 : (0#u8 : U8).val = 0 := by decide
  have hand : (x &&& 1#u8).val = x.val % 2 := by
    rw [UScalar.val_and, h1]
    exact Nat.and_two_pow_sub_one_eq_mod x.val 1
  constructor
  · intro h; have := congrArg UScalar.val h; rw [hand, h0] at this; exact this
  · intro h; apply UScalar.eq_of_val_eq; rw [hand, h0]; exact h

private theorem rawTerm_occurs_pred (raw : RawTerm) :
    0 < raw.looseBound → raw.Occurs (raw.looseBound - 1) := by
  induction raw with
  | bound j =>
    intro _; simp [RawTerm.looseBound, RawTerm.Occurs]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ =>
    intro h; simp [RawTerm.looseBound] at h
  | app f a ihf iha =>
    intro h
    simp only [RawTerm.looseBound] at h ⊢
    by_cases hle : a.looseBound ≤ f.looseBound
    · rw [Nat.max_eq_left hle] at h ⊢; exact Or.inl (ihf h)
    · rw [Nat.max_eq_right (by omega)] at h ⊢; exact Or.inr (iha h)
  | lam d b ihd ihb =>
    intro h
    simp only [RawTerm.looseBound] at h ⊢
    by_cases hle : b.looseBound - 1 ≤ d.looseBound
    · rw [Nat.max_eq_left hle] at h ⊢; exact Or.inl (ihd h)
    · rw [Nat.max_eq_right (by omega)] at h ⊢
      have hb : 0 < b.looseBound := by omega
      have hocc := ihb hb
      have hidx : b.looseBound - 1 - 1 + 1 = b.looseBound - 1 := by omega
      exact Or.inr (by rw [hidx]; exact hocc)
  | pi d b ihd ihb =>
    intro h
    simp only [RawTerm.looseBound] at h ⊢
    by_cases hle : b.looseBound - 1 ≤ d.looseBound
    · rw [Nat.max_eq_left hle] at h ⊢; exact Or.inl (ihd h)
    · rw [Nat.max_eq_right (by omega)] at h ⊢
      have hb : 0 < b.looseBound := by omega
      have hocc := ihb hb
      have hidx : b.looseBound - 1 - 1 + 1 = b.looseBound - 1 := by omega
      exact Or.inr (by rw [hidx]; exact hocc)
  | letE t v b iht ihv ihb =>
    intro h
    simp only [RawTerm.looseBound] at h ⊢
    by_cases h1 : max v.looseBound (b.looseBound - 1) ≤ t.looseBound
    · rw [Nat.max_eq_left h1] at h ⊢; exact Or.inl (iht h)
    · rw [Nat.max_eq_right (by omega)] at h ⊢
      by_cases h2 : b.looseBound - 1 ≤ v.looseBound
      · rw [Nat.max_eq_left h2] at h ⊢; exact Or.inr (Or.inl (ihv h))
      · rw [Nat.max_eq_right (by omega)] at h ⊢
        have hb : 0 < b.looseBound := by omega
        have hocc := ihb hb
        have hidx : b.looseBound - 1 - 1 + 1 = b.looseBound - 1 := by omega
        exact Or.inr (Or.inr (by rw [hidx]; exact hocc))
  | proj _ _ s ihs =>
    intro h; exact ihs h

private theorem freeBoundsOK_go_gt {hi : Nat} :
    ∀ {prev : Option Nat} {xs : List (Nat × Nat)},
      freeBoundsOK.go hi prev xs = true →
      ∀ p, prev = some p → ∀ q ∈ xs, p < q.1 := by
  intro prev xs h
  induction xs generalizing prev with
  | nil => intro _ _ _ hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨id, bd⟩
    simp only [freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1.2.2 p hp
    · exact Nat.lt_trans (h.1.2.2 p hp) (ih h.2 id rfl q hq)

private theorem freeBoundsOK_lookup_of_mem {hi : Nat} {xs : List (Nat × Nat)} {i v : Nat}
    (hok : freeBoundsOK hi xs = true) (hmem : (i, v) ∈ xs) :
    xs.lookup i = some v := by
  unfold freeBoundsOK at hok
  have hgo : ∀ (prev : Option Nat) (ys : List (Nat × Nat)),
      freeBoundsOK.go hi prev ys = true → (i, v) ∈ ys → ys.lookup i = some v := by
    intro prev ys
    induction ys generalizing prev with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      intro hg hm
      simp only [freeBoundsOK.go, Bool.and_eq_true, decide_eq_true_eq] at hg
      simp only [List.lookup]
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; simp
      · have hlt : a < i := freeBoundsOK_go_gt hg.2 a rfl (i, v) htl
        have hne : (i == a) = false := beq_false_of_ne (by omega)
        rw [hne]
        exact ih (some a) hg.2 htl
  exact hgo none xs hok hmem

private def rawToTree : RawTerm → Tree
  | .bound i => .bound i
  | .free v => .free v.val
  | .sort l => .sort l.val
  | .const nm ls => .const nm.val (ls.map (·.val))
  | .app f a => .app (rawToTree f) (rawToTree a)
  | .lam t b => .lam (rawToTree t) (rawToTree b)
  | .pi t b => .pi (rawToTree t) (rawToTree b)
  | .letE t v b => .letE (rawToTree t) (rawToTree v) (rawToTree b)
  | .proj nm idx s => .proj nm.val idx.val (rawToTree s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

private theorem rawToTree_freeBound (raw : RawTerm) : (rawToTree raw).freeBound = raw.freeBound := by
  induction raw with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app f a ihf iha => simp [rawToTree, Tree.freeBound, RawTerm.freeBound, ihf, iha]
  | lam t b iht ihb => simp [rawToTree, Tree.freeBound, RawTerm.freeBound, iht, ihb]
  | pi t b iht ihb => simp [rawToTree, Tree.freeBound, RawTerm.freeBound, iht, ihb]
  | letE t v b iht ihv ihb => simp [rawToTree, Tree.freeBound, RawTerm.freeBound, iht, ihv, ihb]
  | proj _ _ s ihs => simp [rawToTree, Tree.freeBound, RawTerm.freeBound, ihs]

private theorem rawToTree_looseBound (raw : RawTerm) : (rawToTree raw).looseBound = raw.looseBound := by
  induction raw with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app f a ihf iha => simp [rawToTree, Tree.looseBound, RawTerm.looseBound, ihf, iha]
  | lam t b iht ihb => simp [rawToTree, Tree.looseBound, RawTerm.looseBound, iht, ihb]
  | pi t b iht ihb => simp [rawToTree, Tree.looseBound, RawTerm.looseBound, iht, ihb]
  | letE t v b iht ihv ihb => simp [rawToTree, Tree.looseBound, RawTerm.looseBound, iht, ihv, ihb]
  | proj _ _ s ihs => simp [rawToTree, Tree.looseBound, RawTerm.looseBound, ihs]

private theorem rawToTree_occurs (raw : RawTerm) : ∀ k, (rawToTree raw).Occurs k ↔ raw.Occurs k := by
  induction raw with
  | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
  | app f a ihf iha => intro k; simp [rawToTree, Tree.Occurs, RawTerm.Occurs, ihf, iha]
  | lam t b iht ihb => intro k; simp [rawToTree, Tree.Occurs, RawTerm.Occurs, iht, ihb]
  | pi t b iht ihb => intro k; simp [rawToTree, Tree.Occurs, RawTerm.Occurs, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp [rawToTree, Tree.Occurs, RawTerm.Occurs, iht, ihv, ihb]
  | proj _ _ s ihs => intro k; exact ihs k

private theorem rawToTree_levels_ok {P : U32 → Prop} {raw : RawTerm} (h : raw.LevelsOK P) :
    ∀ l ∈ (rawToTree raw).levels, ∃ u : U32, u.val = l ∧ P u := by
  induction raw with
  | bound _ | free _ | natLit _ | strLit _ => intro l hl; cases hl
  | sort u =>
    intro l hl; simp only [rawToTree, Tree.levels, List.mem_singleton] at hl
    exact ⟨u, hl.symm, h⟩
  | const _ ls =>
    intro l hl; simp only [rawToTree, Tree.levels, List.mem_map] at hl
    obtain ⟨u, hu, rfl⟩ := hl
    exact ⟨u, rfl, h u hu⟩
  | app f a ihf iha =>
    intro l hl; simp only [rawToTree, Tree.levels, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf h.1 l hl
    · exact iha h.2 l hl
  | lam t b iht ihb =>
    intro l hl; simp only [rawToTree, Tree.levels, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | pi t b iht ihb =>
    intro l hl; simp only [rawToTree, Tree.levels, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | letE t v b iht ihv ihb =>
    intro l hl; simp only [rawToTree, Tree.levels, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht h.1 l hl
    · exact ihv h.2.1 l hl
    · exact ihb h.2.2 l hl
  | proj _ _ s ihs => exact ihs h

private theorem levelClosed_of_levelClosedA {L : verified_arena.Arena level_ast.Univ}
    {levels : Array (LevelView Nat)} (hwf : ArenaWF L)
    (hlevels : (arenaList L).map (·.map levelView) = levels.toList.map some) :
    ∀ {u : U32}, Layered.Terms.LevelClosedA (arenaCell L) u → LevelClosed levels u.val := by
  have hlen : levels.size = arenaLen L := by
    have h := congrArg List.length hlevels
    simp only [List.length_map, arenaList, List.length_range, Array.length_toList] at h
    omega
  have hcell : ∀ i (u : level_ast.Univ), arenaCell L i = some u → levels[i]? = some (levelView u) := by
    intro i u hc
    have hi : i < arenaLen L := hwf.some_lt hc
    have hget := congrArg (fun l => l[i]?) hlevels
    simp only [List.getElem?_map, arenaList, List.getElem?_range hi, Option.map_some, hc,
      List.getElem?_eq_getElem (show i < levels.toList.length by simpa using (by omega : i < levels.size))] at hget
    have hEq : levels[i]'(by omega) = levelView u := Option.some.inj (Option.some.inj (by simpa using hget.symm))
    rw [Array.getElem?_eq_getElem (by omega), hEq]
  intro u hc
  induction hc with
  | zero h => exact .zero (hcell _ _ h)
  | succ h _ ih => exact .succ (hcell _ _ h) ih
  | max h _ _ iha ihb => exact .max (hcell _ _ h) iha ihb
  | imax h _ _ iha ihb => exact .imax (hcell _ _ h) iha ihb

private theorem universeArgs_of_list {ls : List U32} {us : expr_ast.universe_args.UniverseArgs}
    (h : universeArgsOfList ls = some us) :
    universeArgs us = ls.map (·.val) := by
  unfold universeArgsOfList at h
  split at h
  · rename_i hnil; subst hnil; cases Option.some.inj h; rfl
  · split at h
    · cases Option.some.inj h
      simp [universeArgs, alloc.vec.Vec.val, Slice.from_val]
    · cases h

private theorem unfolds_of_rawTermDenotes {s : scope_backend.Storage} {nodes : Array (NodeView Nat)}
    (hwf : ArenaWF s.packed)
    (hnodes : (termList s).map (·.bind nodeView) = nodes.toList.map some) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes (termCell s) e raw → Unfolds nodes e.val (rawToTree raw) := by
  have hlen : nodes.size = arenaLen s.packed := by
    have h := congrArg List.length hnodes
    simp only [List.length_map, termList, List.length_range, Array.length_toList] at h
    omega
  have hat : ∀ {i : Nat} {nd : expr_ast.Node} {nv : NodeView Nat},
      termCell s i = some nd → nodeView nd = some nv → nodes[i]? = some nv := by
    intro i nd nv htc hnv
    have hi : i < arenaLen s.packed := by
      unfold termCell at htc
      obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp htc
      exact hwf.some_lt hp
    have hget := congrArg (fun l => l[i]?) hnodes
    simp only [List.getElem?_map, termList, List.getElem?_range hi, Option.map_some, htc, Option.bind_some, hnv,
      List.getElem?_eq_getElem (show i < nodes.toList.length by simpa using (by omega : i < nodes.size))] at hget
    have hEq : nodes[i]'(by omega) = nv := Option.some.inj (Option.some.inj (by simpa using hget.symm))
    rw [Array.getElem?_eq_getElem (by omega), hEq]
  intro e raw hden
  induction hden with
  | bound hc => exact .bound (hat hc rfl)
  | free hc => exact .free (hat hc rfl)
  | sort hc => exact .sort (hat hc rfl)
  | const hc =>
    rename_i nm us
    have hnv : nodeView (.Const nm us) = some (.const nm.val ((UniverseArgs.toList us).map (·.val))) := by
      simp only [nodeView, universeArgs, UniverseArgs.toList]
      cases us <;> rfl
    exact .const (hat hc hnv)
  | app hc _ _ ihf iha => exact .app (hat hc rfl) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hat hc rfl) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hat hc rfl) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hat hc rfl) iht ihv ihb
  | proj hc _ ihs => exact .proj (hat hc rfl) ihs
  | natLit hc => exact .natLit (hat hc rfl)
  | strLit hc => exact .strLit (hat hc rfl)

private theorem nodeLevels_subset_rawToTree {nd : expr_ast.Node} {nv : NodeView Nat} {raw : RawTerm}
    {s : scope_backend.Storage} {e : U32}
    (htc : termCell s e.val = some nd) (hnv : nodeView nd = some nv)
    (hden : RawTermDenotes (termCell s) e raw) :
    ∀ l ∈ nodeLevels nv, l ∈ (rawToTree raw).levels := by
  cases hden with
  | sort hc =>
    rw [hc] at htc; cases Option.some.inj htc; cases Option.some.inj hnv
    intro l hl; exact hl
  | const hc =>
    rw [hc] at htc; cases Option.some.inj htc; cases Option.some.inj hnv
    intro l hl
    simp only [nodeLevels, rawToTree, Tree.levels, universeArgs, UniverseArgs.toList] at hl ⊢
    split at hl <;> exact hl
  | bound hc | free hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
    rw [hc] at htc; cases Option.some.inj htc; cases Option.some.inj hnv
    intro l hl; cases hl

private theorem decodePacked_of_words {input : parse.Input} {b : ByteArray} {dir : Directory} {i : Nat}
    {p : scope_backend.PackedNode}
    (hok : WriterStoreOK input)
    {e : U32} {raw : RawTerm}
    (cma : Layered.Terms.CellMetaOK input.t.u.levels input.t.scope e p raw)
    (hp : arenaCell input.t.scope.packed i = some p)
    {nd : expr_ast.Node} (hnd : termCell input.t.scope i = some nd)
    (hcntE : dir.countOf EXTRA = arenaLen input.t.scope.extra)
    (hcntN : dir.countOf NATS = arenaLen input.t.scope.nats)
    (hcntS : dir.countOf STRS = arenaLen input.t.scope.strs)
    (hcntLA : dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args)
    (hlevelArgs : ∀ i, i < arenaLen input.t.scope.level_args → ∀ w : U32,
      arenaCell input.t.scope.level_args i = some w → u32At b dir LEVEL_ARGS i = some w.val)
    (hwide : ∀ i, i < arenaLen input.t.scope.wide_masks → ∀ w : U64,
      arenaCell input.t.scope.wide_masks i = some w → u64At b dir WIDE_MASKS i = some w.val)
    (hrec : record b dir PACKED_NODES 4 i =
      some [p.a.val, p.b.val, p.u.val, kindNat p.kind + p.flags.val * 256 + p.rng.val * 65536]) :
    decodePacked b dir i =
      some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩ := by
  have hkLe : kindNat p.kind ≤ 10 := by cases p.kind <;> decide
  have hflt : p.flags.val < 256 := by have := p.flags.hBounds; simpa [UScalarTy.numBits] using this
  have hrlt : p.rng.val < 65536 := by have := p.rng.hBounds; simpa [UScalarTy.numBits] using this
  set mw := kindNat p.kind + p.flags.val * 256 + p.rng.val * 65536
  have hmwK : mw % 256 = kindNat p.kind := by omega
  have hmwF : mw / 256 % 256 = p.flags.val := by omega
  have hmwR : mw / 65536 = p.rng.val := by omega
  have hu16Val : core.num.U16.MAX.val = u16Max := by unfold core.num.U16.MAX U16.rMax u16Max; decide
  have huAllVal : scope_backend.U_ALL.val = uAll := Layered.Terms.u_all_val
  unfold decodePacked
  rw [hrec]
  simp only [idx, List.getElem?_cons_zero, List.getElem?_cons_succ, opt_some_bind, hmwK, hmwF, hmwR]
  have hkNotGt : ¬ (kindNat p.kind > 10) := by omega
  simp only [hkNotGt, ↓reduceIte]
  -- Guard 1: rng = u16Max ∧ (u / wideBit % 2 = 0 ∨ u = uAll)
  have hguard1 : ¬ (p.rng.val = u16Max ∧ (p.u.val / wideBit % 2 = 0 ∨ p.u.val = uAll)) := by
    rintro ⟨hrEq, hbad⟩
    have hrMax : p.rng = core.num.U16.MAX := UScalar.eq_of_val_eq (by omega)
    obtain ⟨huWide, w, hwCell, _, _⟩ := cma.wideBound hrMax
    have hwLt : (p.u &&& 2147483647#u32).val < arenaLen input.t.scope.wide_masks :=
      hok.termStoreWF.wide_masks.some_lt hwCell
    rw [u32_and_low31_val] at hwLt
    rcases hbad with hz | hall
    · exact huWide ((u32_and_wideBit_zero_iff p.u).2 hz)
    · have : p.u.val % wideBit = 2 ^ 31 - 1 := by rw [hall]; decide
      have := hok.wideMasksBound
      omega
  simp only [hguard1, ↓reduceIte]
  -- Guard 2: unary kinds require b' = 0
  have hguard2 : (match kindNat p.kind with
      | 0 | 1 | 2 | 9 | 10 => p.b.val = 0
      | _ => True) := by
    cases hk : p.kind with
    | Bound => have hb0 := cma.unaryB (.inl hk); simp [kindNat, hb0]
    | Free => have hb0 := cma.unaryB (.inr (.inl hk)); simp [kindNat, hb0]
    | «Sort» => have hb0 := cma.unaryB (.inr (.inr (.inl hk))); simp [kindNat, hb0]
    | Nat => have hb0 := cma.unaryB (.inr (.inr (.inr (.inl hk)))); simp [kindNat, hb0]
    | Str => have hb0 := cma.unaryB (.inr (.inr (.inr (.inr hk)))); simp [kindNat, hb0]
    | Const | App | Lam | Pi | Let | Proj => trivial
  -- Guard 3: metadata regime check
  have hguard3 :
      (p.rng.val = u16Max → ∃ w : U64, u64At b dir WIDE_MASKS (p.u.val % wideBit) = some w.val ∧ ¬ w.val < u16Max) ∧
      (p.rng.val ≠ u16Max → p.u.val ≠ uAll → p.u.val / wideBit % 2 ≠ 0 →
        ∃ mask : U64, u64At b dir WIDE_MASKS (p.u.val % wideBit) = some mask.val ∧
          ¬ (mask.val < 2 ^ 31 ∨ mask.val = 2 ^ 64 - 1) ∧ ¬ p.rng.val > 64) := by
    constructor
    · intro hrEq
      have hrMax : p.rng = core.num.U16.MAX := UScalar.eq_of_val_eq (by omega)
      obtain ⟨_, w, hwCell, _, hwGe⟩ := cma.wideBound hrMax
      have hwLt := hok.termStoreWF.wide_masks.some_lt hwCell
      rw [u32_and_low31_val] at hwLt hwCell
      exact ⟨w, hwide (p.u.val % wideBit) hwLt w hwCell, by omega⟩
    · intro hrEq huA huZ
      have hrNe : p.rng ≠ core.num.U16.MAX := fun he => hrEq (by rw [he]; exact hu16Val)
      have huNeAll : p.u ≠ scope_backend.U_ALL := fun he => huA (by rw [he]; exact huAllVal)
      have huWide : (p.u &&& 2147483648#u32) ≠ 0#u32 := fun he => huZ ((u32_and_wideBit_zero_iff p.u).1 he)
      rcases cma.mask hrNe with h1 | ⟨h2, _⟩ | ⟨_, _, mask, hmCell, hmGe, hmNeAll, hmP⟩
      · exact absurd h1 huNeAll
      · exact absurd h2 huWide
      · have hmLt := hok.termStoreWF.wide_masks.some_lt hmCell
        rw [u32_and_low31_val] at hmLt hmCell
        have hne64 : mask.val ≠ 2 ^ 64 - 1 := fun he => hmNeAll (UScalar.eq_of_val_eq (by
          rw [he]; unfold scope_backend.ALL_VARIABLES core.num.U64.MAX U64.rMax; decide))
        have hrLe64 : ¬ (p.rng.val > 64) := by
          intro hgt
          have hlb : p.rng.val = raw.looseBound := cma.short hrNe
          have hocc : raw.Occurs (raw.looseBound - 1) := rawTerm_occurs_pred raw (by omega)
          have hbit := (hmP hmNeAll (raw.looseBound - 1)).2 hocc
          omega
        exact ⟨mask, hwide (p.u.val % wideBit) hmLt mask hmCell, by omega, hrLe64⟩
  -- Guard 4: payload bounds
  have hguard4 :
      ((p.kind = .Let ∨ p.kind = .Proj) → ¬ p.b.val ≥ dir.countOf EXTRA) ∧
      (p.kind = .Nat → ¬ p.a.val ≥ dir.countOf NATS) ∧
      (p.kind = .Str → ¬ p.a.val ≥ dir.countOf STRS) ∧
      (p.kind = .Const → ¬ (p.b.val = 0 ∨ p.b.val / wideBit % 2 = 1) →
        ∃ len xs, u32At b dir LEVEL_ARGS (p.b.val - 1) = some len ∧
          u32Slice b dir LEVEL_ARGS (p.b.val - 1 + 1) len = some xs) := by
    unfold termCell at hnd
    rw [hp, opt_some_bind] at hnd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (hk | hk) <;> rw [hk] at hnd <;>
      · obtain ⟨pair, hpair, _⟩ := Option.bind_eq_some_iff.mp hnd
        have hlt := hok.termStoreWF.extra.some_lt hpair
        omega
    · intro hk; rw [hk] at hnd
      obtain ⟨n, hn, _⟩ := Option.bind_eq_some_iff.mp hnd
      have hlt := hok.termStoreWF.nats.some_lt hn; omega
    · intro hk; rw [hk] at hnd
      obtain ⟨st, hst, _⟩ := Option.bind_eq_some_iff.mp hnd
      have hlt := hok.termStoreWF.strs.some_lt hst; omega
    · intro hk hcond; rw [hk] at hnd
      obtain ⟨ls, hls, _⟩ := Option.bind_eq_some_iff.mp hnd
      have hpbNe0 : p.b ≠ 0#u32 := fun he => hcond (Or.inl (by rw [he]; rfl))
      have hpbNotW : (p.b &&& 0x80000000#u32) = 0#u32 := by
        rw [u32_and_hex_wide_eq, u32_and_wideBit_zero_iff]
        have : p.b.val / wideBit % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      unfold constLevels at hls
      simp only [hpbNe0, ↓reduceIte, hpbNotW] at hls
      obtain ⟨len, hlenCell, hmapL⟩ := Option.bind_eq_some_iff.mp hls
      have hoffLt := hok.termStoreWF.level_args.some_lt hlenCell
      refine ⟨len.val, ls.map (·.val), hlevelArgs (p.b.val - 1) hoffLt len hlenCell, ?_⟩
      have hsliceBound : (p.b.val - 1) + 1 + len.val ≤ (dir.hi LEVEL_ARGS - dir.lo LEVEL_ARGS) / 4 := by
        have hdiv : (dir.hi LEVEL_ARGS - dir.lo LEVEL_ARGS) / 4 = dir.countOf LEVEL_ARGS := by
          simp only [Directory.hi, Directory.lo, Directory.rangeOf, Nat.add_sub_cancel_left]
          have hw4 : widths.getD (LEVEL_ARGS - 1) 0 = 4 := by decide
          rw [hw4, Nat.mul_div_cancel _ (by decide)]
        rw [hdiv, hcntLA]
        cases hlv : len.val with
        | zero => omega
        | succ k =>
          have hlenLs : ls.length = k + 1 := by rw [list_mapM_length hmapL, List.length_range, hlv]
          have hlast := list_mapM_getElem hmapL (i := k) (by rw [List.length_range, hlv]; omega) (by omega)
          simp only [List.getElem_range] at hlast
          have hlt := hok.termStoreWF.level_args.some_lt hlast
          omega
      unfold u32Slice
      rw [ite_eq_left hsliceBound]
      have hlenLs : ls.length = len.val := by rw [list_mapM_length hmapL, List.length_range]
      apply list_mapM_of_forall (by simp [hlenLs])
      intro j hj hj'
      have hjR : j < len.val := by simpa using hj
      have hcellJ := list_mapM_getElem hmapL (i := j) (by rw [List.length_range]; exact hjR) (by omega)
      simp only [List.getElem_range] at hcellJ
      have hjLt := hok.termStoreWF.level_args.some_lt hcellJ
      have hu := hlevelArgs (p.b.val - 1 + 1 + j) hjLt (ls[j]'(by omega)) hcellJ
      simpa [List.getElem_range, List.getElem_map] using hu
  -- Discharge decodePacked directly by splitting the two conditions & p.kind
  let recP : PackedRecord := ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩
  have hfinish4 : (match kindNat p.kind with
      | 7 | 8 => if p.b.val ≥ dir.countOf EXTRA then none else pure recP
      | 3 =>
        if p.b.val = 0 ∨ p.b.val / wideBit % 2 = 1 then pure recP
        else do
          let off := p.b.val - 1
          let len ← u32At b dir LEVEL_ARGS off
          let _ ← u32Slice b dir LEVEL_ARGS (off + 1) len
          pure recP
      | 9 => if p.a.val ≥ dir.countOf NATS then none else pure recP
      | 10 => if p.a.val ≥ dir.countOf STRS then none else pure recP
      | _ => pure recP) = some recP := by
    cases hk : p.kind with
    | Bound | Free | «Sort» | App | Lam | Pi => rfl
    | Let => simp [kindNat, hguard4.1 (Or.inl hk)]
    | Proj => simp [kindNat, hguard4.1 (Or.inr hk)]
    | Nat => simp [kindNat, hguard4.2.1 hk]
    | Str => simp [kindNat, hguard4.2.2.1 hk]
    | Const =>
      simp only [kindNat]
      by_cases hcond : p.b.val = 0 ∨ p.b.val / wideBit % 2 = 1
      · simp [hcond]
      · obtain ⟨len, xs, hlenU, hxsU⟩ := hguard4.2.2.2 hk hcond
        simp [hcond, hlenU, hxsU, opt_some_bind]
  have hstep3 : ∀ (body : Option PackedRecord), body = some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩ →
      (if p.rng.val = u16Max then do
          let w ← u64At b dir WIDE_MASKS (p.u.val % wideBit)
          if w < u16Max then do none; body else body
        else if p.u.val = uAll then body
        else if p.u.val / wideBit % 2 = 0 then body
        else do
          let mask ← u64At b dir WIDE_MASKS (p.u.val % wideBit)
          if mask < 2 ^ 31 ∨ mask = 2 ^ 64 - 1 then do none; body
          else if p.rng.val > 64 then do none; body else body) =
        some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩ := by
    intro body hbody
    by_cases hrEq : p.rng.val = u16Max
    · obtain ⟨w, hwU, hwGe⟩ := hguard3.1 hrEq
      simp [hrEq, hwU, hwGe, opt_some_bind, hbody]
    · simp only [hrEq, ↓reduceIte]
      by_cases huA : p.u.val = uAll
      · simp [huA, hbody]
      · simp only [huA, ↓reduceIte]
        by_cases huZ : p.u.val / wideBit % 2 = 0
        · simp [huZ, hbody]
        · obtain ⟨mask, hmU, hmOk, hrLe⟩ := hguard3.2 hrEq huA huZ
          have hmOk' : ¬ (mask.val < 2 ^ 31 ∨ mask.val = 2 ^ 64 - 1) := hmOk
          simp only [huZ, ↓reduceIte, hmU, opt_some_bind, hmOk', hrLe, hbody]
  have hstep2 : ∀ (body : Option PackedRecord), body = some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩ →
      (match kindNat p.kind with
        | 0 | 1 | 2 | 9 | 10 => if p.b.val ≠ 0 then do none; body else body
        | _ => body) = some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩ := by
    intro body hbody
    cases hk : p.kind <;> simp only [hk, kindNat] at hguard2 hbody ⊢ <;> simp [hguard2, hbody]
  exact hstep2 _ (hstep3 _ hfinish4)

private theorem decodeNode_of_packed {input : parse.Input} {b : ByteArray} {dir : Directory} {i : Nat}
    {p : scope_backend.PackedNode}
    (hok : WriterStoreOK input)
    (hp : arenaCell input.t.scope.packed i = some p)
    {nd : expr_ast.Node} (hnd : termCell input.t.scope i = some nd)
    (hcntLA : dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args)
    (hlevelArgs : ∀ i, i < arenaLen input.t.scope.level_args → ∀ w : U32,
      arenaCell input.t.scope.level_args i = some w → u32At b dir LEVEL_ARGS i = some w.val)
    (hextra : ∀ i, i < arenaLen input.t.scope.extra → ∀ pair : Array U32 2#usize,
      arenaCell input.t.scope.extra i = some pair → record b dir EXTRA 2 i = some (wordsN pair.val))
    (hnats : ∀ i, i < arenaLen input.t.scope.nats → ∀ n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint,
      arenaCell input.t.scope.nats i = some n → decodeNat b dir i = some n.val)
    (hstrs : ∀ i, i < arenaLen input.t.scope.strs → ∀ st : alloc.sync.Arc String,
      arenaCell input.t.scope.strs i = some st → decodeStr b dir i = some st)
    (hdecP : decodePacked b dir i =
      some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩) :
    ∃ nv, nodeView nd = some nv ∧ decodeNode b dir i = some nv := by
  have hnd' := hnd
  unfold termCell at hnd'
  rw [hp, opt_some_bind] at hnd'
  unfold decodeNode
  rw [hdecP, opt_some_bind]
  cases hk : p.kind with
  | Bound => rw [hk] at hnd'; cases Option.some.inj hnd'; exact ⟨.bound p.a.val, rfl, rfl⟩
  | Free => rw [hk] at hnd'; cases Option.some.inj hnd'; exact ⟨.free p.a.val, rfl, rfl⟩
  | «Sort» => rw [hk] at hnd'; cases Option.some.inj hnd'; exact ⟨.sort p.a.val, rfl, rfl⟩
  | App => rw [hk] at hnd'; cases Option.some.inj hnd'; exact ⟨.app p.a.val p.b.val, rfl, rfl⟩
  | Lam => rw [hk] at hnd'; cases Option.some.inj hnd'; exact ⟨.lam p.a.val p.b.val, rfl, rfl⟩
  | Pi => rw [hk] at hnd'; cases Option.some.inj hnd'; exact ⟨.pi p.a.val p.b.val, rfl, rfl⟩
  | Let =>
    rw [hk] at hnd'
    obtain ⟨pair, hpair, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    have hplen : pair.val.length = 2 := pair.property
    obtain ⟨v, hv, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    obtain ⟨b2, hb2, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    cases Option.some.inj hnd'
    have hlt := hok.termStoreWF.extra.some_lt hpair
    have hrecE := hextra p.b.val hlt pair hpair
    have hvEq : wordsN pair.val = [v.val, b2.val] := by
      rcases hpv : pair.val with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [hpv] at hplen
      simp only [hpv, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hv hb2
      subst hv; subst hb2; simp [wordsN]
    rw [hvEq] at hrecE
    refine ⟨.letE p.a.val v.val b2.val, rfl, ?_⟩
    simp [kindNat, hrecE, idx]
  | Proj =>
    rw [hk] at hnd'
    obtain ⟨pair, hpair, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    have hplen : pair.val.length = 2 := pair.property
    obtain ⟨n, hn, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    obtain ⟨k2, hk2, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    cases Option.some.inj hnd'
    have hlt := hok.termStoreWF.extra.some_lt hpair
    have hrecE := hextra p.b.val hlt pair hpair
    have hvEq : wordsN pair.val = [n.val, k2.val] := by
      rcases hpv : pair.val with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [hpv] at hplen
      simp only [hpv, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hn hk2
      subst hn; subst hk2; simp [wordsN]
    rw [hvEq] at hrecE
    refine ⟨.proj n.val k2.val p.a.val, rfl, ?_⟩
    simp [kindNat, hrecE, idx]
  | Nat =>
    rw [hk] at hnd'
    obtain ⟨n, hn, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    cases Option.some.inj hnd'
    have hlt := hok.termStoreWF.nats.some_lt hn
    refine ⟨.natLit n.val, rfl, ?_⟩
    simp [kindNat, hnats p.a.val hlt n hn]
  | Str =>
    rw [hk] at hnd'
    obtain ⟨st, hst, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    cases Option.some.inj hnd'
    have hlt := hok.termStoreWF.strs.some_lt hst
    refine ⟨.strLit st, rfl, ?_⟩
    simp [kindNat, hstrs p.a.val hlt st hst]
  | Const =>
    rw [hk] at hnd'
    obtain ⟨ls, hls, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    obtain ⟨us, hus, hnd'⟩ := Option.bind_eq_some_iff.mp hnd'
    cases Option.some.inj hnd'
    have hua := universeArgs_of_list hus
    refine ⟨.const p.a.val (ls.map (·.val)), by simp [nodeView, hua], ?_⟩
    simp only [kindNat]
    unfold constLevels at hls
    by_cases hb0 : p.b = 0#u32
    · simp only [hb0, ↓reduceIte] at hls
      cases Option.some.inj hls
      have hb0v : p.b.val = 0 := by rw [hb0]; rfl
      simp only [hb0v, ↓reduceIte, List.map_nil]; rfl
    · have hb0v : p.b.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq h)
      simp only [hb0, ↓reduceIte] at hls
      simp only [hb0v, ↓reduceIte]
      by_cases hbw : (p.b &&& 0x80000000#u32) ≠ 0#u32
      · rw [ite_eq_left hbw] at hls
        cases Option.some.inj hls
        have hbw1 : p.b.val / wideBit % 2 = 1 := by
          have hnz : p.b.val / wideBit % 2 ≠ 0 := fun h => hbw ((u32_and_wideBit_zero_iff p.b).2 h)
          have : p.b.val / wideBit % 2 < 2 := Nat.mod_lt _ (by decide)
          omega
        simp only [hbw1, ↓reduceIte, List.map_cons, List.map_nil,
          u32_and_low31_val]; rfl
      · rw [ite_eq_right hbw] at hls
        have hbw0 : p.b.val / wideBit % 2 = 0 :=
          (u32_and_wideBit_zero_iff p.b).1 (Classical.not_not.mp hbw)
        have hbwNe1 : p.b.val / wideBit % 2 ≠ 1 := by omega
        simp only [hbwNe1, ↓reduceIte]
        obtain ⟨len, hlenCell, hmapL⟩ := Option.bind_eq_some_iff.mp hls
        have hoffLt := hok.termStoreWF.level_args.some_lt hlenCell
        rw [hlevelArgs (p.b.val - 1) hoffLt len hlenCell, opt_some_bind]
        have hsliceBound : (p.b.val - 1) + 1 + len.val ≤ (dir.hi LEVEL_ARGS - dir.lo LEVEL_ARGS) / 4 := by
          have hdiv : (dir.hi LEVEL_ARGS - dir.lo LEVEL_ARGS) / 4 = dir.countOf LEVEL_ARGS := by
            simp only [Directory.hi, Directory.lo, Directory.rangeOf, Nat.add_sub_cancel_left]
            have hw4 : widths.getD (LEVEL_ARGS - 1) 0 = 4 := by decide
            rw [hw4, Nat.mul_div_cancel _ (by decide)]
          rw [hdiv, hcntLA]
          cases hlv : len.val with
          | zero => omega
          | succ k =>
            have hlenLs : ls.length = k + 1 := by rw [list_mapM_length hmapL, List.length_range, hlv]
            have hlast := list_mapM_getElem hmapL (i := k) (by rw [List.length_range, hlv]; omega) (by omega)
            simp only [List.getElem_range] at hlast
            have hlt := hok.termStoreWF.level_args.some_lt hlast
            omega
        have hsliceEq : u32Slice b dir LEVEL_ARGS (p.b.val - 1 + 1) len.val = some (ls.map (·.val)) := by
          unfold u32Slice
          rw [ite_eq_left hsliceBound]
          have hlenLs : ls.length = len.val := by rw [list_mapM_length hmapL, List.length_range]
          apply list_mapM_of_forall (by simp [hlenLs])
          intro j hj hj'
          have hjR : j < len.val := by simpa using hj
          have hcellJ := list_mapM_getElem hmapL (i := j) (by rw [List.length_range]; exact hjR) (by omega)
          simp only [List.getElem_range] at hcellJ
          have hjLt := hok.termStoreWF.level_args.some_lt hcellJ
          have hu := hlevelArgs (p.b.val - 1 + 1 + j) hjLt (ls[j]'(by omega)) hcellJ
          simpa [List.getElem_range, List.getElem_map] using hu
        rw [hsliceEq, opt_some_bind]; rfl

private theorem decodeMeta_of_packed {input : parse.Input} {b : ByteArray} {dir : Directory} {i : Nat}
    {p : scope_backend.PackedNode}
    (hok : WriterStoreOK input)
    {e : U32} {raw : RawTerm}
    (cma : Layered.Terms.CellMetaOK input.t.u.levels input.t.scope e p raw)
    (hwide : ∀ i, i < arenaLen input.t.scope.wide_masks → ∀ w : U64,
      arenaCell input.t.scope.wide_masks i = some w → u64At b dir WIDE_MASKS i = some w.val)
    {levels : Array (LevelView Nat)} {fbPairs : List (Nat × Nat)}
    (hfb : freeBoundPairs b dir = some fbPairs)
    (hfreePart : (if p.flags.val / 2 < freeSat then pure (p.flags.val / 2)
      else do let fb ← freeBoundPairs b dir; fb.lookup i) = some raw.freeBound)
    (hpolyPart : decide (p.flags.val % 2 = 1) = false →
      ∀ l ∈ (rawToTree raw).levels, LevelClosed levels l)
    (hdecP : decodePacked b dir i =
      some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩) :
    ∃ m, decodeMeta b dir i = some m ∧ MetaSpec levels m (rawToTree raw) := by
  have hu16Val : core.num.U16.MAX.val = u16Max := by unfold core.num.U16.MAX U16.rMax u16Max; decide
  have huAllVal : scope_backend.U_ALL.val = uAll := Layered.Terms.u_all_val
  unfold decodeMeta
  rw [hdecP, opt_some_bind]
  dsimp only
  have hfreeStep : (if p.flags.val / 2 < freeSat then (pure (p.flags.val / 2) : Option Nat)
      else do let fb ← freeBoundPairs b dir; fb.lookup i) = some raw.freeBound := hfreePart
  have hjp : ∀ (jp : Nat → Option WireMeta),
      (if p.flags.val / 2 < freeSat then do let free ← pure (p.flags.val / 2); jp free
       else do let fb ← freeBoundPairs b dir; let free ← fb.lookup i; jp free) = jp raw.freeBound := by
    intro jp
    by_cases hltF : p.flags.val / 2 < freeSat
    · simp only [hltF, ↓reduceIte] at hfreeStep ⊢
      have hEq : p.flags.val / 2 = raw.freeBound := Option.some.inj hfreeStep
      rw [hEq]; rfl
    · simp only [hltF, ↓reduceIte, hfb, opt_some_bind] at hfreeStep ⊢
      rw [hfreeStep]; rfl
  rw [hjp]
  by_cases hrEq : p.rng.val = u16Max
  · simp only [hrEq, ↓reduceIte]
    have hrMax : p.rng = core.num.U16.MAX := UScalar.eq_of_val_eq (by omega)
    obtain ⟨_, w, hwCell, hwEq, _⟩ := cma.wideBound hrMax
    have hwLt := hok.termStoreWF.wide_masks.some_lt hwCell
    rw [u32_and_low31_val] at hwLt hwCell
    rw [hwide (p.u.val % wideBit) hwLt w hwCell, opt_some_bind]
    exact ⟨⟨w.val, 2 ^ 64 - 1, raw.freeBound, decide (p.flags.val % 2 = 1)⟩, rfl,
      (rawToTree_freeBound raw).symm, hwEq.trans (rawToTree_looseBound raw).symm,
      fun hne => absurd rfl hne, hpolyPart⟩
  · simp only [hrEq, ↓reduceIte]
    have hrNe : p.rng ≠ core.num.U16.MAX := fun he => hrEq (by rw [he]; exact hu16Val)
    have hshort := cma.short hrNe
    by_cases huA : p.u.val = uAll
    · simp only [huA, ↓reduceIte]
      exact ⟨⟨p.rng.val, 2 ^ 64 - 1, raw.freeBound, decide (p.flags.val % 2 = 1)⟩, rfl,
        (rawToTree_freeBound raw).symm, hshort.trans (rawToTree_looseBound raw).symm,
        fun hne => absurd rfl hne, hpolyPart⟩
    · simp only [huA, ↓reduceIte]
      have huNeAll : p.u ≠ scope_backend.U_ALL := fun he => huA (by rw [he]; exact huAllVal)
      by_cases huZ : p.u.val / wideBit % 2 = 0
      · simp only [huZ, ↓reduceIte]
        have huAnd0 : (p.u &&& 2147483648#u32) = 0#u32 := (u32_and_wideBit_zero_iff p.u).2 huZ
        rcases cma.mask hrNe with h1 | ⟨_, hmP⟩ | ⟨h3, _⟩
        · exact absurd h1 huNeAll
        · refine ⟨⟨p.rng.val, p.u.val, raw.freeBound, decide (p.flags.val % 2 = 1)⟩, rfl,
            (rawToTree_freeBound raw).symm, hshort.trans (rawToTree_looseBound raw).symm,
            fun _ j => ?_, hpolyPart⟩
          have hcast : (core.convert.num.FromU64U32.from p.u).val = p.u.val := by
            unfold core.convert.num.FromU64U32.from
            change (BitVec.setWidth 64 p.u.bv).toNat = p.u.bv.toNat
            rw [BitVec.toNat_setWidth]
            have : p.u.val < 2 ^ 32 := by have := p.u.hBounds; simpa [UScalarTy.numBits] using this
            exact Nat.mod_eq_of_lt (by omega)
          have hneAll : core.convert.num.FromU64U32.from p.u ≠ scope_backend.ALL_VARIABLES := by
            intro he
            have hv := congrArg UScalar.val he
            rw [hcast] at hv
            have : p.u.val < 2 ^ 32 := by have := p.u.hBounds; simpa [UScalarTy.numBits] using this
            have hall64 : scope_backend.ALL_VARIABLES.val = 2 ^ 64 - 1 := by
              unfold scope_backend.ALL_VARIABLES core.num.U64.MAX U64.rMax; decide
            omega
          rw [← hcast, rawToTree_occurs]
          exact hmP hneAll j
        · exact absurd huAnd0 h3
      · simp only [huZ, ↓reduceIte]
        have huWide : (p.u &&& 2147483648#u32) ≠ 0#u32 := fun he => huZ ((u32_and_wideBit_zero_iff p.u).1 he)
        rcases cma.mask hrNe with h1 | ⟨h2, _⟩ | ⟨_, _, mask, hmCell, _, hmNeAll, hmP⟩
        · exact absurd h1 huNeAll
        · exact absurd h2 huWide
        · have hmLt := hok.termStoreWF.wide_masks.some_lt hmCell
          rw [u32_and_low31_val] at hmLt hmCell
          rw [hwide (p.u.val % wideBit) hmLt mask hmCell, opt_some_bind]
          refine ⟨⟨p.rng.val, mask.val, raw.freeBound, decide (p.flags.val % 2 = 1)⟩, rfl,
            (rawToTree_freeBound raw).symm, hshort.trans (rawToTree_looseBound raw).symm,
            fun _ j => ?_, hpolyPart⟩
          rw [rawToTree_occurs]; exact hmP hmNeAll j

theorem packedDecodeRoundTripSpec : PackedDecodeRoundTripSpec := by
  intro input b dir keys display levels decls count reg fbPairs
    hok hcntP hcntE hcntLA hcntWM hcntN hcntS
    hpacked hextra hlevelArgs hwide hnats hstrs hfb hfbOK hfbCov hlevels
  have hU32Lt : U32.max < 2 ^ UScalarTy.U32.numBits := by
    simp [U32.max, U32.numBits, UScalarTy.numBits]
  -- Per-index decodePacked, decodeNode, decodeMeta
  have hperIdx : ∀ i (hi : i < arenaLen input.t.scope.packed),
      ∃ (nv : NodeView Nat) (m : WireMeta) (raw : RawTerm),
        (termCell input.t.scope i).bind nodeView = some nv ∧
        decodeNode b dir i = some nv ∧
        decodeMeta b dir i = some m ∧
        RawTermDenotes (termCell input.t.scope) (UScalar.ofNatCore i (by have := hok.packedBound; omega)) raw ∧
        raw.LevelsOK (fun l => l.val < arenaLen input.t.u.levels) ∧
        MetaSpec levels m (rawToTree raw) := by
    intro i hi
    let e : U32 := UScalar.ofNatCore i (by have := hok.packedBound; omega)
    have heVal : e.val = i := U32.ofNatCore_val_eq _
    obtain ⟨p, raw, hp, hden, hlvIn, cma, hsatDec⟩ := hok.termDecodes e (by rw [heVal]; exact hi)
    rw [heVal] at hp
    obtain ⟨rw, hrw, hwords⟩ := packedNode_to_raw_words_spec p
    have hrec := hpacked i hi p rw hp hrw
    rw [hwords] at hrec
    -- From RawTermDenotes, termCell input.t.scope i = some nd
    have htcEx : ∃ nd, termCell input.t.scope i = some nd := by
      cases hden with
      | bound hc | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _
      | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
        rw [heVal] at hc; exact ⟨_, hc⟩
    obtain ⟨nd, hnd⟩ := htcEx
    -- Step 1: decodePacked b dir i = some ⟨p.a.val, p.b.val, p.u.val, kindNat p.kind, p.flags.val, p.rng.val⟩
    have hdecP := decodePacked_of_words hok cma hp hnd hcntE hcntN hcntS hcntLA hlevelArgs hwide hrec
    -- Step 2: decodeNode b dir i = some nv and (termCell input.t.scope i).bind nodeView = some nv
    have hdecNode := decodeNode_of_packed hok hp hnd hcntLA hlevelArgs hextra hnats hstrs hdecP
    obtain ⟨nv, hnv, hdecN⟩ := hdecNode
    -- Step 3: decodeMeta b dir i = some m and MetaSpec levels m (rawToTree raw)
    have hfreePart : (if p.flags.val / 2 < freeSat then pure (p.flags.val / 2)
        else do let fb ← freeBoundPairs b dir; fb.lookup i) = some raw.freeBound := by
      have hif := inlineFree_val p
      have hfsVal : scope_backend.FREE_SAT.val = freeSat := by
        rw [Layered.Terms.free_sat_val]; unfold freeSat; decide
      by_cases hltF : p.flags.val / 2 < freeSat
      · simp only [hltF, ↓reduceIte]
        have hltU8 : Layered.Terms.inlineFree p < scope_backend.FREE_SAT := by
          change (Layered.Terms.inlineFree p).val < scope_backend.FREE_SAT.val; omega
        have := cma.freeInline hltU8
        rw [hif] at this; exact congrArg some this
      · simp only [hltF, ↓reduceIte, hfb, opt_some_bind]
        have hnsat : ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT := by
          intro hltU8; have : (Layered.Terms.inlineFree p).val < scope_backend.FREE_SAT.val := hltU8; omega
        obtain ⟨f, hflk, _, hfRaw⟩ := hsatDec hnsat
        have hmem := hfbCov i hi p e f heVal hp hnsat hflk
        rw [← hfRaw]
        exact freeBoundsOK_lookup_of_mem hfbOK hmem
    have hpolyPart : decide (p.flags.val % 2 = 1) = false →
        ∀ l ∈ (rawToTree raw).levels, LevelClosed levels l := by
      intro hpf l hl
      have hmod0 : p.flags.val % 2 = 0 := by
        have hne : p.flags.val % 2 ≠ 1 := by simpa using hpf
        omega
      have hand0 : (p.flags &&& 1#u8) = 0#u8 := (u8_and_one_zero_iff p.flags).2 hmod0
      obtain ⟨u, rfl, hcl⟩ := rawToTree_levels_ok (cma.poly hand0) l hl
      exact levelClosed_of_levelClosedA hok.levelsWF hlevels hcl
    have hdecMeta := decodeMeta_of_packed hok cma hwide hfb hfreePart hpolyPart hdecP
    obtain ⟨m, hdecM, hmSpec⟩ := hdecMeta
    exact ⟨nv, m, raw, by rw [hnd, Option.bind_some, hnv], hdecN, hdecM, hden, hlvIn, hmSpec⟩
  -- Assemble decodeAll for decodeNode and decodeMeta
  have hdecNodes : ∃ ns : List (NodeView Nat),
      (List.range (dir.countOf PACKED_NODES)).mapM (decodeNode b dir) = some ns := by
    have hrec : ∀ k (hk : k ≤ arenaLen input.t.scope.packed),
        ∃ ns, (List.range k).mapM (decodeNode b dir) = some ns := by
      intro k
      induction k with
      | zero => intro _; exact ⟨[], rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨ns, hns⟩ := ih (by omega)
        obtain ⟨nv, _, _, _, hdn, _, _, _, _⟩ := hperIdx k (by omega)
        exact ⟨ns ++ [nv], by rw [List.range_succ, List.mapM_append, hns, List.mapM_cons, List.mapM_nil, hdn]; rfl⟩
    rw [hcntP]; exact hrec _ (Nat.le_refl _)
  have hdecMetas : ∃ ms : List WireMeta,
      (List.range (dir.countOf PACKED_NODES)).mapM (decodeMeta b dir) = some ms := by
    have hrec : ∀ k (hk : k ≤ arenaLen input.t.scope.packed),
        ∃ ms, (List.range k).mapM (decodeMeta b dir) = some ms := by
      intro k
      induction k with
      | zero => intro _; exact ⟨[], rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨ms, hms⟩ := ih (by omega)
        obtain ⟨_, m, _, _, _, hdm, _, _, _⟩ := hperIdx k (by omega)
        exact ⟨ms ++ [m], by rw [List.range_succ, List.mapM_append, hms, List.mapM_cons, List.mapM_nil, hdm]; rfl⟩
    rw [hcntP]; exact hrec _ (Nat.le_refl _)
  obtain ⟨ns, hns⟩ := hdecNodes
  obtain ⟨ms, hms⟩ := hdecMetas
  have hnsLen : ns.length = arenaLen input.t.scope.packed := by
    rw [list_mapM_length hns, List.length_range, hcntP]
  have hmsLen : ms.length = arenaLen input.t.scope.packed := by
    rw [list_mapM_length hms, List.length_range, hcntP]
  have htermListEq : (termList input.t.scope).map (·.bind nodeView) = ns.map some := by
    apply List.ext_getElem (by simp [termList, hnsLen])
    intro i hi1 hi2
    have hi : i < arenaLen input.t.scope.packed := by simpa [termList] using hi1
    obtain ⟨nv, _, _, htc, hdn, _, _, _, _⟩ := hperIdx i hi
    have hget := list_mapM_getElem hns (i := i) (by rw [List.length_range, hcntP]; exact hi) (by omega)
    simp only [List.getElem_range] at hget
    rw [hdn] at hget
    have hnvEq : ns[i]'(by omega) = nv := Option.some.inj hget.symm
    simp only [List.getElem_map, termList, List.getElem_range, htc, hnvEq]
  have hlevelsSize : levels.size = arenaLen input.t.u.levels := by
    have h := congrArg List.length hlevels
    simp only [List.length_map, arenaList, List.length_range, Array.length_toList] at h
    omega
  refine ⟨ns.toArray, ms.toArray,
    by unfold decodeAll; rw [hns]; rfl,
    by unfold decodeAll; rw [hms]; rfl,
    by simpa using htermListEq,
    by simp [hmsLen, hnsLen],
    ?_, ?_⟩
  · intro i n hget l hl
    obtain ⟨hi, hni⟩ := Array.getElem?_eq_some_iff.mp hget
    have hiA : i < arenaLen input.t.scope.packed := by simpa [hnsLen] using hi
    obtain ⟨nv, _, raw, htc, hdn, _, hden, hlvIn, _⟩ := hperIdx i hiA
    have hgetN := list_mapM_getElem hns (i := i) (by rw [List.length_range, hcntP]; exact hiA) (by omega)
    simp only [List.getElem_range] at hgetN
    rw [hdn] at hgetN
    have hnEq : n = nv := by rw [← hni]; exact Option.some.inj hgetN.symm
    subst hnEq
    obtain ⟨nd, hnd, hnv⟩ := Option.bind_eq_some_iff.mp htc
    have hlMem := nodeLevels_subset_rawToTree (e := UScalar.ofNatCore i (by have := hok.packedBound; omega))
      (by simpa [U32.ofNatCore_val_eq] using hnd) hnv hden l hl
    obtain ⟨u, rfl, huLt⟩ := rawToTree_levels_ok hlvIn l hlMem
    dsimp only; omega
  · intro i hi
    have hiA : i < arenaLen input.t.scope.packed := by simpa [hnsLen] using hi
    obtain ⟨nv, m, raw, _, _, hdm, hden, _, hmSpec⟩ := hperIdx i hiA
    have hgetM := list_mapM_getElem hms (i := i) (by rw [List.length_range, hcntP]; exact hiA) (by omega)
    simp only [List.getElem_range] at hgetM
    rw [hdm] at hgetM
    have hmEq : ms[i]'(by omega) = m := Option.some.inj hgetM.symm
    refine ⟨rawToTree raw, m, ?_, by dsimp only; rw [List.getElem?_toArray, List.getElem?_eq_getElem (by omega), hmEq], hmSpec⟩
    have hunf := unfolds_of_rawTermDenotes hok.termStoreWF.packed (by simpa using htermListEq) hden
    simpa [U32.ofNatCore_val_eq] using hunf

end packed_rt

end PackedDecodeRTProof

theorem packedDecodeRoundTripSpec : PackedDecodeRoundTripSpec :=
  PackedDecodeRTProof.packedDecodeRoundTripSpec

namespace HintsFreshProof

section hints_fresh

private theorem sec_HINTS_val : flat.HINTS.val = HINTS := by
  unfold flat.HINTS HINTS; scalar_tac

private theorem sec_HINT_TABLE_val : flat.HINT_TABLE.val = HINT_TABLE := by
  unfold flat.HINT_TABLE HINT_TABLE; scalar_tac

private theorem opt_some_bind_h {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem option_expect_some {T : Type} {o : Option T} {msg : Str} {x : T}
    (h : core.option.Option.expect o msg = Result.ok x) : o = some x := by
  unfold core.option.Option.expect at h
  cases o with
  | none => exact (fail_not_ok h).elim
  | some y => cases Result.ok_injective h; rfl

private theorem vec_push_val {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.concat_eq_append]
  · exact (fail_not_ok h).elim

private theorem u32_checked_add_some {a b c : U32} (h : U32.checked_add a b = some c) :
    c.val = a.val + b.val ∧ a.val + b.val ≤ U32.max := by
  have hsp := U32.checked_add_bv_spec a b
  rw [h] at hsp
  exact ⟨by have := hsp.2; scalar_tac, by have := hsp.1; simp [U32.max, U32.numBits] at *; omega⟩

private theorem usize_cast_u32_val_h (k : U32) : (UScalar.cast UScalarTy.Usize k).val = k.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))

private theorem range_next_u32 {iter iter' : core.ops.range.Range U32} {o : Option U32}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = Result.ok (o, iter')) :
    (iter.start.val < iter.end.val →
      o = some iter.start ∧ iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end) ∧
    (iter.end.val ≤ iter.start.val → o = none ∧ iter' = iter) := by
  have hsp := core.iter.range.IteratorRange.next_UScalar_spec
    (ty := .U32)
    (cloneInst := core.clone.CloneU32)
    (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl)
    (fun _ _ => rfl)
    iter
  change core.iter.range.IteratorRange.next core.iter.range.StepU32 iter ⦃ _ ⦄ at hsp
  rw [h, WP.spec_ok] at hsp
  obtain ⟨hcond, hend⟩ := hsp
  constructor
  · intro hlt
    rw [ite_eq_left hlt] at hcond
    exact ⟨hcond.1, hcond.2, hend⟩
  · intro hge
    have hnot : ¬ (iter.start.val < iter.end.val) := by omega
    rw [ite_eq_right hnot] at hcond
    refine ⟨hcond.1, ?_⟩
    cases iter; cases iter'; simp only at hcond hend
    have h1 := hcond.2; subst h1; subst hend; rfl

private theorem unpack_uncached_lt_len {s : scope_backend.Storage} {e : U32} {node : expr_ast.Node}
    (hwf : ArenaWF s.packed) (h : scope_backend.Storage.unpack_uncached s e = Result.ok node) :
    e.val < arenaLen s.packed := by
  unfold scope_backend.Storage.unpack_uncached at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi; cases Result.ok_injective hi
  obtain ⟨er, her, _⟩ := bind_eq_ok h
  unfold storage.producer.Arena.get_uncached at her
  obtain ⟨bl, hbl, her⟩ := bind_eq_ok her
  have hblEq : bl = s.packed.base.len := by
    unfold verified_arena.Arena.base_len at hbl
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hbl
    cases Result.ok_injective hbl; rfl
  rw [hblEq] at her
  split at her
  · rename_i hlt
    have hlt' : (UScalar.cast UScalarTy.Usize e).val < s.packed.base.len.val := hlt
    rw [usize_cast_u32_val_h] at hlt'
    unfold arenaLen; omega
  · obtain ⟨t, ht, _⟩ := bind_eq_ok her
    have hc := arenaCell_of_index (a := s.packed) ht
    rw [usize_cast_u32_val_h] at hc
    exact hwf.some_lt hc

private theorem hintKey_of_hint_index_key {node : expr_ast.Node} {nodes names k : U32}
    (h : hint_index.key node nodes names = Result.ok (some k)) :
    ∃ nv, nodeView node = some nv ∧ (hintKey nodes.val names.val nv).isSome := by
  unfold hint_index.key at h
  have hthen : ∀ f : U32,
      hint_index.key.closure.Insts.CoreOpsFunctionFnTupleU32OptionU32.call nodes f = Result.ok (some k) →
      f.val < nodes.val := by
    intro f hf
    unfold hint_index.key.closure.Insts.CoreOpsFunctionFnTupleU32OptionU32.call core.bool.Bool.then_some at hf
    by_cases hlt : f < nodes
    · exact hlt
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hf
      cases Result.ok_injective hf
  cases node with
  | Bound i =>
    obtain ⟨_, hle⟩ := u32_checked_add_some (Result.ok_injective h)
    have hlt : nodes.val + names.val < 2 ^ 32 := by simp [U32.max, U32.numBits] at hle; omega
    exact ⟨.bound i.val, rfl, by simp only [hintKey, ite_eq_left hlt]; rfl⟩
  | Free i =>
    obtain ⟨_, hle⟩ := u32_checked_add_some (Result.ok_injective h)
    have hlt : nodes.val + names.val < 2 ^ 32 := by simp [U32.max, U32.numBits] at hle; omega
    exact ⟨.free i.val, rfl, by simp only [hintKey, ite_eq_left hlt]; rfl⟩
  | «Sort» l =>
    obtain ⟨_, hle⟩ := u32_checked_add_some (Result.ok_injective h)
    have hlt : nodes.val + names.val < 2 ^ 32 := by simp [U32.max, U32.numBits] at hle; omega
    exact ⟨.sort l.val, rfl, by simp only [hintKey, ite_eq_left hlt]; rfl⟩
  | Const c us =>
    by_cases hltc : c < names
    · simp only [hltc, ↓reduceIte] at h
      obtain ⟨_, hle⟩ := u32_checked_add_some (Result.ok_injective h)
      have hlt : c.val < names.val ∧ nodes.val + c.val < 2 ^ 32 := by
        have hcn : c.val < names.val := hltc
        simp [U32.max, U32.numBits] at hle; omega
      exact ⟨.const c.val (universeArgs us), rfl, by simp only [hintKey, ite_eq_left hlt]; rfl⟩
    · simp only [hltc, ↓reduceIte] at h
      cases Result.ok_injective h
  | App f a =>
    have hfn := hthen f h
    exact ⟨.app f.val a.val, rfl, by simp only [hintKey, ite_eq_left hfn]; rfl⟩
  | Lam f a =>
    have hfn := hthen f h
    exact ⟨.lam f.val a.val, rfl, by simp only [hintKey, ite_eq_left hfn]; rfl⟩
  | Pi f a =>
    have hfn := hthen f h
    exact ⟨.pi f.val a.val, rfl, by simp only [hintKey, ite_eq_left hfn]; rfl⟩
  | Let f v b =>
    have hfn := hthen f h
    exact ⟨.letE f.val v.val b.val, rfl, by simp only [hintKey, ite_eq_left hfn]; rfl⟩
  | Proj n idx f =>
    have hfn := hthen f h
    exact ⟨.proj n.val idx.val f.val, rfl, by simp only [hintKey, ite_eq_left hfn]; rfl⟩
  | Nat n =>
    obtain ⟨_, hle⟩ := u32_checked_add_some (Result.ok_injective h)
    have hlt : nodes.val + names.val < 2 ^ 32 := by simp [U32.max, U32.numBits] at hle; omega
    exact ⟨.natLit n.val, rfl, by simp only [hintKey, ite_eq_left hlt]; rfl⟩
  | Str s =>
    obtain ⟨_, hle⟩ := u32_checked_add_some (Result.ok_injective h)
    have hlt : nodes.val + names.val < 2 ^ 32 := by simp [U32.max, U32.numBits] at hle; omega
    exact ⟨.strLit s, rfl, by simp only [hintKey, ite_eq_left hlt]; rfl⟩

private theorem unpack_uncached_hintKey_eq {sc : scope_backend.Storage} {e : U32}
    {node nd : expr_ast.Node} {nodes names : Nat}
    (hunc : ArenaUncachedMatches sc.packed)
    (hlt : e.val < arenaLen sc.packed)
    (hu : scope_backend.Storage.unpack_uncached sc e = Result.ok node)
    (hc : termCell sc e.val = some nd) :
    ∀ nv1 nv2, nodeView node = some nv1 → nodeView nd = some nv2 →
      hintKey nodes names nv1 = hintKey nodes names nv2 := by
  unfold scope_backend.Storage.unpack_uncached at hu
  obtain ⟨iu, hiu, hu⟩ := bind_eq_ok hu
  simp only [lift] at hiu; cases Result.ok_injective hiu
  obtain ⟨er, her, hu⟩ := bind_eq_ok hu
  obtain ⟨p, hp, hu⟩ := bind_eq_ok hu
  have hiuVal : (UScalar.cast UScalarTy.Usize e).val = e.val := usize_cast_u32_val_h e
  have hpCell : arenaCell sc.packed e.val = some p := by
    rw [← hiuVal]; exact arena_uncached_eq hunc (by rw [hiuVal]; exact hlt) her hp
  obtain ⟨nv, hdv, hu⟩ := bind_eq_ok hu
  unfold termCell at hc
  rw [hpCell, opt_some_bind_h] at hc
  unfold scope_backend.PackedNode.decode_view at hdv
  intro nv1 nv2 hnv1 hnv2
  cases hk : p.kind <;> rw [hk] at hdv hc
  · cases Result.ok_injective hdv; cases Result.ok_injective hu; cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv; cases Result.ok_injective hu; cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv; cases Result.ok_injective hu; cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv
    obtain ⟨clt, -, hu⟩ := bind_eq_ok hu
    have hconst : ∃ ua, node = .Const p.a ua := by
      cases clt with
      | Empty =>
        obtain ⟨ua, -, hu⟩ := bind_eq_ok hu; exact ⟨ua, (Result.ok_injective hu).symm⟩
      | Single l =>
        obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨ua, -, hu⟩ := bind_eq_ok hu
        exact ⟨ua, (Result.ok_injective hu).symm⟩
      | Pooled off =>
        obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨_, -, hu⟩ := bind_eq_ok hu
        obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨_, -, hu⟩ := bind_eq_ok hu
        obtain ⟨ua, -, hu⟩ := bind_eq_ok hu; exact ⟨ua, (Result.ok_injective hu).symm⟩
    obtain ⟨ua1, rfl⟩ := hconst
    obtain ⟨ls, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨ua2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv; cases Result.ok_injective hu; cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv; cases Result.ok_injective hu; cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv; cases Result.ok_injective hu; cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · obtain ⟨_, -, hdv⟩ := bind_eq_ok hdv; obtain ⟨v1, -, hdv⟩ := bind_eq_ok hdv
    obtain ⟨b1, -, hdv⟩ := bind_eq_ok hdv
    cases Result.ok_injective hdv; cases Result.ok_injective hu
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨v2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨b2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · obtain ⟨_, -, hdv⟩ := bind_eq_ok hdv; obtain ⟨n1, -, hdv⟩ := bind_eq_ok hdv
    obtain ⟨i1, -, hdv⟩ := bind_eq_ok hdv
    cases Result.ok_injective hdv; cases Result.ok_injective hu
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨n2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨i2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv
    obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨_, -, hu⟩ := bind_eq_ok hu
    obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨a1, -, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    obtain ⟨n2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl
  · cases Result.ok_injective hdv
    obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨_, -, hu⟩ := bind_eq_ok hu
    obtain ⟨_, -, hu⟩ := bind_eq_ok hu; obtain ⟨a1, -, hu⟩ := bind_eq_ok hu
    cases Result.ok_injective hu
    obtain ⟨s2, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc
    cases Option.some.inj hnv1; cases Option.some.inj hnv2; rfl

private theorem iterToList_map_all {I A B F : Type}
    {it : core.iter.traits.iterator.Iterator I A}
    {fn : core.ops.function.FnMut F A B} {f0 : F} {P : B → Prop}
    (hf : ∀ x y f', fn.call_mut f0 x = Result.ok (y, f') → f' = f0 ∧ P y) :
    ∀ (m : core.iter.adapters.map.Map I F) (acc l : List B),
      m.f = f0 → (∀ y ∈ acc, P y) →
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator it fn) m acc = Result.ok l →
      ∀ y ∈ l, P y := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro loop ih m acc l hmf hacc h
  beta_reduce at h
  obtain ⟨⟨item, m1⟩, hn, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator at hn
  dsimp only [StdModel.mapIterator] at hn
  obtain ⟨⟨aOpt, it1⟩, _, hn⟩ := bind_eq_ok hn
  simp only [Aeneas.Std.uncurry_apply_pair] at hn h
  cases aOpt with
  | none =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hn)
    cases Result.ok_injective h
    intro y hy; exact hacc y (List.mem_reverse.mp hy)
  | some a =>
    obtain ⟨⟨b, f1⟩, hcall, hn⟩ := bind_eq_ok hn
    rw [hmf] at hcall
    obtain ⟨rfl, hPb⟩ := hf a b f1 hcall
    simp only [Aeneas.Std.uncurry_apply_pair] at hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
    exact ih _ (b :: acc) l rfl (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hPb
      · exact hacc y hy) h

private theorem collect_map_all {I A B F : Type}
    {it : core.iter.traits.iterator.Iterator I A}
    {fn : core.ops.function.FnMut F A B} {f0 : F} {P : B → Prop}
    (hf : ∀ x y f', fn.call_mut f0 x = Result.ok (y, f') → f' = f0 ∧ P y)
    {m : core.iter.adapters.map.Map I F} {out : alloc.vec.Vec B}
    (hmf : m.f = f0)
    (h : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator it fn)
      (core.iter.traits.collect.FromIteratorVec B) m = Result.ok out) :
    ∀ y ∈ out.val, P y := by
  unfold core.iter.traits.iterator.Iterator.collect.default
    core.iter.traits.collect.FromIteratorVec
    alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, Std.bind_ok] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  split at h
  · rename_i hlenL
    cases Result.ok_injective h
    have hval : (alloc.vec.Vec.from l hlenL).val = l := by
      simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
    rw [hval]
    exact iterToList_map_all hf m ([] : List B) l hmf (fun _ h => by cases h) hl
  · exact (fail_not_ok h).elim

private theorem stream_hint_table_fresh_loop_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) :
    ∀ (m : Nat) (back : snapshot.encode.write_hints_fresh.closure_3 W → Usize)
      (out out' : flat.writer.Writer W) (bl : snapshot.encode.write_hints_fresh.closure_3 W)
      (buf : alloc.vec.Vec U32) (offset finalOff : U32)
      (iter : core.ops.range.Range U32) (backVal : Usize),
      iter.start.val ≤ iter.end.val → iter.end.val - iter.start.val = m →
      snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop wi si wi si back
        out bl buf offset iter = Result.ok (.Ok finalOff, out', backVal) →
      ∀ d0 c0, WriterAt abs out d0 c0 →
        ∃ d1 c1, ∃ ws : List U32,
          WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
          (∀ j, j ≠ HINT_TABLE - 1 → secView d1 c1 j = secView d0 c0 j) ∧
          secView d1 c1 (HINT_TABLE - 1) = secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 (buf.val ++ ws) ∧
          ws.length = m + 1 ∧
          (∀ (h0 : 0 < ws.length), ws[0]'h0 = offset) ∧
          (∀ (hm : m < ws.length), ws[m]'hm = finalOff) ∧
          ∀ k (hk : k + 1 < ws.length), (ws[k]'(by omega)).val ≤ (ws[k + 1]'hk).val := by
  intro m
  induction m with
  | zero =>
    intro back out out' bl buf offset finalOff iter backVal hle hm h
    rw [snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.eq_1] at h
    rcases bl with ⟨bi, bv⟩
    dsimp only at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, _⟩ := (range_next_u32 hnext).2 (by omega)
    subst ho
    obtain ⟨buf1, hpush, h⟩ := bind_eq_ok h
    have hbuf1 : buf1.val = buf.val ++ [offset] := vec_push_val hpush
    obtain ⟨⟨rW, out1⟩, hWrite, h⟩ := bind_eq_ok h
    cases rW with
    | Err _ =>
      obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
    | Ok _ =>
      obtain ⟨hOk, hp2⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, _⟩ := Prod.mk.inj hp2
      cases core.result.Result.Ok.inj hOk
      intro d0 c0 hx0
      obtain ⟨d1, c1, hx1, hd01, -, hv1⟩ := u32s_view hs hx0 hWrite
      refine ⟨d1, c1, [offset], hx1, hd01, fun j hj => ?_, ?_, rfl, fun _ => rfl, fun _ => rfl,
        fun k hk => by simp at hk⟩
      · rw [hv1 j, show flat.HINT_TABLE.val = HINT_TABLE from sec_HINT_TABLE_val, ite_eq_right hj]
      · rw [hv1 (HINT_TABLE - 1), show flat.HINT_TABLE.val = HINT_TABLE from sec_HINT_TABLE_val,
          ite_eq_left rfl, show (alloc.vec.Vec.deref buf1).val = buf1.val from by simp [alloc.vec.Vec.deref], hbuf1]
  | succ m ih =>
    intro back out out' bl buf offset finalOff iter backVal hle hm h
    rw [snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.eq_1] at h
    rcases bl with ⟨bi, bv⟩
    dsimp only at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hst1, hend1⟩ := (range_next_u32 hnext).1 (by omega)
    subst ho
    obtain ⟨buf1, hpush, h⟩ := bind_eq_ok h
    have hbuf1 : buf1.val = buf.val ++ [offset] := vec_push_val hpush
    obtain ⟨s, hs0, h⟩ := bind_eq_ok h
    cases s with
    | inr errT =>
      obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h)
      by_cases hfl : alloc.vec.Vec.len buf1 = snapshot.encode.stream_hint_table.CHUNK
      · simp only [hfl, ↓reduceIte] at hs0
        obtain ⟨⟨rW, _⟩, _, hs0⟩ := bind_eq_ok hs0
        cases rW with
        | Ok _ => obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0; cases Result.ok_injective hs0
        | Err _ => cases Sum.inr.inj (Result.ok_injective hs0); cases hOk
      · simp only [hfl, ↓reduceIte] at hs0; cases Result.ok_injective hs0
    | inl midT =>
      obtain ⟨out1, buf2, iter2⟩ := midT
      obtain ⟨⟨i2, bl1, callBack⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      simp only [lift] at ho1; cases Result.ok_injective ho1
      obtain ⟨offset1, hoff1, h⟩ := bind_eq_ok h
      obtain ⟨hoff1Val, _⟩ := u32_checked_add_some (option_expect_some hoff1)
      have hstep : ∀ d0 c0, WriterAt abs out d0 c0 →
          iter2 = iter1 ∧ ∃ dm cm, WriterAt abs out1 dm cm ∧ d0.length ≤ dm.length ∧
            (∀ j, j ≠ HINT_TABLE - 1 → secView dm cm j = secView d0 c0 j) ∧
            ∀ rest : List U32,
              secView dm cm (HINT_TABLE - 1) ++ leBytes32 (buf2.val ++ rest) =
                secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 (buf.val ++ (offset :: rest)) := by
        intro d0 c0 hx0
        by_cases hfl : alloc.vec.Vec.len buf1 = snapshot.encode.stream_hint_table.CHUNK
        · simp only [hfl, ↓reduceIte] at hs0
          obtain ⟨⟨rW, outW⟩, hWrite, hs0⟩ := bind_eq_ok hs0
          cases rW with
          | Err _ => cases Result.ok_injective hs0
          | Ok _ =>
            obtain ⟨bufClr, hclr, hs0⟩ := bind_eq_ok hs0
            have hclrVal : bufClr.val = [] := by
              unfold alloc.vec.Vec.clear at hclr; cases Result.ok_injective hclr; rfl
            obtain ⟨rfl, rfl, rfl⟩ : outW = out1 ∧ bufClr = buf2 ∧ iter1 = iter2 := by
              simpa only [Result.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] using hs0
            obtain ⟨dm, cm, hxm, hd0m, -, hvM⟩ := u32s_view hs hx0 hWrite
            refine ⟨rfl, dm, cm, hxm, hd0m, fun j hj => ?_, fun rest => ?_⟩
            · rw [hvM j, show flat.HINT_TABLE.val = HINT_TABLE from sec_HINT_TABLE_val, ite_eq_right hj]
            · rw [hvM (HINT_TABLE - 1), show flat.HINT_TABLE.val = HINT_TABLE from sec_HINT_TABLE_val,
                ite_eq_left rfl, show (alloc.vec.Vec.deref buf1).val = buf1.val from by simp [alloc.vec.Vec.deref],
                hclrVal, List.nil_append, List.append_assoc,
                ← leBytes32_append, hbuf1, List.append_assoc, List.singleton_append]
        · simp only [hfl, ↓reduceIte] at hs0
          obtain ⟨rfl, rfl, rfl⟩ : out = out1 ∧ buf1 = buf2 ∧ iter1 = iter2 := by
            simpa only [Result.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] using hs0
          exact ⟨rfl, d0, c0, hx0, Nat.le_refl _, fun _ _ => rfl, fun rest => by
            rw [hbuf1, List.append_assoc, List.singleton_append]⟩
      intro d0 c0 hx0
      obtain ⟨hiter2Eq, dm, cm, hxm, hd0m, hotherM, hsecM⟩ := hstep d0 c0 hx0
      have hrest := ih _ out1 out' bl1 buf2 offset1 finalOff iter2 backVal
        (by rw [hiter2Eq, hend1]; omega) (by rw [hiter2Eq, hend1]; omega) h dm cm hxm
      obtain ⟨d1, c1, wsR, hx1, hdm1, hother1, hsec1, hlenR, h0R, hendR, hmonoR⟩ := hrest
      refine ⟨d1, c1, offset :: wsR, hx1, Nat.le_trans hd0m hdm1,
        fun j hj => by rw [hother1 j hj, hotherM j hj],
        by rw [hsec1, hsecM wsR],
        by simp [hlenR], fun _ => rfl, fun hm' => by simpa using hendR (by omega), fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0R (by omega)]
        omega
      | succ k' =>
        have hk' : k' + 1 < wsR.length := by simp at hk; omega
        simpa using hmonoR k' hk'

private theorem write_hints_fresh_loop1_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) (P : U32 → Prop)
    (totalKeys : U32) (entries : alloc.vec.Vec (U32 × U64 × U32))
    (hP : ∀ e ∈ entries.val, P e.2.2) :
    ∀ (m : Nat) (iter : core.slice.iter.Iter (U32 × U64 × U32))
      (out out' : flat.writer.Writer W) (hintBuf : alloc.vec.Vec U32),
      iter.slice.val = entries.val →
      iter.i ≤ entries.val.length →
      entries.val.length - iter.i = m →
      hintBuf.val.length % 2 = 0 →
      (∀ j (hj : 2 * j + 1 < hintBuf.val.length), P (hintBuf.val[2 * j + 1]'hj)) →
      snapshot.encode.write_hints_fresh_loop1 wi si iter out totalKeys entries hintBuf =
        Result.ok (.Ok (), out') →
      ∀ d0 c0, WriterAt abs out d0 c0 →
        ∃ d1 c1, ∃ hintWs tableWs : List U32,
          WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
          (∀ j, j ≠ HINTS - 1 → j ≠ HINT_TABLE - 1 → secView d1 c1 j = secView d0 c0 j) ∧
          secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 (hintBuf.val ++ hintWs) ∧
          secView d1 c1 (HINT_TABLE - 1) = secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 tableWs ∧
          hintWs.length = 2 * m ∧
          tableWs.length = totalKeys.val + 1 ∧
          (∀ (h0 : 0 < tableWs.length), tableWs[0]'h0 = 0#u32) ∧
          (∀ (ht : totalKeys.val < tableWs.length), (tableWs[totalKeys.val]'ht).val = entries.val.length) ∧
          (∀ k (hk : k + 1 < tableWs.length), (tableWs[k]'(by omega)).val ≤ (tableWs[k + 1]'hk).val) ∧
          ∀ j (hj : 2 * j + 1 < hintWs.length), P (hintWs[2 * j + 1]'hj) := by
  intro m
  induction m with
  | zero =>
    intro iter out out' hintBuf hsl hle hm hbufEven hbufP h
    rw [snapshot.encode.write_hints_fresh_loop1.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.slice.iter.IteratorSliceIter.next at hnext
    have hge : ¬ iter.i < iter.slice.len := by simp only [Slice.len, hsl, Usize.ofNatCore_val_eq]; omega
    rw [dite_eq_right hge] at hnext
    cases Result.ok_injective hnext
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    have hbEq : b = decide (hintBuf.val.length = 0) := by
      unfold alloc.vec.Vec.is_empty at hb; cases Result.ok_injective hb
      cases hintBuf.val <;> rfl
    subst hbEq
    obtain ⟨s, hs0, h⟩ := bind_eq_ok h
    cases s with
    | inr errP =>
      obtain ⟨rE, outE⟩ := errP
      obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h)
      by_cases hbe : hintBuf.val.length = 0
      · simp only [hbe, decide_true, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      · simp only [hbe, decide_false, Bool.false_eq_true, ↓reduceIte] at hs0
        obtain ⟨⟨rW, _⟩, _, hs0⟩ := bind_eq_ok hs0
        cases rW with
        | Ok _ => cases Result.ok_injective hs0
        | Err _ =>
          obtain ⟨hEq, _⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs0))
          rw [← hEq] at hOk; cases hOk
    | inl out1 =>
      obtain ⟨⟨rT, out2, c⟩, hstream, h⟩ := bind_eq_ok h
      cases rT with
      | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
      | Ok val =>
        rcases c with ⟨ei, _⟩
        change (if ei = alloc.vec.Vec.len entries then
          (do
            let left_val ← lift (UScalar.cast .Usize val)
            if left_val = alloc.vec.Vec.len entries then Result.ok (core.result.Result.Ok (), out2)
            else (do let _ ← core.fmt.Arguments.from_str (toStr "hint directory total mismatch"); fail Error.panic))
        else (do let _ ← core.fmt.Arguments.from_str (toStr "a hinted node's key beyond the index"); fail Error.panic)) =
          Result.ok (core.result.Result.Ok (), out') at h
        by_cases hei : ei = alloc.vec.Vec.len entries
        · simp only [hei, ↓reduceIte] at h
          obtain ⟨lv, hlv, h⟩ := bind_eq_ok h
          simp only [lift] at hlv; cases Result.ok_injective hlv
          by_cases hlvEq : UScalar.cast UScalarTy.Usize val = alloc.vec.Vec.len entries
          · simp only [hlvEq, ↓reduceIte] at h
            obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective h)
            have hvalLen : val.val = entries.val.length := by
              have := congrArg UScalar.val hlvEq
              rw [usize_cast_u32_val_h] at this; exact this
            unfold snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3 at hstream
            obtain ⟨⟨rT', out2', backVal⟩, hloop, hstream⟩ := bind_eq_ok hstream
            obtain ⟨hrT', hp2⟩ := Prod.mk.inj (Result.ok_injective hstream)
            obtain ⟨hout2', _⟩ := Prod.mk.inj hp2
            rw [hrT', hout2', houtEq] at hloop
            have h0val : (0#u32 : U32).val = 0 := U32.ofNatCore_val_eq _
            have hbufNil : (alloc.vec.Vec.with_capacity U32 snapshot.encode.stream_hint_table.CHUNK).val = [] := rfl
            intro d0 c0 hx0
            have hflush : ∃ dm cm, WriterAt abs out1 dm cm ∧ d0.length ≤ dm.length ∧
                (∀ j, j ≠ HINTS - 1 → secView dm cm j = secView d0 c0 j) ∧
                secView dm cm (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 hintBuf.val := by
              by_cases hbe : hintBuf.val.length = 0
              · simp only [hbe, decide_true, ↓reduceIte] at hs0
                cases Sum.inl.inj (Result.ok_injective hs0)
                have hnil : hintBuf.val = [] := List.eq_nil_of_length_eq_zero hbe
                exact ⟨d0, c0, hx0, Nat.le_refl _, fun _ _ => rfl, by simp [hnil, leBytes32]⟩
              · simp only [hbe, decide_false, Bool.false_eq_true, ↓reduceIte] at hs0
                obtain ⟨⟨rW, outW⟩, hWrite, hs0⟩ := bind_eq_ok hs0
                cases rW with
                | Err _ => cases Result.ok_injective hs0
                | Ok _ =>
                  cases Sum.inl.inj (Result.ok_injective hs0)
                  obtain ⟨dm, cm, hxm, hd0m, -, hvM⟩ := u32s_view hs hx0 hWrite
                  refine ⟨dm, cm, hxm, hd0m, fun j hj => ?_, ?_⟩
                  · rw [hvM j, show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right hj]
                  · rw [hvM (HINTS - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_left rfl,
                      show (alloc.vec.Vec.deref hintBuf).val = hintBuf.val from by simp [alloc.vec.Vec.deref]]
            obtain ⟨dm, cm, hxm, hd0m, hotherM, hsecHM⟩ := hflush
            obtain ⟨d1, c1, tableWs, hx1, hdm1, hother1, hsecT, hlenT, h0T, hendT, hmonoT⟩ :=
              stream_hint_table_fresh_loop_spec wi si abs hs totalKeys.val _ out1 out' _ _ 0#u32 val
                { start := 0#u32, «end» := totalKeys } backVal (by dsimp only; omega) (by dsimp only; omega)
                hloop dm cm hxm
            rw [hbufNil, List.nil_append] at hsecT
            refine ⟨d1, c1, [], tableWs, hx1, Nat.le_trans hd0m hdm1,
              fun j hj1 hj2 => by rw [hother1 j hj2, hotherM j hj1],
              by rw [hother1 (HINTS - 1) (by decide), hsecHM, List.append_nil],
              by rw [hsecT, hotherM (HINT_TABLE - 1) (by decide)],
              rfl, hlenT, h0T, fun ht => by rw [hendT ht, hvalLen], hmonoT, fun j hj => by simp at hj⟩
          · simp only [hlvEq, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h; exact (fail_not_ok h).elim
        · simp only [hei, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h; exact (fail_not_ok h).elim
  | succ m ih =>
    intro iter out out' hintBuf hsl hle hm hbufEven hbufP h
    rw [snapshot.encode.write_hints_fresh_loop1.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.slice.iter.IteratorSliceIter.next at hnext
    have hlt : iter.i < iter.slice.len := by simp only [Slice.len, hsl, Usize.ofNatCore_val_eq]; omega
    rw [dite_eq_left hlt] at hnext
    cases Result.ok_injective hnext
    set e := iter.slice[iter.i]'hlt
    obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
    simp only [lift] at hi0; cases Result.ok_injective hi0
    obtain ⟨hb1, hhb1, h⟩ := bind_eq_ok h
    obtain ⟨hb2, hhb2, h⟩ := bind_eq_ok h
    have hhb1Val : hb1.val = hintBuf.val ++ [UScalar.cast .U32 e.2.1] := vec_push_val hhb1
    have hhb2Val : hb2.val = hintBuf.val ++ [UScalar.cast .U32 e.2.1, e.2.2] := by
      rw [vec_push_val hhb2, hhb1Val, List.append_assoc]; rfl
    have heMem : e ∈ entries.val := by
      have hlt' : iter.i < iter.slice.val.length := hlt
      have : e = iter.slice.val[iter.i]'hlt' := rfl
      rw [this, ← hsl]; exact List.getElem_mem hlt'
    have heP : P e.2.2 := hP e heMem
    have hhb2Even : hb2.val.length % 2 = 0 := by rw [hhb2Val, List.length_append]; dsimp only [List.length]; omega
    have hhb2P : ∀ j (hj : 2 * j + 1 < hb2.val.length), P (hb2.val[2 * j + 1]'hj) := by
      intro j hj
      have haux : ∀ (l : List U32), l = hintBuf.val ++ [UScalar.cast .U32 e.2.1, e.2.2] →
          ∀ (hj' : 2 * j + 1 < l.length), P (l[2 * j + 1]'hj') := by
        rintro _ rfl hj'
        by_cases hj1 : 2 * j + 1 < hintBuf.val.length
        · rw [List.getElem_append_left hj1]; exact hbufP j hj1
        · rw [List.getElem_append_right (Nat.le_of_not_lt hj1)]
          have hidx : 2 * j + 1 - hintBuf.val.length = 1 := by
            rw [List.length_append] at hj'; dsimp only [List.length] at hj'; omega
          simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]; exact heP
      exact haux hb2.val hhb2Val hj
    by_cases hfl : alloc.vec.Vec.len hb2 = snapshot.encode.write_hints_fresh.HINT_CHUNK
    · simp only [hfl, ↓reduceIte] at h
      obtain ⟨⟨rW, out1⟩, hWrite, h⟩ := bind_eq_ok h
      cases rW with
      | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
      | Ok _ =>
        obtain ⟨hb3, hclr, h⟩ := bind_eq_ok h
        have hclrVal : hb3.val = [] := by
          unfold alloc.vec.Vec.clear at hclr; cases Result.ok_injective hclr; rfl
        have hrest := ih { slice := iter.slice, i := iter.i + 1 } out1 out' hb3
          hsl (by dsimp only; omega) (by dsimp only; omega) (by simp [hclrVal])
          (fun j hj => by simp [hclrVal] at hj) h
        intro d0 c0 hx0
        obtain ⟨dm, cm, hxm, hd0m, -, hvM⟩ := u32s_view hs hx0 hWrite
        obtain ⟨d1, c1, hintR, tableWs, hx1, hdm1, hother1, hsecH1, hsecT1, hlenR, hlenT, h0T, hendT, hmonoT, hPR⟩ :=
          hrest dm cm hxm
        refine ⟨d1, c1, [UScalar.cast .U32 e.2.1, e.2.2] ++ hintR, tableWs, hx1, Nat.le_trans hd0m hdm1,
          fun j hj1 hj2 => by
            rw [hother1 j hj1 hj2, hvM j, show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right hj1],
          ?_,
          by rw [hsecT1, hvM (HINT_TABLE - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right (by decide)],
          by rw [List.length_append, hlenR]; dsimp only [List.length]; omega,
          hlenT, h0T, hendT, hmonoT, fun j hj => ?_⟩
        · rw [hsecH1, hvM (HINTS - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_left rfl,
            show (alloc.vec.Vec.deref hb2).val = hb2.val from by simp [alloc.vec.Vec.deref],
            hclrVal, List.nil_append, List.append_assoc, ← leBytes32_append, hhb2Val, List.append_assoc]
        · cases j with
          | zero => exact heP
          | succ j' =>
            have hj' : 2 * j' + 1 < hintR.length := by rw [List.length_append] at hj; dsimp only [List.length] at hj; omega
            simpa [Nat.mul_succ, Nat.add_assoc] using hPR j' hj'
    · simp only [hfl, ↓reduceIte] at h
      have hrest := ih { slice := iter.slice, i := iter.i + 1 } out out' hb2
        hsl (by dsimp only; omega) (by dsimp only; omega) hhb2Even hhb2P h
      intro d0 c0 hx0
      obtain ⟨d1, c1, hintR, tableWs, hx1, hd01, hother1, hsecH1, hsecT1, hlenR, hlenT, h0T, hendT, hmonoT, hPR⟩ :=
        hrest d0 c0 hx0
      refine ⟨d1, c1, [UScalar.cast .U32 e.2.1, e.2.2] ++ hintR, tableWs, hx1, hd01, hother1,
        by rw [hsecH1, hhb2Val, List.append_assoc], hsecT1,
        by rw [List.length_append, hlenR]; dsimp only [List.length]; omega,
        hlenT, h0T, hendT, hmonoT, fun j hj => ?_⟩
      cases j with
      | zero => exact heP
      | succ j' =>
        have hj' : 2 * j' + 1 < hintR.length := by rw [List.length_append] at hj; dsimp only [List.length] at hj; omega
        simpa [Nat.mul_succ, Nat.add_assoc] using hPR j' hj'

private theorem lawfulRustOrd_u32_f :
    Leap.Statement.LawfulRustOrd core.cmp.OrdU32 (fun a b : U32 => compare a.val b.val) := by
  refine ⟨⟨fun a => by simp [Ord.compare, compareOfLessAndEq],
    fun a b => by
      simp only [Ord.compare, compareOfLessAndEq]
      split <;> split <;> (try split) <;> simp <;> omega,
    fun a b c hab hbc => by
      simp only [Ord.compare, compareOfLessAndEq] at hab hbc ⊢
      split at hab <;> (try split at hab) <;> split at hbc <;> (try split at hbc) <;>
        split <;> (try split) <;> simp_all; omega⟩, fun a b => ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change Result.ok (core.cmp.impls.PartialOrdU32.lt a b) = Result.ok (compare a.val b.val == .lt)
    congr 1; unfold core.cmp.impls.PartialOrdU32.lt
    by_cases hlt : a.val < b.val <;> by_cases heq : a.val = b.val <;>
      simp [Ord.compare, compareOfLessAndEq, hlt, heq]
  · change Result.ok (core.cmp.impls.PartialOrdU32.le a b) = Result.ok (compare a.val b.val != .gt)
    congr 1; unfold core.cmp.impls.PartialOrdU32.le
    by_cases hlt : a.val < b.val
    · simp [Ord.compare, compareOfLessAndEq, hlt, Nat.le_of_lt hlt]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hgt : ¬ a.val ≤ b.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hgt]
  · change Result.ok (core.cmp.impls.PartialOrdU32.gt a b) = Result.ok (compare a.val b.val == .gt)
    congr 1; unfold core.cmp.impls.PartialOrdU32.gt
    by_cases hlt : a.val < b.val
    · have hngt : ¬ b.val < a.val := by omega
      simp [Ord.compare, compareOfLessAndEq, hlt, hngt]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hgt : b.val < a.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hgt]
  · change Result.ok (core.cmp.impls.PartialOrdU32.ge a b) = Result.ok (compare a.val b.val != .lt)
    congr 1; unfold core.cmp.impls.PartialOrdU32.ge
    by_cases hlt : a.val < b.val
    · have hnge : ¬ b.val ≤ a.val := by omega
      simp [Ord.compare, compareOfLessAndEq, hlt, hnge]
    · have hge : b.val ≤ a.val := by omega
      by_cases heq : a.val = b.val <;> simp [Ord.compare, compareOfLessAndEq, hlt, heq, hge]

private theorem lawfulRustOrd_u64_f :
    Leap.Statement.LawfulRustOrd core.cmp.OrdU64 (fun a b : U64 => compare a.val b.val) := by
  refine ⟨⟨fun a => by simp [Ord.compare, compareOfLessAndEq],
    fun a b => by
      simp only [Ord.compare, compareOfLessAndEq]
      split <;> split <;> (try split) <;> simp <;> omega,
    fun a b c hab hbc => by
      simp only [Ord.compare, compareOfLessAndEq] at hab hbc ⊢
      split at hab <;> (try split at hab) <;> split at hbc <;> (try split at hbc) <;>
        split <;> (try split) <;> simp_all; omega⟩, fun a b => ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change Result.ok (core.cmp.impls.PartialOrdU64.lt a b) = Result.ok (compare a.val b.val == .lt)
    congr 1; unfold core.cmp.impls.PartialOrdU64.lt
    by_cases hlt : a.val < b.val <;> by_cases heq : a.val = b.val <;>
      simp [Ord.compare, compareOfLessAndEq, hlt, heq]
  · change Result.ok (core.cmp.impls.PartialOrdU64.le a b) = Result.ok (compare a.val b.val != .gt)
    congr 1; unfold core.cmp.impls.PartialOrdU64.le
    by_cases hlt : a.val < b.val
    · simp [Ord.compare, compareOfLessAndEq, hlt, Nat.le_of_lt hlt]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hgt : ¬ a.val ≤ b.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hgt]
  · change Result.ok (core.cmp.impls.PartialOrdU64.gt a b) = Result.ok (compare a.val b.val == .gt)
    congr 1; unfold core.cmp.impls.PartialOrdU64.gt
    by_cases hlt : a.val < b.val
    · have hngt : ¬ b.val < a.val := by omega
      simp [Ord.compare, compareOfLessAndEq, hlt, hngt]
    · by_cases heq : a.val = b.val
      · simp [Ord.compare, compareOfLessAndEq, heq]
      · have hgt : b.val < a.val := by omega
        simp [Ord.compare, compareOfLessAndEq, hlt, heq, hgt]
  · change Result.ok (core.cmp.impls.PartialOrdU64.ge a b) = Result.ok (compare a.val b.val != .lt)
    congr 1; unfold core.cmp.impls.PartialOrdU64.ge
    by_cases hlt : a.val < b.val
    · have hnge : ¬ b.val ≤ a.val := by omega
      simp [Ord.compare, compareOfLessAndEq, hlt, hnge]
    · have hge : b.val ≤ a.val := by omega
      by_cases heq : a.val = b.val <;> simp [Ord.compare, compareOfLessAndEq, hlt, heq, hge]

private theorem lawfulRustOrd_reverse_f {T : Type} {ord : core.cmp.Ord T} {cmp : T → T → Ordering}
    (h : Leap.Statement.LawfulRustOrd ord cmp) :
    Leap.Statement.LawfulRustOrd (core.cmp.Reverse.Insts.CoreCmpOrd ord)
      (fun a b : core.cmp.Reverse T => cmp b a) := by
  refine ⟨⟨fun a => h.1.1 a, fun a b => h.1.2.1 b a,
    fun a b c hab hbc => h.1.2.2 c b a hbc hab⟩, fun a b => ?_⟩
  have hm := h.2 b a
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩

private def cmpLex4_f {W V U T : Type}
    (cW : W → W → Ordering) (cV : V → V → Ordering) (cU : U → U → Ordering) (cT : T → T → Ordering)
    (a b : W × V × U × T) : Ordering :=
  match cW a.1 b.1 with
  | .eq => match cV a.2.1 b.2.1 with
    | .eq => match cU a.2.2.1 b.2.2.1 with
      | .eq => cT a.2.2.2 b.2.2.2
      | o => o
    | o => o
  | o => o

private theorem totalPreorder_lex2_f {A B : Type} {cA : A → A → Ordering} {cB : B → B → Ordering}
    (hA : Leap.Statement.TotalPreorder cA) (hB : Leap.Statement.TotalPreorder cB) :
    Leap.Statement.TotalPreorder (fun (a b : A × B) => match cA a.1 b.1 with | .eq => cB a.2 b.2 | o => o) := by
  refine ⟨fun a => by simp [hA.1, hB.1], fun a b => ?_, fun a b c hab hbc => ?_⟩
  · have h1 := hA.2.1 a.1 b.1; have h2 := hA.2.1 b.1 a.1; have h3 := hB.2.1 a.2 b.2
    cases c1 : cA a.1 b.1 <;> cases c2 : cA b.1 a.1 <;> simp_all
  · dsimp only at hab hbc ⊢
    have h1 := hA.2.2 a.1 b.1 c.1
    have h2 := hA.2.1 a.1 b.1
    have h3 := hA.2.1 b.1 c.1
    have h6 := hA.2.1 a.1 c.1
    have h4 := hA.2.2 c.1 a.1 b.1
    have h5 := hA.2.2 b.1 c.1 a.1
    cases cab : cA a.1 b.1 with
    | gt => rw [cab] at hab; exact absurd rfl hab
    | lt =>
      cases cbc : cA b.1 c.1 with
      | gt => rw [cbc] at hbc; exact absurd rfl hbc
      | lt =>
        cases cac : cA a.1 c.1 with
        | lt => simp
        | eq =>
          have hba : cA b.1 a.1 = .gt := h2.mp cab
          have hca : cA c.1 a.1 ≠ .gt := fun hgt => by rw [h6.mpr hgt] at cac; cases cac
          exact absurd hba (h5 (by rw [cbc]; decide) hca)
        | gt => exact absurd (h1 (by rw [cab]; decide) (by rw [cbc]; decide)) (by rw [cac]; decide)
      | eq =>
        cases cac : cA a.1 c.1 with
        | lt => simp
        | eq =>
          have hba : cA b.1 a.1 = .gt := h2.mp cab
          have hca : cA c.1 a.1 ≠ .gt := fun hgt => by rw [h6.mpr hgt] at cac; cases cac
          exact absurd hba (h5 (by rw [cbc]; decide) hca)
        | gt => exact absurd (h1 (by rw [cab]; decide) (by rw [cbc]; decide)) (by rw [cac]; decide)
    | eq =>
      cases cbc : cA b.1 c.1 with
      | gt => rw [cbc] at hbc; exact absurd rfl hbc
      | lt =>
        cases cac : cA a.1 c.1 with
        | lt => simp
        | eq =>
          have hcb : cA c.1 b.1 = .gt := h3.mp cbc
          have hca : cA c.1 a.1 ≠ .gt := fun hgt => by rw [h6.mpr hgt] at cac; cases cac
          exact absurd hcb (h4 hca (by rw [cab]; decide))
        | gt => exact absurd (h1 (by rw [cab]; decide) (by rw [cbc]; decide)) (by rw [cac]; decide)
      | eq =>
        cases cac : cA a.1 c.1 with
        | lt => simp
        | eq => rw [cab] at hab; rw [cbc] at hbc; exact hB.2.2 a.2 b.2 c.2 hab hbc
        | gt => exact absurd (h1 (by rw [cab]; decide) (by rw [cbc]; decide)) (by rw [cac]; decide)

private theorem lawfulRustOrd_tuple4_f {W V U T : Type}
    {oW : core.cmp.Ord W} {oV : core.cmp.Ord V} {oU : core.cmp.Ord U} {oT : core.cmp.Ord T}
    {cW : W → W → Ordering} {cV : V → V → Ordering} {cU : U → U → Ordering} {cT : T → T → Ordering}
    (hW : Leap.Statement.LawfulRustOrd oW cW) (hV : Leap.Statement.LawfulRustOrd oV cV)
    (hU : Leap.Statement.LawfulRustOrd oU cU) (hT : Leap.Statement.LawfulRustOrd oT cT) :
    Leap.Statement.LawfulRustOrd (TupleWVUT.Insts.CoreCmpOrd oW oV oU oT) (cmpLex4_f cW cV cU cT) := by
  have htp : Leap.Statement.TotalPreorder (cmpLex4_f cW cV cU cT) :=
    totalPreorder_lex2_f hW.1 (totalPreorder_lex2_f hV.1 (totalPreorder_lex2_f hU.1 hT.1))
  refine ⟨htp, fun a b => ?_⟩
  have mW := hW.2 a.1 b.1
  have mV := hV.2 a.2.1 b.2.1
  have mU := hU.2 a.2.2.1 b.2.2.1
  have mT := hT.2 a.2.2.2 b.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold TupleWVUT.Insts.CoreCmpOrd TupleWVUT.Insts.CoreCmpOrd.cmp cmpLex4_f
    simp only [mW.1, Std.bind_ok]
    cases cW a.1 b.1 <;> simp [mV.1]
    cases cV a.2.1 b.2.1 <;> simp [mU.1]
    cases cU a.2.2.1 b.2.2.1 <;> simp [mT.1]
  · unfold TupleWVUT.Insts.CoreCmpOrd TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT
      TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.partial_cmp cmpLex4_f
    simp only [mW.2.1, Std.bind_ok]
    cases cW a.1 b.1 <;> simp [mV.2.1]
    cases cV a.2.1 b.2.1 <;> simp [mU.2.1]
    cases cU a.2.2.1 b.2.2.1 <;> simp [mT.2.1]
  · unfold TupleWVUT.Insts.CoreCmpOrd TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT
      TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.lt cmpLex4_f
    simp only [mW.2.1, Std.bind_ok]
    cases cW a.1 b.1 <;> simp [mV.2.1]
    cases cV a.2.1 b.2.1 <;> simp [mU.2.1]
    cases cU a.2.2.1 b.2.2.1 <;> simp [mT.2.2.1]
  · unfold TupleWVUT.Insts.CoreCmpOrd TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT
      TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.le cmpLex4_f
    simp only [mW.2.1, Std.bind_ok]
    cases cW a.1 b.1 <;> simp [mV.2.1]
    cases cV a.2.1 b.2.1 <;> simp [mU.2.1]
    cases cU a.2.2.1 b.2.2.1 <;> simp [mT.2.2.2.1]
  · unfold TupleWVUT.Insts.CoreCmpOrd TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT
      TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.gt cmpLex4_f
    simp only [mW.2.1, Std.bind_ok]
    cases cW a.1 b.1 <;> simp [mV.2.1]
    cases cV a.2.1 b.2.1 <;> simp [mU.2.1]
    cases cU a.2.2.1 b.2.2.1 <;> simp [mT.2.2.2.2.1]
  · unfold TupleWVUT.Insts.CoreCmpOrd TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT
      TupleWVUT.Insts.CoreCmpPartialOrdTupleWVUT.ge cmpLex4_f
    simp only [mW.2.1, Std.bind_ok]
    cases cW a.1 b.1 <;> simp [mV.2.1]
    cases cV a.2.1 b.2.1 <;> simp [mU.2.1]
    cases cU a.2.2.1 b.2.2.1 <;> simp [mT.2.2.2.2.2]

theorem writeHintsFreshSpec : WriteHintsFreshSpec := by
  intro W wi si abs input x0 x1 nodeCount nameCount totalKeys hsort hs hok hncVal hnmVal htotVal hcall
  unfold snapshot.encode.write_hints_fresh at hcall
  obtain ⟨s, _, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨o, _, hcall2⟩ := bind_eq_ok hcall1
  obtain ⟨ids, _, hcall3⟩ := bind_eq_ok hcall2
  obtain ⟨s1, _, hcall4⟩ := bind_eq_ok hcall3
  obtain ⟨iter, _, hcall5⟩ := bind_eq_ok hcall4
  obtain ⟨ids1, _, hcall7⟩ := bind_eq_ok hcall5
  obtain ⟨ii, _, hcall8⟩ := bind_eq_ok hcall7
  obtain ⟨m, hm, hcall9⟩ := bind_eq_ok hcall8
  have hmF : m.f = (input, nodeCount, nameCount) := by
    unfold core.iter.traits.iterator.Iterator.map.default at hm
    cases Result.ok_injective hm; rfl
  obtain ⟨entries, hcoll, hcall10⟩ := bind_eq_ok hcall9
  obtain ⟨⟨s2, derefBack⟩, hdm, hcall11⟩ := bind_eq_ok hcall10
  have hs2Val : s2.val = entries.val ∧ ∀ s', (derefBack s').val = s'.val := by
    unfold alloc.vec.Vec.deref_mut at hdm; cases Result.ok_injective hdm; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨s3, hsortCall, hcall12⟩ := bind_eq_ok hcall11
  obtain ⟨iter1, hiter1, hcall13⟩ := bind_eq_ok hcall12
  have hiter1Eq : iter1 = { slice := (derefBack s3).slice, i := 0 } := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      core.slice.Slice.iter at hiter1
    cases Result.ok_injective hiter1; rfl
  rw [hiter1Eq] at hcall13
  let P : U32 → Prop := fun id =>
    id.val < arenaLen input.t.scope.packed ∧
    ∃ node k, scope_backend.Storage.unpack_uncached input.t.scope id = Result.ok node ∧
      hint_index.key node nodeCount nameCount = Result.ok (some k)
  have hcl : ∀ x y f',
      (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32 wi si).call_mut
        (input, nodeCount, nameCount) x = Result.ok (y, f') →
      f' = (input, nodeCount, nameCount) ∧ P y.2.2 := by
    intro x y f' hc
    unfold snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
      snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32.call_mut at hc
    dsimp only at hc
    obtain ⟨sc, hsc, hc1⟩ := bind_eq_ok hc
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsc; cases Result.ok_injective hsc
    obtain ⟨node, hnode, hc2⟩ := bind_eq_ok hc1
    obtain ⟨okKey, hkey, hc3⟩ := bind_eq_ok hc2
    obtain ⟨key, hexp, hc4⟩ := bind_eq_ok hc3
    have hokSome : okKey = some key := option_expect_some hexp
    rw [hokSome] at hkey
    obtain ⟨fp, _, hc5⟩ := bind_eq_ok hc4
    obtain ⟨hy, hf'⟩ := Prod.mk.inj (Result.ok_injective hc5)
    subst hy; subst hf'
    exact ⟨rfl, unpack_uncached_lt_len hok.termStoreWF.packed hnode, node, key, hnode, hkey⟩
  have hentriesP : ∀ e ∈ entries.val, P e.2.2 :=
    collect_map_all (P := fun e => P e.2.2) hcl hmF hcoll
  have hperm : s3.val.Perm entries.val := by
    have hord := lawfulRustOrd_tuple4_f lawfulRustOrd_u32_f lawfulRustOrd_u32_f
      lawfulRustOrd_u64_f (lawfulRustOrd_reverse_f lawfulRustOrd_u32_f)
    have hkeyFn : ∀ x : U32 × U64 × U32,
        (snapshot.encode.write_hints_fresh.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0TupleU32U64U32TupleU32U32U64ReverseU32 wi si).call_mut () x =
          Result.ok ((x.1, UScalar.cast .U32 x.2.1, x.2.1, x.2.2), ()) := fun ⟨_, _, _⟩ => by
      simp [snapshot.encode.write_hints_fresh.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0TupleU32U64U32TupleU32U32U64ReverseU32.call_mut, lift]
    have hsp := (hsort _ _ _ _ () s2 s3 hord hkeyFn hsortCall).1
    rw [hs2Val.1] at hsp; exact hsp
  have hsortedP : ∀ e ∈ (derefBack s3).val, P e.2.2 := by
    rw [hs2Val.2]; intro e he; exact hentriesP e (hperm.subset he)
  have hbufNil : (alloc.vec.Vec.with_capacity U32 snapshot.encode.write_hints_fresh.HINT_CHUNK).val = [] := rfl
  have hmain := write_hints_fresh_loop1_spec wi si abs hs P totalKeys (derefBack s3) hsortedP
    (derefBack s3).val.length { slice := (derefBack s3).slice, i := 0 } x0 x1
    (alloc.vec.Vec.with_capacity U32 snapshot.encode.write_hints_fresh.HINT_CHUNK)
    (by simp [alloc.vec.Vec.val]) (Nat.zero_le _) (by simp) (by simp [hbufNil])
    (fun j hj => by simp [hbufNil] at hj) hcall13
  intro d0 c0 hx0
  obtain ⟨d1, c1, hintWs, tableWs, hx1, hd01, hother, hsecH, hsecT, hlenH, hlenT, h0T, hendT, hmonoT, hPH⟩ :=
    hmain d0 c0 hx0
  rw [hbufNil, List.nil_append] at hsecH
  have h0val : (0#u32 : U32).val = 0 := U32.ofNatCore_val_eq _
  refine ⟨d1, c1, hintWs, tableWs, hx1, hd01, hother, hsecH, hsecT, by omega, hlenT,
    fun b dir V hcntP hcntN hcntH hcntHT huH huHT hterms hkeysSize => ?_⟩
  have hVnodesSize : V.nodes.size = nodeCount.val := by
    have hlen := congrArg List.length hterms
    simp only [List.length_map, termList, List.length_range, Array.length_toList] at hlen
    omega
  have htotEq : hintKeys (dir.countOf PACKED_NODES) (dir.countOf NAMES) = totalKeys.val := by
    rw [hcntP, hcntN, htotVal]
  have hids : ∃ ids, hintIds b dir = some ids ∧
      ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome := by
    let oddIds : List Nat := (List.range (hintWs.length / 2)).map fun j => (hintWs[2 * j + 1]?.getD 0#u32).val
    have hmapM : ∀ m (hm : m ≤ hintWs.length / 2),
        (List.range m).mapM (fun j => u32At b dir HINTS (2 * j + 1)) =
          some ((List.range m).map fun j => (hintWs[2 * j + 1]?.getD 0#u32).val) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.mapM_append, ih (by omega), List.map_append]
        have hmLt : 2 * m + 1 < hintWs.length := by omega
        rw [List.mapM_cons, List.mapM_nil, huH (2 * m + 1) hmLt]
        simp [Option.bind_eq_bind, List.getElem?_eq_getElem hmLt]
    refine ⟨oddIds, by unfold hintIds; rw [hcntH]; exact hmapM _ (Nat.le_refl _), fun id hid => ?_⟩
    obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hid
    have hj : 2 * j + 1 < hintWs.length := by have := List.mem_range.mp hjR; omega
    simp only [List.getElem?_eq_getElem hj, Option.getD_some]
    obtain ⟨hidLt, node, k, hunp, hkey⟩ := hPH j hj
    have hidLtV : (hintWs[2 * j + 1]'hj).val < V.nodes.size := by omega
    have htermAt : (termCell input.t.scope (hintWs[2 * j + 1]'hj).val).bind nodeView =
        some (V.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtV) := by
      have hget := congrArg (fun l => l[(hintWs[2 * j + 1]'hj).val]?) hterms
      simp only [List.getElem?_map, termList, List.getElem?_range hidLt,
        Option.map_some, List.getElem?_eq_getElem (show (hintWs[2 * j + 1]'hj).val < V.nodes.toList.length by simpa using hidLtV)] at hget
      simpa using hget
    obtain ⟨nd, hnd, hnv2⟩ := Option.bind_eq_some_iff.mp htermAt
    obtain ⟨nv1, hnv1, hhk1⟩ := hintKey_of_hint_index_key hkey
    have hEqHK := unpack_uncached_hintKey_eq (nodes := nodeCount.val) (names := nameCount.val)
      hok.packedUncached hidLt hunp hnd nv1 _ hnv1 hnv2
    refine ⟨V.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtV, Array.getElem?_eq_getElem hidLtV, ?_⟩
    rw [hVnodesSize, hkeysSize, ← hEqHK]; exact hhk1
  have hendVal : (tableWs[totalKeys.val]'(by omega)).val = hintWs.length / 2 := by
    have := hendT (by omega); omega
  refine ⟨⟨by rw [hcntHT, hlenT, htotEq],
    by have h0 := huHT 0 (by omega); rw [h0T (by omega)] at h0; simpa [h0val] using h0,
    by rw [htotEq, hcntH]; have he := huHT totalKeys.val (by omega); rwa [hendVal] at he,
    fun k hk => ?_, hids⟩, hids⟩
  have hkT : k + 1 < tableWs.length := by omega
  refine ⟨(tableWs[k]'(by omega)).val, (tableWs[k + 1]'hkT).val,
    huHT k (by omega), huHT (k + 1) hkT, hmonoT k hkT, ?_⟩
  have hleEnd : ∀ d (hd : k + 1 + d < tableWs.length),
      (tableWs[k + 1]'hkT).val ≤ (tableWs[k + 1 + d]'hd).val := by
    intro d; induction d with
    | zero => intro _; exact Nat.le_refl _
    | succ d ih =>
      intro hd
      exact Nat.le_trans (ih (by omega)) (hmonoT (k + 1 + d) hd)
  have hlast := hleEnd (totalKeys.val - (k + 1)) (by omega)
  have hidxEq : k + 1 + (totalKeys.val - (k + 1)) = totalKeys.val := by omega
  simp only [hidxEq, hendVal] at hlast
  omega

end hints_fresh

end HintsFreshProof

theorem writeHintsFreshSpec : WriteHintsFreshSpec :=
  HintsFreshProof.writeHintsFreshSpec

/-- Complete fresh-branch writer decoding theorem assembled from all 11 proved section specs. -/
theorem freshWriterDecodes_proved : FreshWriterDecodes :=
  fresh_writer_decodes_of_sections
    writePackedNodesFreshSpec writeExtraFreshSpec writeLevelArgsFreshSpec
    writeWideMasksFreshSpec writeNatsFreshSpec writeStrsFreshSpec
    packedDecodeRoundTripSpec writeLevelsFreshSpec writeNamesFreshSpec
    storageTableSpec writeHintsFreshSpec

end Layered.Check
