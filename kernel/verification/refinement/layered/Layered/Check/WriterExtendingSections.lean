import Layered.Check.WriterFreshSections
import Layered.Check.WriterBootstrap
import Layered.Terms.Hints

/-!
# Extending-Branch Section Decomposition (`WriterDecodes`)

Decomposes `ExtendingWriterDecodes` (`Layered.Check.WriterDecodes`) into per-section writer specs for
`encode` over an input that extends a loaded flat image `baseImg`. Every term, level and name
section is the base image's section bytes followed by records for the arena suffix past the base's
record count (`BaseSectionAppended`). `LEVEL_TABLE`, `NAME_TABLE` and `DISPLAY_TABLE` restart from the
base tables (`HashesFromBaseTableSpec`). `DECLS` merges the base records that the input neither
overrides nor removes with the input's local declarations, in ascending name order (`WriteDeclsExtendingSpec`,
over `IsOverriddenOrRemovedSpec` and `SortedLocalEntriesSpec`). `HINTS`/`HINT_TABLE` merge each key's base
bucket with the input's own hints (`WriteHintsExtendingSpec`). `WORDS` and `BYTES` are the base's
pools followed by the pools the suffix records extend (`BasePoolsPrefix`).

`base_image_reads` ties the base image's accessors to the backing `ExtendingBaseWitness` loaded
it from, so the base sections decode to the witness's `baseV`, which agrees with the input's
arena prefixes.
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Refinement.Models

/-! ### 1. The base image and its backing -/

private theorem flatDecode_aligned {α : Type} {width : Usize} {word : Array U8 width → α}
    {bs : List U8} {ws : Slice α} (h : KernelModel.FlatCast.decode word bs = some ws) :
    bs.length % width.val = 0 := by
  unfold KernelModel.FlatCast.decode at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, ne_eq, Decidable.not_not] at hc
    exact hc.2

/-- The accessors of a loaded image return (`u32s` on word-aligned sections), and read the sections of
the backing it was loaded from. -/
theorem base_image_reads {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20) :
    (∃ sb, flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb ∧
      sectionBytes (bytesOf all) d sec.val = some (bytesN sb.val)) ∧
    (∃ n, flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok n ∧ n.val = d.countOf sec.val) ∧
    (widths.getD (sec.val - 1) 0 % 4 = 0 → ∃ ws, flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) ∧
    (∀ ws, flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws →
      ∀ j (hj : j < ws.val.length), u32At (bytesOf all) d sec.val j = some (ws.val[j]'hj).val) ∧
    (∀ ws, flat.Image.u64s (alloc.sync.Arc.deref img) sec = Result.ok ws →
      ∀ j (hj : j < ws.val.length), u64At (bytesOf all) d sec.val j = some (ws.val[j]'hj).val) := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hderef : alloc.sync.Arc.deref img = img := rfl
  simp only [hderef]
  have h17 : sec.val ≤ sectionCount := h20
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  have hlohi : d.lo sec.val ≤ d.hi sec.val := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hhi : (d.rangeOf sec.val).2 = d.hi sec.val := rfl
  have hlo : (d.rangeOf sec.val).1 = d.lo sec.val := rfl
  rw [hhi] at hle
  obtain ⟨sb, hsb, hsbv⟩ := spec_eq_ok (section_bytes_spec mapped all hobs hd himg sec h1 h17)
  rw [hlo, hhi] at hsbv
  have hsbl : sb.val.length = d.hi sec.val - d.lo sec.val := by rw [hsbv]; simp [List.slice]; omega
  refine ⟨⟨sb, hsb, ?_⟩, spec_eq_ok (records_spec mapped all hobs hd himg sec h1 h17), ?_, ?_, ?_⟩
  · unfold sectionBytes
    rw [bytesAt_bytesOf, ite_eq_left (by omega), hsbv, Nat.add_sub_cancel' hlohi]
    rfl
  · intro hw
    obtain ⟨ws, hws, -⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg sec h1 h17 (section_aligned d _ hw))
    exact ⟨ws, hws⟩
  · intro ws hws j hj
    have hws' := hws
    rw [u32s_eq, hsb, Std.bind_ok] at hws'
    simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32] at hws'
    have hal : sb.val.length % (4#usize : Usize).val = 0 := by
      split at hws'
      · rename_i xs hx; exact flatDecode_aligned hx
      · simp at hws'
    have h4 : (4#usize : Usize).val = 4 := Usize.ofNatCore_val_eq _
    rw [h4, hsbl] at hal
    obtain ⟨ws', hws'', -, hv⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg sec h1 h17 hal)
    have hww : ws' = ws := Result.ok_injective (hws''.symm.trans hws)
    subst hww
    rw [hv j hj, getElem!_pos ws'.val j hj]
  · intro ws hws j hj
    have hws' := hws
    rw [u64s_eq, hsb, Std.bind_ok] at hws'
    simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU64] at hws'
    have hal : sb.val.length % (8#usize : Usize).val = 0 := by
      split at hws'
      · rename_i xs hx; exact flatDecode_aligned hx
      · simp at hws'
    have h8 : (8#usize : Usize).val = 8 := Usize.ofNatCore_val_eq _
    rw [h8, hsbl] at hal
    obtain ⟨ws', hws'', -, hv⟩ := spec_eq_ok (u64s_spec mapped all hobs hd himg sec h1 h17 hal)
    have hww : ws' = ws := Result.ok_injective (hws''.symm.trans hws)
    subst hww
    rw [hv j hj, getElem!_pos ws'.val j hj]

/-- Section `sec` of the writer moved from `(d0, c0)` to `(d1, c1)` by appending the base image's bytes
of `sec` and then `suffix`, leaving every other section alone; `n` is the base's record count. -/
def BaseSectionAppended (img : alloc.sync.Arc flat.Image) (sec : Usize) (n : Nat)
    (d0 : List (List U8)) (c0 : List U8) (d1 : List (List U8)) (c1 : List U8) (suffix : List U8) : Prop :=
  ∃ sb rn, flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb ∧
    flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok rn ∧ rn.val = n ∧
    d0.length ≤ d1.length ∧
    (∀ j, j ≠ sec.val - 1 → secView d1 c1 j = secView d0 c0 j) ∧
    secView d1 c1 (sec.val - 1) = secView d0 c0 (sec.val - 1) ++ sb.val ++ suffix

/-- An image's `WORDS` and `BYTES` pools start with the base image's. -/
def BasePoolsPrefix (img : alloc.sync.Arc flat.Image) (Wd : List Nat) (Bd : List UInt8) : Prop :=
  ∃ ws bs, flat.Image.u32s (alloc.sync.Arc.deref img) flat.WORDS = Result.ok ws ∧
    flat.Image.section_bytes (alloc.sync.Arc.deref img) flat.BYTES = Result.ok bs ∧
    wordsN ws.val <+: Wd ∧ bytesN bs.val <+: Bd

/-! ### 2. Extending-branch section writer specs (mechanical for the prover) -/

/-- Extending `write_packed_nodes`: copies the base's `PACKED_NODES`, appends 4 words per suffix node,
and returns the base's canonical `FREE_NAMES` pairs and all its `FREE_BOUNDS` pairs followed by the
suffix's, in increasing node-id order. -/
def WritePackedNodesExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (fnames fbounds : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_packed_nodes wi si x0 input (some baseImg) = Result.ok (.Ok (fnames, fbounds), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (packedWords : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.PACKED_NODES n d0 c0 d1 c1 (leBytes32 packedWords) ∧
        n ≤ arenaLen input.t.scope.packed ∧
        packedWords.length = 4 * (arenaLen input.t.scope.packed - n) ∧
        (∀ i (p : scope_backend.PackedNode), n ≤ i → i < arenaLen input.t.scope.packed →
          arenaCell input.t.scope.packed i = some p →
          ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw ∧
            (packedWords.drop (4 * (i - n))).take 4 = rw.val) ∧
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
          ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode) (e f : U32),
            e.val = i →
            arenaCell input.t.scope.packed i = some p →
            ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
            scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
            (i, f.val) ∈ fbPairs)


/-- Extending `write_extra`: copies the base's `EXTRA` and appends 2 words per suffix entry. -/
def WriteExtraExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_extra wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.EXTRA n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.extra ∧
        ws.length = 2 * (arenaLen input.t.scope.extra - n) ∧
        ∀ i (pair : Array U32 2#usize), n ≤ i → i < arenaLen input.t.scope.extra →
          arenaCell input.t.scope.extra i = some pair →
          (ws.drop (2 * (i - n))).take 2 = pair.val


theorem writeExtraExtendingSpec : WriteExtraExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_extra at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.extra :=
      arena_len_of_bounded (Nat.le_trans hok.extraBound u32_max_le_usize_max) hn
    have hrnVal : rn.val = hb.baseDir.countOf flat.EXTRA.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_EXTRA_val]; decide) (by rw [sec_EXTRA_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.EXTRA.val = EXTRA from sec_EXTRA_val]; exact hb.extraLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_extra_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl x2 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hcell⟩ := hspec dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun i pair hge hi hc => hcell i pair hge (hnVal ▸ hi) hc⟩
      · rw [hother1 j (by rw [← show flat.EXTRA.val = EXTRA from sec_EXTRA_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.EXTRA.val = EXTRA from sec_EXTRA_val, hsec1, ← show flat.EXTRA.val = EXTRA from sec_EXTRA_val, hsec0, ite_eq_left rfl]
/-- Extending `write_level_args`: copies the base's `LEVEL_ARGS` and appends 1 word per suffix entry. -/
def WriteLevelArgsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_level_args wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.LEVEL_ARGS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.level_args ∧
        ws.length = arenaLen input.t.scope.level_args - n ∧
        ∀ i (hi : i - n < ws.length) (w : U32), n ≤ i →
          arenaCell input.t.scope.level_args i = some w →
          ws[i - n]'hi = w


theorem writeLevelArgsExtendingSpec : WriteLevelArgsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_level_args at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.level_args :=
      arena_len_of_bounded (Nat.le_trans (by have := hok.levelArgsBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max) hn
    have hrnVal : rn.val = hb.baseDir.countOf flat.LEVEL_ARGS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_LEVEL_ARGS_val]; decide) (by rw [sec_LEVEL_ARGS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val]; exact hb.levelArgsLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_level_args_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl x2 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hcell⟩ := hspec dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun i hi w hge hc => hcell i hi w hge hc⟩
      · rw [hother1 j (by rw [← show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val, hsec1, ← show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val, hsec0, ite_eq_left rfl]
/-- Extending `write_wide_masks`: copies the base's `WIDE_MASKS` and appends 1 `u64` per suffix entry. -/
def WriteWideMasksExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_wide_masks wi si x0 input (some baseImg) = Result.ok (.Ok (), x1) →
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U64),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.WIDE_MASKS n d0 c0 d1 c1 (leBytes64 ws) ∧
        n ≤ arenaLen input.t.scope.wide_masks ∧
        ws.length = arenaLen input.t.scope.wide_masks - n ∧
        ∀ i (hi : i - n < ws.length) (w : U64), n ≤ i →
          arenaCell input.t.scope.wide_masks i = some w →
          ws[i - n]'hi = w


theorem writeWideMasksExtendingSpec : WriteWideMasksExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_wide_masks at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.wide_masks :=
      arena_len_of_bounded (Nat.le_trans (by have := hok.wideMasksBound; simp only [U32.max, UScalarTy.numBits, U32.numBits]; omega) u32_max_le_usize_max) hn
    have hrnVal : rn.val = hb.baseDir.countOf flat.WIDE_MASKS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_WIDE_MASKS_val]; decide) (by rw [sec_WIDE_MASKS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val]; exact hb.wideMasksLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_wide_masks_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid s1 hnVal hle hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk hspec
    | inl x2 =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hcell⟩ := hspec dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun i hi w hge hc => hcell i hi w hge hc⟩
      · rw [hother1 j (by rw [← show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val, hsec1, ← show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val, hsec0, ite_eq_left rfl]
/-- Extending `write_nats`: copies the base's `NATS` and appends 3 words per suffix entry, whose byte
ranges the extended `pool` (based past the base's `BYTES`) holds. -/
def WriteNatsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_nats wi si x0 input (some baseImg) p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.NATS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.nats ∧
        ws.length = 3 * (arenaLen input.t.scope.nats - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NATS = arenaLen input.t.scope.nats →
          (∀ i, n ≤ i → i < arenaLen input.t.scope.nats →
            record b dir NATS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (nv : alloc.sync.Arc _root_.num_bigint.biguint.BigUint), n ≤ i → i < arenaLen input.t.scope.nats →
            arenaCell input.t.scope.nats i = some nv →
            decodeNat b dir i = some nv.val


theorem writeNatsExtendingSpec : WriteNatsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 hs hok ⟨hb⟩ hcall
  unfold snapshot.encode.write_nats at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.nats :=
      arena_len_of_bounded (Nat.le_trans hok.natsBound u32_max_le_usize_max) hn
    have hrnVal : rn.val = hb.baseDir.countOf flat.NATS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_NATS_val]; decide) (by rw [sec_NATS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.NATS.val = NATS from sec_NATS_val]; exact hb.natsLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_nats_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid p0 s1 hnVal hle hloop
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
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun b dir Wd Bd hpr hpin _ hrecs i nv hge hi hc =>
          hdec b dir Wd Bd hpr hpin (fun j hj1 hj2 => hrecs j hj1 (hnVal ▸ hj2))
            i nv hge (hnVal ▸ hi) hc⟩
      · rw [hother1 j (by rw [← show flat.NATS.val = NATS from sec_NATS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.NATS.val = NATS from sec_NATS_val, hsec1, ← show flat.NATS.val = NATS from sec_NATS_val, hsec0, ite_eq_left rfl]
/-- Extending `write_strs`: as `WriteNatsExtendingSpec` for `STRS`. -/
def WriteStrsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_strs wi si x0 input (some baseImg) p0 = Result.ok (.Ok (), x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.STRS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.scope.strs ∧
        ws.length = 3 * (arenaLen input.t.scope.strs - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf STRS = arenaLen input.t.scope.strs →
          (∀ i, n ≤ i → i < arenaLen input.t.scope.strs →
            record b dir STRS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (s : alloc.sync.Arc String), n ≤ i → i < arenaLen input.t.scope.strs →
            arenaCell input.t.scope.strs i = some s →
            decodeStr b dir i = some s


theorem writeStrsExtendingSpec : WriteStrsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 hs hok ⟨hb⟩ hcall
  unfold snapshot.encode.write_strs at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    cases Result.ok_injective hcall
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.strs :=
      arena_len_of_bounded (Nat.le_trans hok.strsBound u32_max_le_usize_max) hn
    have hrnVal : rn.val = hb.baseDir.countOf flat.STRS.val := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_STRS_val]; decide) (by rw [sec_STRS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval; exact hval
    have hle : rn.val ≤ n.val := by rw [hrnVal, hnVal, show flat.STRS.val = STRS from sec_STRS_val]; exact hb.strsLe
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_strs_loop_spec wi si abs input hs hok ⟨rn, n⟩ xmid p0 s1 hnVal hle hloop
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
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
        by rw [← hnVal]; exact hle, by rw [hwl, hnVal],
        fun b dir Wd Bd hpr hpin _ hrecs i sv hge hi hc =>
          hdec b dir Wd Bd hpr hpin (fun j hj1 hj2 => hrecs j hj1 (hnVal ▸ hj2))
            i sv hge (hnVal ▸ hi) hc⟩
      · rw [hother1 j (by rw [← show flat.STRS.val = STRS from sec_STRS_val]; exact hj), hsec0 j, ite_eq_right hj]
      · rw [show flat.STRS.val = STRS from sec_STRS_val, hsec1, ← show flat.STRS.val = STRS from sec_STRS_val, hsec0, ite_eq_left rfl]
/-- `hashes_from_base_table`: from a base table whose nonzero slots name ids of `H` under their
hashes (the slot clause of `BaseHashTableOK`), a returning call recovers `H` in its first `|H|` slots
of a vector of length `totalLen`; its own assertions give each id once and every id. -/
def HashesFromBaseTableSpec : Prop :=
  ∀ (old : Slice U64) (baseLen totalLen : Usize) (hs : alloc.vec.Vec U32) (H : List Nat),
    (∀ s (hsl : s < old.val.length), (old.val[s]'hsl).val ≠ 0 →
      0 < (old.val[s]'hsl).val % 2 ^ 32 ∧
      ∃ hlt : (old.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
        (old.val[s]'hsl).val / 2 ^ 32 = H[(old.val[s]'hsl).val % 2 ^ 32 - 1]'hlt) →
    H.length = baseLen.val →
    baseLen.val ≤ totalLen.val →
    snapshot.encode.hashes_from_base_table old baseLen totalLen = Result.ok hs →
    hs.val.length = totalLen.val ∧
    ∀ i (hH : i < H.length) (h : i < hs.val.length), (hs.val[i]'h).val = H[i]'hH

/-- Extending `write_levels`: copies the base's `LEVELS`, appends 3 words per suffix level, and returns
`level_hashes` matching `levelHash ∘ levelView` on every level. -/
def WriteLevelsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (lh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    snapshot.encode.write_levels wi si x0 input (some baseImg) = Result.ok (.Ok lh, x1) →
    lh.val.length = arenaLen input.t.u.levels ∧
    (∀ i (hi : i < lh.val.length) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u →
      (lh.val[i]'hi).val = levelHash (levelView u)) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.LEVELS n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ arenaLen input.t.u.levels ∧
        ws.length = 3 * (arenaLen input.t.u.levels - n) ∧
        ∀ (b : ByteArray) (dir : Directory),
          dir.countOf LEVELS = arenaLen input.t.u.levels →
          (∀ i, n ≤ i → i < arenaLen input.t.u.levels →
            record b dir LEVELS 3 i = some (wordsN ((ws.drop (3 * (i - n))).take 3))) →
          ∀ i (u : level_ast.Univ), n ≤ i → i < arenaLen input.t.u.levels →
            arenaCell input.t.u.levels i = some u →
            decodeLevel b dir i = some (levelView u)


private def bitSet (bits : alloc.vec.Vec U64) (id : Nat) : Prop :=
  ∃ h : id / 64 < bits.val.length, (bits.val[id / 64]'h).val.testBit (id % 64) = true

private theorem not_mem_erase_of_nodup {a : Nat} : ∀ {l : List Nat}, l.Nodup → a ∉ l.erase a
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    unfold List.erase
    by_cases h : x == a
    · have hxa : x = a := of_decide_eq_true h
      subst hxa; simp [hnd.1]
    · simp only [h, List.mem_cons, not_or]
      exact ⟨fun hax => h (decide_eq_true hax.symm), not_mem_erase_of_nodup hnd.2⟩

private theorem nodup_length_le_range :
    ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, a :: _, _, hsub => absurd (hsub a (List.mem_cons_self ..)) (by omega)
  | n + 1, l, hnd, hsub => by
    by_cases hmem : n ∈ l
    · have heraseNd : (l.erase n).Nodup := hnd.erase n
      have heraseSub : ∀ x ∈ l.erase n, x < n := by
        intro x hx
        have hxL : x ∈ l := List.mem_of_mem_erase hx
        have hlt := hsub x hxL
        have hne : x ≠ n := fun hEq => not_mem_erase_of_nodup hnd (hEq ▸ hx)
        omega
      have ih := nodup_length_le_range n (l.erase n) heraseNd heraseSub
      have hlen := List.length_erase_of_mem hmem
      omega
    · have hsub' : ∀ x ∈ l, x < n := by
        intro x hx
        have hlt := hsub x hx
        have hne : x ≠ n := fun hEq => hmem (hEq ▸ hx)
        omega
      exact Nat.le_succ_of_le (nodup_length_le_range n l hnd hsub')

private theorem u64At_lt_countOf {b : ByteArray} {d : Directory} {sec i v : Nat}
    (hw : widths.getD (sec - 1) 0 = 8) (h : u64At b d sec i = some v) :
    i < d.countOf sec := by
  unfold u64At wordAt at h
  split at h
  · rename_i hle
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, hw] at hle
    omega
  · cases h

private theorem u64_and_val (a b : U64) : (a &&& b).val = a.val &&& b.val :=
  BitVec.toNat_and a.bv b.bv

private theorem u64_or_val (a b : U64) : (a ||| b).val = a.val ||| b.val :=
  BitVec.toNat_or a.bv b.bv

private theorem usize_and_val (a b : Usize) : (a &&& b).val = a.val &&& b.val :=
  BitVec.toNat_and a.bv b.bv

private theorem hashes_from_base_table_loop_spec (baseLen totalLen : Usize) (H : List Nat)
    (hHlen : H.length = baseLen.val) (hle : baseLen.val ≤ totalLen.val) :
    ∀ (iter : core.slice.iter.Iter U64)
      (hs0 : alloc.vec.Vec U32) (bits0 : alloc.vec.Vec U64) (seen0 : Usize)
      (hs1 : alloc.vec.Vec U32) (seen1 : Usize) (seenL : List Nat),
      (∀ s (hsl : s < iter.slice.val.length), iter.i ≤ s → (iter.slice.val[s]'hsl).val ≠ 0 →
        0 < (iter.slice.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (iter.slice.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
          (iter.slice.val[s]'hsl).val / 2 ^ 32 = H[(iter.slice.val[s]'hsl).val % 2 ^ 32 - 1]'hlt) →
      hs0.val.length = totalLen.val →
      (∀ id, id < baseLen.val → id / 64 < bits0.val.length) →
      seenL.Nodup →
      (∀ id ∈ seenL, id < baseLen.val) →
      seenL.length = seen0.val →
      (∀ id, id < baseLen.val → (id ∈ seenL ↔ bitSet bits0 id)) →
      (∀ id ∈ seenL, ∀ (h1 : id < hs0.val.length) (h2 : id < H.length), (hs0.val[id]'h1).val = H[id]'h2) →
      snapshot.encode.hashes_from_base_table_loop iter baseLen hs0 bits0 seen0 = Result.ok (hs1, seen1) →
      hs1.val.length = totalLen.val ∧
      ∃ seenL' : List Nat,
        seenL'.Nodup ∧
        (∀ id ∈ seenL', id < baseLen.val) ∧
        seenL'.length = seen1.val ∧
        ∀ id ∈ seenL', ∀ (h1 : id < hs1.val.length) (h2 : id < H.length), (hs1.val[id]'h1).val = H[id]'h2 := by
  partial_induct snapshot.encode.hashes_from_base_table_loop
  intro loop ih iter hs0 bits0 seen0 hs1 seen1 seenL hOld hhs0 hbitsLen hnd hmemLt hseenLen hbitsIff hhsVal hcall
  dsimp only at hcall
  obtain ⟨⟨o, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hOld1 : ∀ s (hsl : s < iter.slice.val.length), iter.i + 1 ≤ s → (iter.slice.val[s]'hsl).val ≠ 0 →
        0 < (iter.slice.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (iter.slice.val[s]'hsl).val % 2 ^ 32 - 1 < H.length,
          (iter.slice.val[s]'hsl).val / 2 ^ 32 = H[(iter.slice.val[s]'hsl).val % 2 ^ 32 - 1]'hlt :=
      fun s hsl hs => hOld s hsl (by omega)
    change (if _ then _ else _) = _ at hcall
    set entry := iter.slice.val[iter.i]'hlt'
    have hentryEq : entry = iter.slice.val[iter.i]'hlt' := rfl
    split at hcall
    · rename_i hne
      have heNe : entry.val ≠ 0 := by
        intro hz
        have h0 : entry = 0#u64 := UScalar.eq_of_val_eq hz
        change (entry != 0#u64) = true at hne
        rw [h0] at hne
        exact absurd hne (by decide)
      obtain ⟨hmodPos, hltH, hdivEq⟩ := hOld iter.i hlt' (Nat.le_refl _) (by rwa [← hentryEq])
      simp only [← hentryEq] at hmodPos hltH hdivEq
      simp only [lift, Std.bind_ok] at hcall
      obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
      have hi1Val : i1.val = entry.val % 2 ^ 32 - 1 := by
        have hcast : (UScalar.cast .U32 entry).val = entry.val % 2 ^ 32 := by
          rw [UScalar.cast_val_eq]; rfl
        have hsp := core.num.checked_sub_UScalar_bv_spec (UScalar.cast .U32 entry) 1#u32
        change core.option.Option.expect (U32.checked_sub (UScalar.cast .U32 entry) 1#u32)
          (toStr "invalid base table slot") = Result.ok i1 at hi1
        cases ho : U32.checked_sub (UScalar.cast .U32 entry) 1#u32 with
        | none => rw [ho] at hi1; simp [core.option.Option.expect] at hi1
        | some v =>
          rw [ho] at hi1
          have ho' : core.num.checked_sub_UScalar (UScalar.cast .U32 entry) 1#u32 = some v := ho
          rw [ho'] at hsp
          simp only [core.option.Option.expect] at hi1
          cases Result.ok_injective hi1
          have h1 : (1#u32 : U32).val = 1 := U32.ofNatCore_val_eq _
          omega
      have hidVal : (UScalar.cast .Usize i1).val = entry.val % 2 ^ 32 - 1 := by
        rw [UScalar.cast_val_eq, hi1Val]
        have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
          rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
        have : i1.val < 2 ^ 32 := i1.bv.isLt
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨_, hltB, hcall⟩ := bind_eq_ok hcall
      have hidLt : (UScalar.cast .Usize i1).val < baseLen.val := by
        unfold massert at hltB
        split at hltB
        · rename_i hc; simpa [UScalar.lt_equiv] using hc
        · exact (fail_not_ok hltB).elim
      set id := UScalar.cast .Usize i1
      have hshr6 : (UScalar.wrapping_shr_IScalar id 6#i32).val = id.val / 64 := by
        change (id.bv >>> (6 % UScalarTy.Usize.numBits)).toNat = _
        have h6 : 6 % UScalarTy.Usize.numBits = 6 := by
          rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
        rw [h6, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hmod64 : (id &&& 63#usize).val = id.val % 64 := by
        rw [usize_and_val]
        have h63 : (63#usize : Usize).val = 2 ^ 6 - 1 := by scalar_tac
        rw [h63, Nat.and_two_pow_sub_one_eq_mod]
      have hmaskVal : (UScalar.wrapping_shl_UScalar 1#u64 (id &&& 63#usize)).val = 2 ^ (id.val % 64) := by
        change ((1#u64 : U64).bv <<< ((id &&& 63#usize).val % 64)).toNat = _
        rw [hmod64, Nat.mod_mod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).bv.toNat = 1 := by decide
        have hlt64 : 2 ^ (id.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
        rw [h1, Nat.one_mul]
        change (2 ^ (id.val % 64)) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt hlt64
      obtain ⟨word0, hword0, hcall⟩ := bind_eq_ok hcall
      have hword0Eq : word0 = bits0.val[id.val / 64]'(hbitsLen id.val hidLt) := by
        rw [alloc.vec.Vec.index_slice_index] at hword0
        unfold alloc.vec.Vec.index_usize at hword0
        have hltW : (UScalar.wrapping_shr_IScalar id 6#i32).val < bits0.val.length := by
          rw [hshr6]; exact hbitsLen id.val hidLt
        have hok := Result.ok_injective (by simpa [Slice.index_usize, hltW] using hword0)
        simpa [hshr6] using hok.symm
      obtain ⟨_, hnotSeen, hcall⟩ := bind_eq_ok hcall
      have hbitZero : (bits0.val[id.val / 64]'(hbitsLen id.val hidLt)).val.testBit (id.val % 64) = false := by
        unfold massert at hnotSeen
        split at hnotSeen
        · rename_i hz
          have hzw : (word0 &&& UScalar.wrapping_shl_UScalar 1#u64 (id &&& 63#usize)).val = 0 := by
            rw [hz]; rfl
          have ht := congrArg (fun x => x.testBit (id.val % 64)) hzw
          rw [u64_and_val, Nat.testBit_and, hmaskVal, Nat.testBit_two_pow_self, Bool.and_true, hword0Eq, Nat.zero_testBit] at ht
          exact ht
        · exact (fail_not_ok hnotSeen).elim
      have hidNotMem : id.val ∉ seenL := by
        intro hmem
        obtain ⟨_, ht⟩ := (hbitsIff id.val hidLt).mp hmem
        rw [hbitZero] at ht; cases ht
      obtain ⟨⟨word1, backB⟩, himutB, hcall⟩ := bind_eq_ok hcall
      have hword1Eq : word1 = bits0.val[id.val / 64]'(hbitsLen id.val hidLt) := by
        rw [alloc.vec.Vec.index_mut_slice_index] at himutB
        unfold alloc.vec.Vec.index_mut_usize at himutB
        obtain ⟨x, hx, himutB⟩ := bind_eq_ok himutB
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective himutB)
        unfold alloc.vec.Vec.index_usize at hx
        have hltW : (UScalar.wrapping_shr_IScalar id 6#i32).val < bits0.val.length := by
          rw [hshr6]; exact hbitsLen id.val hidLt
        have hok := Result.ok_injective (by simpa [Slice.index_usize, hltW] using hx)
        simpa [hshr6] using hok.symm
      have hbackB : ∀ v, (backB v).val = bits0.val.set (id.val / 64) v := by
        intro v
        rw [alloc.vec.Vec.index_mut_slice_index] at himutB
        unfold alloc.vec.Vec.index_mut_usize at himutB
        obtain ⟨_, _, himutB⟩ := bind_eq_ok himutB
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective himutB)
        simp [hshr6]
      obtain ⟨⟨_, backH⟩, himutH, hcall⟩ := bind_eq_ok hcall
      have hbackH : ∀ v, (backH v).val = hs0.val.set id.val v := by
        intro v
        rw [alloc.vec.Vec.index_mut_slice_index] at himutH
        unfold alloc.vec.Vec.index_mut_usize at himutH
        obtain ⟨_, _, himutH⟩ := bind_eq_ok himutH
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective himutH)
        exact alloc.vec.Vec.set_val_eq hs0 id v
      set hVal := UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32)
      have hhVal : hVal.val = H[id.val]'(by omega) := by
        rw [UScalar.cast_val_eq]
        change (entry.bv >>> (32 % 64)).toNat % 2 ^ 32 = _
        rw [show (32 % 64 : Nat) = 32 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hlt64 : entry.bv.toNat < 2 ^ 64 := entry.bv.isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        simpa [hidVal] using hdivEq
      have hseenLt : seen0.val < baseLen.val := by
        have hle' : (id.val :: seenL).length ≤ baseLen.val :=
          nodup_length_le_range baseLen.val (id.val :: seenL) (List.nodup_cons.mpr ⟨hidNotMem, hnd⟩)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hidLt
              · exact hmemLt x hx)
        simp only [List.length_cons] at hle'
        omega
      have hseen1Val : (Usize.wrapping_add seen0 1#usize).val = seen0.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have h1 : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
        have hlt : baseLen.val < 2 ^ UScalarTy.Usize.numBits := baseLen.bv.isLt
        rw [h1, UScalar.size_def, Nat.mod_eq_of_lt (by omega)]
      refine ih _ _ _ _ hs1 seen1 (id.val :: seenL) hOld1 (by rw [hbackH, List.length_set, hhs0])
        (fun j hj => by rw [hbackB, List.length_set]; exact hbitsLen j hj)
        (List.nodup_cons.mpr ⟨hidNotMem, hnd⟩)
        (fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hidLt
          · exact hmemLt j hj)
        (by rw [List.length_cons, hseenLen, hseen1Val]) ?_ ?_ hcall
      · intro j hj
        constructor
        · intro hmem
          refine ⟨by rw [hbackB, List.length_set]; exact hbitsLen j hj, ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp only [hbackB, List.getElem_set_self, u64_or_val, Nat.testBit_or, hmaskVal,
              Nat.testBit_two_pow_self, Bool.or_true]
          · obtain ⟨_, htj⟩ := (hbitsIff j hj).mp hmem
            by_cases hdiv : j / 64 = id.val / 64
            · simp only [hbackB, hdiv, List.getElem_set_self, u64_or_val, Nat.testBit_or]
              simp only [hword1Eq, ← hdiv, htj, Bool.true_or]
            · simp only [hbackB, List.getElem_set_ne (Ne.symm hdiv)]; exact htj
        · rintro ⟨_, htj⟩
          by_cases hdiv : j / 64 = id.val / 64
          · simp only [hbackB, hdiv, List.getElem_set_self, u64_or_val, Nat.testBit_or,
              hmaskVal, Nat.testBit_two_pow] at htj
            rcases Bool.or_eq_true _ _ |>.mp htj with hOldB | hNewB
            · exact List.mem_cons_of_mem _ ((hbitsIff j hj).mpr ⟨hbitsLen j hj, by
                simpa only [hword1Eq, ← hdiv] using hOldB⟩)
            · have hmodEq : id.val % 64 = j % 64 := of_decide_eq_true hNewB
              have : j = id.val := by omega
              subst this; exact List.mem_cons_self ..
          · simp only [hbackB, List.getElem_set_ne (Ne.symm hdiv)] at htj
            exact List.mem_cons_of_mem _ ((hbitsIff j hj).mpr ⟨hbitsLen j hj, htj⟩)
      · intro j hj h1 h2
        rcases List.mem_cons.mp hj with rfl | hj
        · simp only [hbackH, List.getElem_set_self]
          exact hhVal
        · have hneJ : j ≠ id.val := fun h => hidNotMem (h ▸ hj)
          simp only [hbackH, List.getElem_set_ne (Ne.symm hneJ)]
          exact hhsVal j hj (by rw [hhs0]; omega) h2
    · exact ih _ hs0 bits0 seen0 hs1 seen1 seenL hOld1 hhs0 hbitsLen hnd hmemLt hseenLen hbitsIff hhsVal hcall
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨hhs0, seenL, hnd, hmemLt, hseenLen, hhsVal⟩

theorem hashesFromBaseTableSpec : HashesFromBaseTableSpec := by
  intro old baseLen totalLen hs H hOld hHlen hle hcall
  unfold snapshot.encode.hashes_from_base_table at hcall
  obtain ⟨hs0, hhs0, hcall⟩ := bind_eq_ok hcall
  have hhs0Len : hs0.val.length = totalLen.val := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 totalLen rfl
    rw [hhs0, WP.spec_ok] at hsp; exact hsp.2
  obtain ⟨nWords, hnWords, hcall⟩ := bind_eq_ok hcall
  have hnWordsVal : nWords.val = (baseLen.val + 63) / 64 := by
    unfold core.num.Usize.div_ceil at hnWords
    have h64 : (64#usize : Usize).val = 64 := Usize.ofNatCore_val_eq _
    obtain ⟨q, hq, hnWords⟩ := bind_eq_ok hnWords
    obtain ⟨r, hr, hnWords⟩ := bind_eq_ok hnWords
    have hqVal : q.val = baseLen.val / 64 := by
      have hsp := Usize.div_spec (x := baseLen) (y := 64#usize) (by omega)
      rw [hq, WP.spec_ok] at hsp; rw [h64] at hsp; exact hsp
    have hrVal : r.val = baseLen.val % 64 := by
      have hsp := Usize.rem_spec (x := baseLen) (y := 64#usize) (by omega)
      rw [hr, WP.spec_ok] at hsp; rw [h64] at hsp; exact hsp
    split at hnWords
    · rename_i hr0
      cases Result.ok_injective hnWords
      have hrz : baseLen.val % 64 = 0 := by rw [← hrVal, hr0]; rfl
      omega
    · rename_i hrne
      have hrnz : baseLen.val % 64 ≠ 0 := by
        intro hz; exact hrne (UScalar.eq_of_val_eq (by rw [hrVal, hz]; rfl))
      have h1 : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
      have hmax64 : 64 ≤ Usize.max := by scalar_tac
      have hbaseLe : baseLen.val ≤ Usize.max := by scalar_tac
      have hltM : q.val + 1 ≤ Usize.max := by omega
      have hsp := Usize.add_spec (x := q) (y := 1#usize) (by omega)
      rw [hnWords, WP.spec_ok] at hsp
      omega
  obtain ⟨bits0, hbits0, hcall⟩ := bind_eq_ok hcall
  have hbits0Spec := alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 nWords rfl
  rw [hbits0, WP.spec_ok] at hbits0Spec
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨hs1, seen1⟩, hloop, hcall⟩ := bind_eq_ok hcall
  change (if _ then _ else _) = _ at hcall
  split at hcall
  · rename_i hseenEq
    cases Result.ok_injective hcall
    have hbitsLen : ∀ id, id < baseLen.val → id / 64 < bits0.val.length := by
      intro id hid; rw [hbits0Spec.1, List.length_replicate, hnWordsVal]; omega
    have hbits0Iff : ∀ id, id < baseLen.val → (id ∈ ([] : List Nat) ↔ bitSet bits0 id) := by
      intro id hid
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨h, ht⟩
      simp only [hbits0Spec.1, List.getElem_replicate] at ht
      change (0 : Nat).testBit (id % 64) = true at ht
      simp at ht
    obtain ⟨hhs1Len, seenL, hnd, hmemLt, hseenLen, hhsVal⟩ :=
      hashes_from_base_table_loop_spec baseLen totalLen H hHlen hle _ hs0 bits0 0#usize hs seen1 ([])
        (fun s hsl _ => hOld s hsl) hhs0Len hbitsLen List.nodup_nil (by simp) rfl hbits0Iff (by simp) hloop
    refine ⟨hhs1Len, fun i hH h => ?_⟩
    have hiMem : i ∈ seenL := by
      by_contra hnot
      have hle' : (i :: seenL).length ≤ baseLen.val :=
        nodup_length_le_range baseLen.val (i :: seenL) (List.nodup_cons.mpr ⟨hnot, hnd⟩)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact hmemLt x hx)
      simp only [List.length_cons, hseenLen, hseenEq] at hle'
      omega
    exact hhsVal i hiMem h hH
  · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    exact (fail_not_ok hcall).elim

/-- Extending `write_names`: copies the base's `NAMES`, restores `name_hashes` and `display_hashes`
from the base's `NAME_TABLE` and `DISPLAY_TABLE`, and appends suffix records and hashes. -/
def WriteNamesExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (nh dh : alloc.vec.Vec U32),
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_names wi si x0 input (some baseImg) p0 tn = Result.ok (.Ok (nh, dh), x1, p1) →
    PoolExt p0 p1 ∧
    nh.val.length = tn.val ∧ dh.val.length = tn.val ∧
    (∀ i (hi : i < nh.val.length) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv →
      (nh.val[i]'hi).val = keyHash kv) ∧
    (∀ i (hi : i < dh.val.length) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds →
      (dh.val[i]'hi).val = strHash ds) ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (n : Nat) (ws : List U32),
        WriterAt abs x1 d1 c1 ∧
        BaseSectionAppended baseImg flat.NAMES n d0 c0 d1 c1 (leBytes32 ws) ∧
        n ≤ tn.val ∧
        ws.length = 8 * (tn.val - n) ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 →
          dir.countOf NAMES = tn.val →
          (∀ i, n ≤ i → i < tn.val →
            record b dir NAMES 8 i = some (wordsN ((ws.drop (8 * (i - n))).take 8))) →
          (∀ i (k : env.NameKey) (kv : KeyView Nat), n ≤ i → i < tn.val →
            arenaCell input.env.name_keys i = some k → keyView k = some kv →
            decodeName b dir i = some kv) ∧
          (∀ i (s : alloc.sync.Arc Str) (ds : String), n ≤ i → i < tn.val →
            arenaCell input.env.names i = some s → displayView s = some ds →
            decodeDisplay b dir i = some ds)

/-- `Map::is_overridden_or_removed` on the declaration map answers whether a key has a local entry or
is removed. -/
def IsOverriddenOrRemovedSpec : Prop :=
  ∀ (m : storage.Map U32 (alloc.sync.Arc env.Decl)) (k : U32) (b : Bool),
    storage.producer.Map.is_overridden_or_removed U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash m k = Result.ok b →
    (b = true ↔ ((∃ v, m.«local».contents.lookup k = some v) ∨ m.removed.map.contents.lookup k = some ()))


theorem isOverriddenOrRemovedSpec : IsOverriddenOrRemovedSpec := by
  intro m k b h
  unfold storage.producer.Map.is_overridden_or_removed at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  erw [hashMap_contains_key_spec _ _ _ eqSpec_u32] at hb1
  cases Result.ok_injective hb1
  split at h
  · rename_i h1
    cases Result.ok_injective h
    exact ⟨fun _ => .inl (Option.isSome_iff_exists.mp h1), fun _ => rfl⟩
  · rename_i h1
    erw [hashSet_contains_spec _ _ _ eqSpec_u32] at h
    cases Result.ok_injective h
    constructor
    · intro h2
      obtain ⟨⟨⟩, hu⟩ := Option.isSome_iff_exists.mp h2
      exact .inr hu
    · rintro (⟨v, hv⟩ | hr)
      · rw [hv] at h1; simp at h1
      · rw [hr]; rfl
/-- `Map::sorted_local_entries` (over `SortUnstableByLaw`) lists the local entries of the map once
each, in strictly ascending key order. -/
def SortedLocalEntriesSpec : Prop :=
  ∀ (m : storage.Map U32 (alloc.sync.Arc env.Decl)) (es : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)),
    Leap.Statement.SortUnstableByLaw →
    storage.producer.Map.sorted_local_entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 m = Result.ok es →
    es.val.Pairwise (fun a b => a.1.val < b.1.val) ∧
    ∀ k d, (k, d) ∈ es.val ↔ m.«local».contents.lookup k = some d


private theorem collect_map_iter {K V : Type} (xs : List (K × V))
    {v : alloc.vec.Vec (K × V)}
    (h : core.iter.traits.iterator.Iterator.collect.default
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        (core.iter.traits.collect.FromIteratorVec (K × V)) ⟨xs⟩ = Result.ok v) :
    v.val = xs := by
  have hruns : ∀ (l acc : List (K × V)),
      alloc.vec.FromIteratorVec.iterToList
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        ⟨l⟩ acc = Result.ok (acc.reverse ++ l) := by
    intro l
    induction l with
    | nil =>
      intro acc
      rw [alloc.vec.FromIteratorVec.iterToList]
      simp [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV,
        std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
    | cons x tl ih =>
      intro acc
      rw [alloc.vec.FromIteratorVec.iterToList]
      have hnext : (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V).next
          { remaining := x :: tl } = Result.ok (some x, { remaining := tl }) := by
        simp [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
      rw [hnext, Std.bind_ok]
      change alloc.vec.FromIteratorVec.iterToList
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV K V)
        { remaining := tl } (x :: acc) = Result.ok (acc.reverse ++ x :: tl)
      rw [ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Std.bind_ok, hruns, List.reverse_nil, List.nil_append] at h
  split at h
  · cases Result.ok_injective h; exact Slice.from_val _ _
  · exact (fail_not_ok h).elim

theorem sortedLocalEntriesSpec : SortedLocalEntriesSpec := by
  intro m es hsort h
  unfold storage.producer.Map.sorted_local_entries at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold std.collections.hash.map.HashMap.iter at hit
  cases Result.ok_injective hit
  obtain ⟨entries, hent, h⟩ := bind_eq_ok h
  have hentVal : entries.val = KernelModel.mapOrder m.«local» := collect_map_iter _ hent
  simp only [lift, alloc.vec.Vec.deref_mut, Std.bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hpre : Leap.Statement.TotalPreorder (fun a b : U32 × alloc.sync.Arc env.Decl => compare a.1.val b.1.val) := by
    refine ⟨fun _ => by simp,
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
          · split <;> [simp; (split <;> [simp; omega])]⟩
  have hfn : ∀ a b : U32 × alloc.sync.Arc env.Decl,
      (storage.producer.Map.sorted_local_entries.closure.Insts.CoreOpsFunctionFnMutPairShared4PairShared0KShared1VShared5PairShared2KShared3VOrdering
        (alloc.sync.Arc env.Decl) U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32).call_mut () (a, b) =
      Result.ok (compare a.1.val b.1.val, ()) := by
    rintro ⟨ka, va⟩ ⟨kb, vb⟩
    simp [storage.producer.Map.sorted_local_entries.closure.Insts.CoreOpsFunctionFnMutPairShared4PairShared0KShared1VShared5PairShared2KShared3VOrdering.call_mut,
      Std.bind_ok]
  obtain ⟨hperm, hpw⟩ := hsort _ _ () _ s1 hpre hfn hs1
  have hpermM : s1.val.Perm m.«local».contents.entries :=
    hperm.trans (by change entries.val.Perm m.«local».contents.entries; rw [hentVal]; exact KernelModel.mapOrder_perm m.«local»)
  have hndKeys : (s1.val.map Prod.fst).Nodup :=
    (hpermM.map Prod.fst).nodup_iff.mpr m.«local».contents.unique
  refine ⟨?_, fun k d => ?_⟩
  · have hstrict : ∀ (l : List (U32 × alloc.sync.Arc env.Decl)),
        (l.map Prod.fst).Nodup →
        l.Pairwise (fun a b => compare a.1.val b.1.val ≠ .gt) →
        l.Pairwise (fun a b => a.1.val < b.1.val) := by
      intro l hnd hp
      induction hp with
      | nil => exact .nil
      | @cons x xs hrel _ ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hnd.2⟩
        have hle : x.1.val ≤ y.1.val := by
          have hng := hrel y hy
          simp only [Ord.compare, compareOfLessAndEq] at hng
          split at hng
          · omega
          · split at hng <;> [omega; exact absurd rfl hng]
        have hne : x.1 ≠ y.1 := fun hEq => hnd.1 (List.mem_map.mpr ⟨y, hy, hEq.symm⟩)
        have hneV : x.1.val ≠ y.1.val := fun hEq => hne (UScalar.eq_of_val_eq hEq)
        omega
    exact hstrict s1.val hndKeys hpw
  · change (k, d) ∈ s1.val ↔ m.«local».contents.lookup k = some d
    rw [hpermM.mem_iff, ← finite_lookup_some]
/-- Extending `write_decls`: writes `DECLS` as the declarations of the input in strictly ascending name
order: the base's records whose names the input neither overrides nor removes, copied word for word,
merged with the input's local declarations, encoded; `DECL_INDEX` maps each name to its one-based
record. Each record decodes to its declaration under an image whose pools start with the base's. -/
def WriteDeclsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (p0 p1 : snapshot.encode.Pools) (tn : Usize) (idx : alloc.vec.Vec U32),
    Leap.Statement.SortUnstableByLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    tn.val = arenaLen input.env.names →
    snapshot.encode.write_decls wi si x0 input (some baseImg) p0 tn = Result.ok (.Ok idx, x1, p1) →
    PoolExt p0 p1 ∧
    ∀ d0 c0, WriterAt abs x0 d0 c0 →
      ∃ d1 c1, ∃ (es : List (U32 × env.Decl)) (recs : List (List U32)),
        WriterAt abs x1 d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ DECLS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (DECLS - 1) = secView d0 c0 (DECLS - 1) ++ leBytes32 recs.flatten ∧
        es.Pairwise (fun a b => a.1.val < b.1.val) ∧
        (∀ k d, (k, d) ∈ es ↔ lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
        (∀ k, (∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) ∧
        recs.length = es.length ∧ (∀ r ∈ recs, r.length = 8) ∧
        wordsN idx.val = idxAfter (List.replicate tn.val 0) 0 es ∧
        ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
          PoolReads b dir Wd Bd → PoolIn Wd Bd p1 → BasePoolsPrefix baseImg Wd Bd →
          dir.countOf DECLS = recs.length →
          (∀ i (hi : i < recs.length), record b dir DECLS 8 i = some (wordsN (recs[i]'hi))) →
          ∀ i (hi : i < es.length), ∃ row,
            decodeDecl b dir i = some ((es[i]'hi).1.val, row) ∧ declK row = some (es[i]'hi).2


/-- Extending `write_hints_extending`: writes `HINTS` and `HINT_TABLE` for every hinted node, the
base's and the input's own, under its key in the extended image, with the conclusions of
`WriteHintsFreshSpec`. -/
def WriteHintsExtendingSpec : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (x0 x1 : flat.writer.Writer W)
    (nodeCount nameCount totalKeys : U32),
    Leap.Statement.SortUnstableByKeyLaw →
    SinkFollows wi si abs →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    nodeCount.val = arenaLen input.t.scope.packed →
    nameCount.val = arenaLen input.env.names →
    totalKeys.val = hintKeys nodeCount.val nameCount.val →
    snapshot.encode.write_hints_extending wi si x0 input (alloc.sync.Arc.deref baseImg)
      nodeCount nameCount totalKeys = Result.ok (.Ok (), x1) →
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


private theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-! ### Reads inside a section prefix -/

private theorem mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (by simp),
      mapM_congr_mem l (fun y hy => h y (by simp [hy]))]

private theorem foldr_congr_mem {α β : Type} {f g : α → β → β} (init : β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ y, f x y = g x y) → l.foldr f init = l.foldr g init
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.foldr_cons]
    rw [foldr_congr_mem init l (fun y hy => h y (by simp [hy])), h x (by simp)]

theorem sectionBytes_eq {b : ByteArray} {d : Directory} {id : Nat} {S : List UInt8}
    (hS : sectionBytes b d id = some S) :
    S = (List.range (d.hi id - d.lo id)).map (fun i => b.get! (d.lo id + i)) ∧
      d.lo id + (d.hi id - d.lo id) ≤ b.size := by
  unfold sectionBytes bytesAt at hS
  split at hS
  · rename_i hc; exact ⟨(Option.some.inj hS).symm, hc⟩
  · cases hS

/-- A word of a section, read from the section's bytes. -/
theorem wordAt_of_sectionBytes {b : ByteArray} {d : Directory} {id w j : Nat} {S : List UInt8}
    (hS : sectionBytes b d id = some S) :
    wordAt b d id w j = if w * (j + 1) ≤ S.length then
      some ((List.range w).foldr (fun i acc => (S[w * j + i]!).toNat + 256 * acc) 0)
    else none := by
  have hlohi : d.lo id ≤ d.hi id := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  obtain ⟨hSv, hsz⟩ := sectionBytes_eq hS
  have hlen : S.length = d.hi id - d.lo id := by rw [hSv]; simp
  unfold wordAt
  by_cases hc : w * (j + 1) ≤ S.length
  · rw [ite_eq_left (by omega), ite_eq_left hc]
    unfold leNat
    rw [ite_eq_left (by rw [Nat.mul_succ] at hc; omega)]
    congr 1
    apply foldr_congr_mem
    intro i hi y
    have hi' : i < w := List.mem_range.mp hi
    have hk : w * j + i < S.length := by rw [Nat.mul_succ] at hc; omega
    rw [getElem!_pos S (w * j + i) hk]
    simp only [hSv, List.getElem_map, List.getElem_range, Nat.add_assoc]
  · rw [ite_eq_right (by omega), ite_eq_right hc]

/-- A word inside a section's prefix reads the same in any section extending that prefix. -/
theorem wordAt_prefix {b b' : ByteArray} {d d' : Directory} {id id' w j : Nat} {S T : List UInt8}
    (hS : sectionBytes b d id = some S) (hS' : sectionBytes b' d' id' = some (S ++ T))
    (hj : w * (j + 1) ≤ S.length) : wordAt b' d' id' w j = wordAt b d id w j := by
  rw [wordAt_of_sectionBytes hS, wordAt_of_sectionBytes hS', ite_eq_left hj,
    ite_eq_left (by simp; omega)]
  congr 1
  apply foldr_congr_mem
  intro i hi y
  have hk : w * j + i < S.length := by
    have := List.mem_range.mp hi; rw [Nat.mul_succ] at hj; omega
  rw [getElem!_pos S _ hk, getElem!_pos (S ++ T) _ (by simp; omega), List.getElem_append_left hk]

/-- A record inside a section's prefix reads the same in any section extending that prefix. -/
theorem record_prefix {b b' : ByteArray} {d d' : Directory} {id id' width i : Nat}
    {S T : List UInt8} {r : List Nat}
    (hS : sectionBytes b d id = some S) (hS' : sectionBytes b' d' id' = some (S ++ T))
    (h : record b d id width i = some r) : record b' d' id' width i = some r := by
  have hlohi : d.lo id ≤ d.hi id := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hlohi' : d'.lo id' ≤ d'.hi id' := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hlen : S.length = d.hi id - d.lo id := by rw [(sectionBytes_eq hS).1]; simp
  have hlen' : (S ++ T).length = d'.hi id' - d'.lo id' := by rw [(sectionBytes_eq hS').1]; simp
  unfold record u32Slice at h ⊢
  split at h
  · rename_i hc
    have hc' : i * width + width ≤ (d'.hi id' - d'.lo id') / 4 := by
      rw [← hlen'] at *; rw [← hlen] at hc; simp only [List.length_append]
      exact le_trans hc (Nat.div_le_div_right (by omega))
    rw [ite_eq_left hc', ← h]
    apply mapM_congr_mem
    intro k hk
    have hk' := List.mem_range.mp hk
    unfold u32At
    apply wordAt_prefix hS hS'
    rw [hlen]
    have : (i * width + k + 1) * 4 ≤ (d.hi id - d.lo id) / 4 * 4 := by
      apply Nat.mul_le_mul_right; omega
    have := Nat.div_mul_le_self (d.hi id - d.lo id) 4
    rw [Nat.mul_comm 4]; omega
  · cases h

/-- Bytes inside a section, read from the section's bytes. -/
theorem bytesAt_in_section {b : ByteArray} {d : Directory} {id off len : Nat} {S : List UInt8}
    (hS : sectionBytes b d id = some S) (h : off + len ≤ S.length) :
    bytesAt b (d.lo id + off) len = some ((List.range len).map fun i => S[off + i]!) := by
  obtain ⟨hSv, hsz⟩ := sectionBytes_eq hS
  have hlen : S.length = d.hi id - d.lo id := by rw [hSv]; simp
  unfold bytesAt
  rw [ite_eq_left (by omega)]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [getElem!_pos S (off + i) (by omega)]
  simp only [hSv, List.getElem_map, List.getElem_range, Nat.add_assoc]

/-- Pool bytes inside `BYTES`' prefix read the same in any image extending that prefix. -/
theorem poolBytes_prefix {b b' : ByteArray} {d d' : Directory} {S T : List UInt8}
    (hS : sectionBytes b d BYTES = some S) (hS' : sectionBytes b' d' BYTES = some (S ++ T))
    {lo hi len : Nat} {r : List UInt8} (h : poolBytes b d lo hi len = some r) :
    poolBytes b' d' lo hi len = some r := by
  have hlohi : d.lo BYTES ≤ d.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hlen : S.length = d.hi BYTES - d.lo BYTES := by rw [(sectionBytes_eq hS).1]; simp
  have hlen' : (S ++ T).length = d'.hi BYTES - d'.lo BYTES := by rw [(sectionBytes_eq hS').1]; simp
  have hlohi' : d'.lo BYTES ≤ d'.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  unfold poolBytes at h ⊢
  simp only at h ⊢
  split at h
  · rename_i hc
    have hin : lo + hi * 2 ^ 32 + len ≤ S.length := by omega
    rw [ite_eq_left (by simp only [List.length_append] at hlen'; omega), ← h,
      bytesAt_in_section hS hin, bytesAt_in_section hS' (by simp; omega)]
    congr 1
    apply List.map_congr_left
    intro i hi'
    have := List.mem_range.mp hi'
    rw [getElem!_pos S _ (by omega), getElem!_pos (S ++ T) _ (by simp; omega),
      List.getElem_append_left (by omega)]
  · cases h

/-- Section `sec` of `(b', d')` starts with section `sec` of `(b, d)`. -/
def SectionExtends (b : ByteArray) (d : Directory) (b' : ByteArray) (d' : Directory) (sec : Nat) : Prop :=
  ∃ S T, sectionBytes b d sec = some S ∧ sectionBytes b' d' sec = some (S ++ T)

theorem record_ext {b b' : ByteArray} {d d' : Directory} {sec width i : Nat} {r : List Nat}
    (hx : SectionExtends b d b' d' sec) (h : record b d sec width i = some r) :
    record b' d' sec width i = some r := by
  obtain ⟨S, T, hS, hS'⟩ := hx; exact record_prefix hS hS' h

theorem poolBytes_ext {b b' : ByteArray} {d d' : Directory} (hx : SectionExtends b d b' d' BYTES)
    {lo hi len : Nat} {r : List UInt8} (h : poolBytes b d lo hi len = some r) :
    poolBytes b' d' lo hi len = some r := by
  obtain ⟨S, T, hS, hS'⟩ := hx; exact poolBytes_prefix hS hS' h

theorem decodeNat_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' NATS)
    (hB : SectionExtends b d b' d' BYTES) {i v : Nat} (h : decodeNat b d i = some v) :
    decodeNat b' d' i = some v := by
  unfold decodeNat at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, poolBytes_ext hB hp,
    Option.bind_some]
  exact h

theorem decodeStr_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' STRS)
    (hB : SectionExtends b d b' d' BYTES) {i : Nat} {v : String} (h : decodeStr b d i = some v) :
    decodeStr b' d' i = some v := by
  unfold decodeStr at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, poolBytes_ext hB hp,
    Option.bind_some]
  exact h

theorem decodeLevel_ext {b b' : ByteArray} {d d' : Directory} (hL : SectionExtends b d b' d' LEVELS)
    {i : Nat} {v : LevelView Nat} (h : decodeLevel b d i = some v) : decodeLevel b' d' i = some v := by
  unfold decodeLevel at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hL hr, Option.bind_some]
  exact h

theorem decodeDisplay_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' NAMES)
    (hB : SectionExtends b d b' d' BYTES) {i : Nat} {v : String} (h : decodeDisplay b d i = some v) :
    decodeDisplay b' d' i = some v := by
  unfold decodeDisplay at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  rw [h0, Option.bind_some, h1, Option.bind_some, h2, Option.bind_some, poolBytes_ext hB hp,
    Option.bind_some]
  exact h

theorem decodeName_ext {b b' : ByteArray} {d d' : Directory} (hN : SectionExtends b d b' d' NAMES)
    (hB : SectionExtends b d b' d' BYTES) {i : Nat} {v : KeyView Nat} (h : decodeName b d i = some v) :
    decodeName b' d' i = some v := by
  unfold decodeName at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [record_ext hN hr, Option.bind_some]
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  rw [ht, Option.bind_some]
  split at h
  · exact h
  · obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      poolBytes_ext hB hp, Option.bind_some]
    exact h
  · obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [h1, Option.bind_some, h2, Option.bind_some, h3, Option.bind_some, h4, Option.bind_some,
      poolBytes_ext hB hp, Option.bind_some]
    exact h
  · cases h

/-! ### Reads past a section prefix -/

section suffix
variable {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}

/-- A `u32` word appended after a prefix of `k` words reads back at index `k + j`. -/
theorem u32At_sec_suffix (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 20) {P : List U8} {ws : List U32} {k : Nat}
    (hsec : secs.getD (id - 1) List.nil = P ++ leBytes32 ws) (hP : P.length = 4 * k)
    (hdiv : (P ++ leBytes32 ws).length % widths.getD (id - 1) 0 = 0) {j : Nat} (hj : j < ws.length) :
    u32At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id (k + j) = some ws[j].val := by
  unfold u32At wordAt
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec,
    List.length_append, leBytes32_length, ite_eq_left (by omega)]
  obtain ⟨A, B, hst, hA⟩ := stream_split fp source c secs h20 (id - 1) (by omega)
  have hget : secs[id - 1]'(by omega) = P ++ leBytes32 ws := by
    rw [← hsec]; simp [List.getD, List.getElem?_eq_getElem (show id - 1 < secs.length by omega)]
  rw [hget, ← List.append_assoc] at hst
  rw [hst] at hmax ⊢
  have hw := word32_in (A ++ P) B ws j hj hmax
  rw [List.length_append, hA, hP] at hw
  rw [show natOff secs (id - 1) + 4 * (k + j) = natOff secs (id - 1) + 4 * k + 4 * j by omega]
  exact hw

/-- A `u64` word appended after a prefix of `k` words reads back at index `k + j`. -/
theorem u64At_sec_suffix (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 20) {P : List U8} {ws : List U64} {k : Nat}
    (hsec : secs.getD (id - 1) List.nil = P ++ leBytes64 ws) (hP : P.length = 8 * k)
    (hdiv : (P ++ leBytes64 ws).length % widths.getD (id - 1) 0 = 0) {j : Nat} (hj : j < ws.length) :
    u64At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id (k + j) = some ws[j].val := by
  unfold u64At wordAt
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec,
    List.length_append, leBytes64_length, ite_eq_left (by omega)]
  obtain ⟨A, B, hst, hA⟩ := stream_split fp source c secs h20 (id - 1) (by omega)
  have hget : secs[id - 1]'(by omega) = P ++ leBytes64 ws := by
    rw [← hsec]; simp [List.getD, List.getElem?_eq_getElem (show id - 1 < secs.length by omega)]
  rw [hget, ← List.append_assoc] at hst
  rw [hst] at hmax ⊢
  have hw := word_in (A ++ P) B ws j hj hmax
  rw [List.length_append, hA, hP] at hw
  rw [show natOff secs (id - 1) + 8 * (k + j) = natOff secs (id - 1) + 8 * k + 8 * j by omega]
  exact hw

end suffix

/-- Records past `n` whose words are `ws` from word `width * n` on read back from `ws`. -/
theorem record_of_suffix {b : ByteArray} {dir : Directory} {sec width n N : Nat}
    {ws : List U32} (hsec : ∀ j (hj : j < ws.length), u32At b dir sec (width * n + j) = some (ws[j]'hj).val)
    (hhi : width * N ≤ (dir.hi sec - dir.lo sec) / 4)
    (hlen : ws.length = width * (N - n)) {i : Nat} (hni : n ≤ i) (hi : i < N) :
    record b dir sec width i = some (wordsN ((ws.drop (width * (i - n))).take width)) := by
  unfold record u32Slice
  have hle : i * width + width ≤ (dir.hi sec - dir.lo sec) / 4 := by
    have : i * width + width ≤ width * N := by nlinarith
    omega
  rw [ite_eq_left hle]
  have haux : ∀ k (hk : k ≤ width),
      (List.range k).mapM (fun j => u32At b dir sec (i * width + j)) =
      some (wordsN ((ws.drop (width * (i - n))).take k)) := by
    intro k
    induction k with
    | zero => intro _; simp [wordsN]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      have hidx : width * (i - n) + k < ws.length := by
        rw [hlen]
        have : width * (i - n) + width ≤ width * (N - n) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have heq : i * width + k = width * n + (width * (i - n) + k) := by
        rw [Nat.mul_comm i width, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hni]
      simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil,
        heq, hsec _ hidx, Option.pure_def]
      have htake : (ws.drop (width * (i - n))).take (k + 1) =
          (ws.drop (width * (i - n))).take k ++ [ws[width * (i - n) + k]'hidx] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_drop]
      simp only [htake, wordsN, List.map_append, List.map_singleton]
  exact haux width (Nat.le_refl _)

/-- An image reads pools `Wd` and `SB` when `WORDS` reads `Wd` word by word and `BYTES` holds `SB`. -/
theorem poolReads_of_sections {b : ByteArray} {dir : Directory} {Wd : List Nat} {SB : List UInt8}
    (hW : ∀ j (hj : j < Wd.length), u32At b dir WORDS j = some (Wd[j]'hj))
    (hWlen : 4 * Wd.length ≤ dir.hi WORDS - dir.lo WORDS)
    (hB : sectionBytes b dir BYTES = some SB) : PoolReads b dir Wd SB := by
  have hBlen : SB.length = dir.hi BYTES - dir.lo BYTES := by rw [(sectionBytes_eq hB).1]; simp
  have hlohi : dir.lo BYTES ≤ dir.hi BYTES := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  constructor
  · intro off len hl
    unfold poolWords u32Slice
    rw [ite_eq_left (by omega), record_mapM_some (f := fun k => Wd.getD (off + k) 0)]
    · congr 1
      apply List.ext_getElem (by simp; omega)
      intro k h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [List.getD, List.getElem?_eq_getElem (show off + k < Wd.length by omega)]
    · intro k hk
      have hk' : off + k < Wd.length := by simp at hk; omega
      rw [hW _ hk']
      simp [List.getD, List.getElem?_eq_getElem hk']
  · intro lo hi len hl
    unfold poolBytes
    simp only
    rw [ite_eq_left (by omega), bytesAt_in_section hB (by omega)]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos SB _ (by omega)]

/-- `u32Slice` of `k` words from a section reading `L` word by word. -/
theorem u32At_list_reads {b : ByteArray} {dir : Directory} {sec : Nat} {L : List Nat}
    (hL : ∀ j (hj : j < L.length), u32At b dir sec j = some (L[j]'hj)) (j : Nat) (hj : j < L.length) :
    4 * (j + 1) ≤ dir.hi sec - dir.lo sec := by
  have h := hL j hj
  unfold u32At wordAt at h
  split at h
  · omega
  · cases h

/-! ### The loaded directory does not depend on the format -/

private theorem checkedU64_some {x y : Nat} (h : checkedU64 x = some y) : y = x := by
  unfold checkedU64 at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

private theorem readEntry_val {f : ImageFormat} {b : ByteArray} {i e p : Nat}
    {r : (Nat × Nat × Nat) × Nat} (h : readEntry f b i e p = .ok r) :
    ∃ id w n off p1 p2 p3 p4, readWord b p = .ok (id, p1) ∧ readWord b p1 = .ok (w, p2) ∧
      readWord b p2 = .ok (n, p3) ∧ readWord b p3 = .ok (off, p4) ∧
      r = ((n, off, alignDown8 (off + n * w + 7)), p4) := by
  unfold readEntry at h
  obtain ⟨⟨id, p1⟩, h1, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨w, p2⟩, h2, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨n, p3⟩, h3, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨off, p4⟩, h4, h⟩ := Leap.Image.bind_ok h
  refine ⟨id, w, n, off, p1, p2, p3, p4, h1, h2, h3, h4, ?_⟩
  cases hb : checkedU64 (n * w) with
  | none => simp [hb] at h
  | some bytes =>
    simp only [hb] at h
    obtain ⟨-, h⟩ := Leap.Image.ite_ok h
    cases hs : checkedU64 (off + bytes) with
    | none => simp [hs] at h
    | some sum =>
      simp only [hs] at h
      cases hpd : checkedU64 (sum + 7) with
      | none => simp [hpd] at h
      | some padded =>
        simp only [hpd] at h
        obtain ⟨-, h⟩ := Leap.Image.ite_ok h
        obtain ⟨-, h⟩ := Leap.Image.ite_ok h
        cases h
        rw [checkedU64_some hpd, checkedU64_some hs, checkedU64_some hb]

private theorem readEntries_det {f f' : ImageFormat} {b : ByteArray} :
    ∀ (fuel i e p : Nat) {r r' : List Nat × List Nat × Nat},
      readEntries f b fuel i e p = .ok r → readEntries f' b fuel i e p = .ok r' → r = r'
  | 0, i, e, p, r, r', h, h' => by
    simp only [readEntries] at h h'; cases h; cases h'; rfl
  | fuel + 1, i, e, p, r, r', h, h' => by
    simp only [readEntries] at h h'
    obtain ⟨⟨⟨n, off, nx⟩, q⟩, e1, h⟩ := Leap.Image.bind_ok h
    obtain ⟨⟨⟨n', off', nx'⟩, q'⟩, e1', h'⟩ := Leap.Image.bind_ok h'
    obtain ⟨_, _, _, _, _, _, _, _, a1, a2, a3, a4, ar⟩ := readEntry_val e1
    obtain ⟨_, _, _, _, _, _, _, _, b1, b2, b3, b4, br⟩ := readEntry_val e1'
    rw [a1] at b1; cases b1; rw [a2] at b2; cases b2; rw [a3] at b3; cases b3; rw [a4] at b4; cases b4
    cases ar.trans br.symm
    obtain ⟨⟨ns, offs, last⟩, e2, h⟩ := Leap.Image.bind_ok h
    obtain ⟨⟨ns', offs', last'⟩, e2', h'⟩ := Leap.Image.bind_ok h'
    cases readEntries_det fuel _ _ _ e2 e2'
    cases h; cases h'; rfl

/-- Two loads of the same bytes return the same directory. -/
theorem loadDirectory_det {f f' : ImageFormat} {b : ByteArray} {d d' : Directory}
    (h : loadDirectory f b = .ok d) (h' : loadDirectory f' b = .ok d') : d = d' := by
  unfold loadDirectory at h h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  rw [e] at e'; cases e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨⟨_, _, _⟩, e, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _, _⟩, e', h'⟩ := Leap.Image.bind_ok h'
  cases readEntries_det _ _ _ _ e e'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h; obtain ⟨-, h'⟩ := Leap.Image.ite_ok h'
  cases h; cases h'; rfl

/-! ### Reading the base projection -/

private theorem decodeProjection_fields {f : ImageFormat} {b : ByteArray} {V : ImageProjection}
    (h : decodeProjection f b = some V) :
    ∃ d pairs, loadDirectory f b = .ok d ∧
      decodeAll (decodeName b d) (d.countOf NAMES) = some V.keys ∧
      decodeAll (decodeDisplay b d) (d.countOf NAMES) = some V.display ∧
      decodeAll (decodeLevel b d) (d.countOf LEVELS) = some V.levels ∧
      decodeAll (decodeNode b d) (d.countOf PACKED_NODES) = some V.nodes ∧
      decodeAll (decodeDecl b d) (d.countOf DECLS) = some pairs ∧ V.decls = pairs.map (·.2) := by
  unfold decodeProjection at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨d, hd, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  have hld : loadDirectory f b = .ok d := by
    unfold Except.toOption at hd
    split at hd
    · rename_i d' hl; cases hd; exact hl
    · cases hd
  obtain ⟨keys, hk, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  obtain ⟨disp, hds, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  obtain ⟨lv, hlv, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  obtain ⟨_, -, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  obtain ⟨_, -, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  obtain ⟨fb, -, more⟩ := Option.bind_eq_some_iff.mp h
  clear h
  have h := more
  clear more
  cases good : freeBoundsOK (d.countOf PACKED_NODES) fb with
  | false =>
    simp only [good, Bool.not_false, ↓reduceIte] at h
    cases h
  | true =>
    simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨nodes, hn, more⟩ := Option.bind_eq_some_iff.mp h
    clear h
    have h := more
    clear more
    obtain ⟨mt, -, more⟩ := Option.bind_eq_some_iff.mp h
    clear h
    have h := more
    clear more
    obtain ⟨decls, hdecls, more⟩ := Option.bind_eq_some_iff.mp h
    clear h
    have h := more
    clear more
    obtain ⟨boot, -, more⟩ := Option.bind_eq_some_iff.mp h
    clear h
    have h := more
    clear more
    have shape : ∃ registry, V = ⟨keys, disp, lv, nodes, mt, decls.map (·.2), d.count, registry⟩ := by
      by_cases enabled : f.bootstrap = true
      · rw [ite_eq_left enabled] at h
        obtain ⟨registry, registryRun, h⟩ := Option.bind_eq_some_iff.mp h
        exact ⟨registry, (Option.some.inj h).symm⟩
      · rw [ite_eq_right enabled] at h
        by_cases empty : boot = List.nil
        · rw [ite_eq_left empty, Option.bind_some] at h
          exact ⟨none, (Option.some.inj h).symm⟩
        · rw [ite_eq_right empty] at h
          cases h
    obtain ⟨registry, rfl⟩ := shape
    exact ⟨d, decls, hld, hk, hds, hlv, hn, hdecls, rfl⟩

/-- The directory and the decoded name, display and level rows of a decoded projection. -/
theorem decodeProjection_rows {f : ImageFormat} {b : ByteArray} {V : ImageProjection}
    (h : decodeProjection f b = some V) :
    ∃ d, loadDirectory f b = .ok d ∧
      decodeAll (decodeName b d) (d.countOf NAMES) = some V.keys ∧
      decodeAll (decodeDisplay b d) (d.countOf NAMES) = some V.display ∧
      decodeAll (decodeLevel b d) (d.countOf LEVELS) = some V.levels := by
  obtain ⟨d, pairs, hld, hk, hds, hlv, -, hc, heq⟩ := decodeProjection_fields h
  exact ⟨d, hld, hk, hds, hlv⟩

theorem writeLevelsExtendingSpec : WriteLevelsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 lh hs hok ⟨hb⟩ hcall
  unfold snapshot.encode.write_levels at hcall
  obtain ⟨total, htotal, hcall⟩ := bind_eq_ok hcall
  have htotVal : total.val = arenaLen input.t.u.levels := arena_len_of_bounded hok.levelsBound htotal
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    obtain ⟨oldTbl, holdTbl, hs0⟩ := bind_eq_ok hs0
    obtain ⟨v0, hv0, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    have hrnVal : rn.val = hb.baseDir.countOf LEVELS := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_LEVELS_val]; decide) (by rw [sec_LEVELS_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval
      rwa [show flat.LEVELS.val = LEVELS from sec_LEVELS_val] at hval
    have hle : rn.val ≤ total.val := by rw [hrnVal, htotVal]; exact hb.levelsLe
    obtain ⟨dR, hdR, _, _, hdecLvl⟩ := decodeProjection_rows hb.decoded
    obtain ⟨_, _, _, hldBase, _⟩ := hb.loaded
    have hdEq : dR = hb.baseDir := loadDirectory_det hdR hldBase
    subst hdEq
    have hbaseLen : hb.baseV.levels.size = rn.val := (decodeAll_at hdecLvl).1.trans hrnVal.symm
    have hOldSlot : ∀ s (hsl : s < oldTbl.val.length), (oldTbl.val[s]'hsl).val ≠ 0 →
        0 < (oldTbl.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (oldTbl.val[s]'hsl).val % 2 ^ 32 - 1 < (hb.baseV.levels.toList.map levelHash).length,
          (oldTbl.val[s]'hsl).val / 2 ^ 32 =
            (hb.baseV.levels.toList.map levelHash)[(oldTbl.val[s]'hsl).val % 2 ^ 32 - 1]'hlt := by
      intro s hsl hne
      have hu := (base_image_reads hb.loaded (by rw [sec_LEVEL_TABLE_val]; decide) (by rw [sec_LEVEL_TABLE_val]; decide)).2.2.2.2 oldTbl holdTbl s hsl
      rw [show flat.LEVEL_TABLE.val = LEVEL_TABLE from sec_LEVEL_TABLE_val] at hu
      have hsLt : s < hb.baseDir.countOf LEVEL_TABLE :=
        u64At_lt_countOf (by decide) hu
      obtain ⟨e, he, hokE⟩ := hb.tables.1.1 s hsLt
      rw [hu] at he; cases Option.some.inj he
      obtain ⟨hp, hlt, hdv⟩ := hokE hne
      exact ⟨hp, by simpa using hlt, by simpa using hdv⟩
    obtain ⟨hv0Len, hv0Pre⟩ := hashesFromBaseTableSpec oldTbl rn total v0
      (hb.baseV.levels.toList.map levelHash) hOldSlot (by simp [hbaseLen]) hle hv0
    dsimp only at hcall
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_levels_loop_spec wi si abs input hs hok ⟨rn, total⟩ xmid v0 s1
      htotVal hle hv0Len hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk (hspec lh)
    | inl pair =>
      rcases pair with ⟨x2, lh1⟩
      obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      cases hOk
      obtain ⟨hlhLen, hpre, hsuf, hbody⟩ := hspec
      refine ⟨by rw [hlhLen, htotVal], fun i hi u hc => ?_, fun d0 c0 hx0 => ?_⟩
      · by_cases hlt : i < rn.val
        · rw [hpre i hlt hi (by rw [hv0Len, ← hlhLen]; exact hi)]
          have hiV : i < hb.baseV.levels.size := by omega
          rw [hv0Pre i (by simp [hiV]) (by rw [hv0Len, ← hlhLen]; exact hi)]
          have hp := hb.prefixLevels i hiV
          rw [hc, Option.map_some] at hp
          simp only [List.getElem_map, Array.getElem_toList, Option.some.inj hp]
        · exact hsuf i hi u (Nat.le_of_not_lt hlt) hc
      · obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
        obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
        refine ⟨d1, c1, rn.val, ws, hx1,
          ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
          by rw [← htotVal]; exact hle, by rw [hwl, htotVal],
          fun b dir _ hrecs i u hge hi hc =>
            hdec b dir (fun j hj1 hj2 => hrecs j hj1 (htotVal ▸ hj2)) i u hge (htotVal ▸ hi) hc⟩
        · rw [hother1 j (by rw [← show flat.LEVELS.val = LEVELS from sec_LEVELS_val]; exact hj), hsec0 j, ite_eq_right hj]
        · rw [show flat.LEVELS.val = LEVELS from sec_LEVELS_val, hsec1, ← show flat.LEVELS.val = LEVELS from sec_LEVELS_val, hsec0, ite_eq_left rfl]

theorem writeNamesExtendingSpec : WriteNamesExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 tn nh dh hs hok ⟨hb⟩ htn hcall
  unfold snapshot.encode.write_names at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sb, hsb, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases hOk
  | Ok _ =>
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    obtain ⟨oldNT, holdNT, hs0⟩ := bind_eq_ok hs0
    obtain ⟨v0, hv0, hs0⟩ := bind_eq_ok hs0
    obtain ⟨oldDT, holdDT, hs0⟩ := bind_eq_ok hs0
    obtain ⟨v1, hv1, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    have hrnVal : rn.val = hb.baseDir.countOf NAMES := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [sec_NAMES_val]; decide) (by rw [sec_NAMES_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval
      rwa [show flat.NAMES.val = NAMES from sec_NAMES_val] at hval
    have hle : rn.val ≤ tn.val := by rw [hrnVal, htn]; exact hb.namesLe
    obtain ⟨dR, hdR, hdecK, hdecD, _⟩ := decodeProjection_rows hb.decoded
    obtain ⟨_, _, _, hldBase, _⟩ := hb.loaded
    have hdEq : dR = hb.baseDir := loadDirectory_det hdR hldBase
    subst hdEq
    have hbaseKLen : hb.baseV.keys.size = rn.val := (decodeAll_at hdecK).1.trans hrnVal.symm
    have hbaseDLen : hb.baseV.display.size = rn.val := (decodeAll_at hdecD).1.trans hrnVal.symm
    have hOldK : ∀ s (hsl : s < oldNT.val.length), (oldNT.val[s]'hsl).val ≠ 0 →
        0 < (oldNT.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (oldNT.val[s]'hsl).val % 2 ^ 32 - 1 < (hb.baseV.keys.toList.map keyHash).length,
          (oldNT.val[s]'hsl).val / 2 ^ 32 =
            (hb.baseV.keys.toList.map keyHash)[(oldNT.val[s]'hsl).val % 2 ^ 32 - 1]'hlt := by
      intro s hsl hne
      have hu := (base_image_reads hb.loaded (by rw [sec_NAME_TABLE_val]; decide) (by rw [sec_NAME_TABLE_val]; decide)).2.2.2.2 oldNT holdNT s hsl
      rw [show flat.NAME_TABLE.val = NAME_TABLE from sec_NAME_TABLE_val] at hu
      have hsLt : s < hb.baseDir.countOf NAME_TABLE :=
        u64At_lt_countOf (by decide) hu
      obtain ⟨e, he, hokE⟩ := hb.tables.2.1.1 s hsLt
      rw [hu] at he; cases Option.some.inj he
      obtain ⟨hp, hlt, hdv⟩ := hokE hne
      exact ⟨hp, by simpa using hlt, by simpa using hdv⟩
    have hOldD : ∀ s (hsl : s < oldDT.val.length), (oldDT.val[s]'hsl).val ≠ 0 →
        0 < (oldDT.val[s]'hsl).val % 2 ^ 32 ∧
        ∃ hlt : (oldDT.val[s]'hsl).val % 2 ^ 32 - 1 < (hb.baseV.display.toList.map strHash).length,
          (oldDT.val[s]'hsl).val / 2 ^ 32 =
            (hb.baseV.display.toList.map strHash)[(oldDT.val[s]'hsl).val % 2 ^ 32 - 1]'hlt := by
      intro s hsl hne
      have hu := (base_image_reads hb.loaded (by rw [sec_DISPLAY_TABLE_val]; decide) (by rw [sec_DISPLAY_TABLE_val]; decide)).2.2.2.2 oldDT holdDT s hsl
      rw [show flat.DISPLAY_TABLE.val = DISPLAY_TABLE from sec_DISPLAY_TABLE_val] at hu
      have hsLt : s < hb.baseDir.countOf DISPLAY_TABLE :=
        u64At_lt_countOf (by decide) hu
      obtain ⟨e, he, hokE⟩ := hb.tables.2.2.1.1 s hsLt
      rw [hu] at he; cases Option.some.inj he
      obtain ⟨hp, hlt, hdv⟩ := hokE hne
      exact ⟨hp, by simpa using hlt, by simpa using hdv⟩
    obtain ⟨hv0Len, hv0Pre⟩ := hashesFromBaseTableSpec oldNT rn tn v0
      (hb.baseV.keys.toList.map keyHash) hOldK (by simp [hbaseKLen]) hle hv0
    obtain ⟨hv1Len, hv1Pre⟩ := hashesFromBaseTableSpec oldDT rn tn v1
      (hb.baseV.display.toList.map strHash) hOldD (by simp [hbaseDLen]) hle hv1
    dsimp only at hcall
    obtain ⟨s1, hloop, hcall⟩ := bind_eq_ok hcall
    have hspec := write_names_loop_spec wi si abs input hs hok ⟨rn, tn⟩ xmid p0 v0 v1 s1
      htn hle hv0Len hv1Len hloop
    cases s1 with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk (hspec (nh, dh))
    | inl quad =>
      rcases quad with ⟨x2, p2, nh2, dh2⟩
      obtain ⟨hOk, hrest⟩ := Prod.mk.inj (Result.ok_injective hcall)
      cases hOk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
      obtain ⟨hext, hnhLen, hdhLen, hpreN, hpreD, hsufN, hsufD, hbody⟩ := hspec
      refine ⟨hext, hnhLen, hdhLen, fun i hi k kv hc hkv => ?_, fun i hi s ds hc hds => ?_, fun d0 c0 hx0 => ?_⟩
      · by_cases hlt : i < rn.val
        · rw [hpreN i hlt hi (by rw [hv0Len, ← hnhLen]; exact hi)]
          have hiV : i < hb.baseV.keys.size := by omega
          rw [hv0Pre i (by simp [hiV]) (by rw [hv0Len, ← hnhLen]; exact hi)]
          have hp := hb.prefixKeys i hiV
          rw [hc, Option.bind_some, hkv] at hp
          simp only [List.getElem_map, Array.getElem_toList, Option.some.inj hp]
        · exact hsufN i hi k kv (Nat.le_of_not_lt hlt) hc hkv
      · by_cases hlt : i < rn.val
        · rw [hpreD i hlt hi (by rw [hv1Len, ← hdhLen]; exact hi)]
          have hiV : i < hb.baseV.display.size := by omega
          rw [hv1Pre i (by simp [hiV]) (by rw [hv1Len, ← hdhLen]; exact hi)]
          have hp := hb.prefixDisplay i hiV
          rw [hc, Option.bind_some, hds] at hp
          simp only [List.getElem_map, Array.getElem_toList, Option.some.inj hp]
        · exact hsufD i hi s ds (Nat.le_of_not_lt hlt) hc hds
      · obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
        obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwl, hdec⟩ := hbody dmid cmid hxmid
        refine ⟨d1, c1, rn.val, ws, hx1,
          ⟨sb, rn, hsb, hrn, rfl, Nat.le_trans hdm0 hdm1, fun j hj => ?_, ?_⟩,
          hle, hwl, fun b dir Wd Bd hpr hpin _ hrecs => hdec b dir Wd Bd hpr hpin hrecs⟩
        · rw [hother1 j (by rw [← show flat.NAMES.val = NAMES from sec_NAMES_val]; exact hj), hsec0 j, ite_eq_right hj]
        · rw [show flat.NAMES.val = NAMES from sec_NAMES_val, hsec1, ← show flat.NAMES.val = NAMES from sec_NAMES_val, hsec0, ite_eq_left rfl]

/-- A base section the writer copied: its bytes and record count, read through the base directory. -/
theorem base_section_of {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20) {sb : Slice U8}
    {rn : Usize} (hsb : flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb)
    (hrn : flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok rn) :
    sectionBytes (bytesOf all) d sec.val = some (bytesN sb.val) ∧ rn.val = d.countOf sec.val ∧
      sb.val.length = d.countOf sec.val * widths.getD (sec.val - 1) 0 := by
  obtain ⟨⟨sb', hsb', hS⟩, ⟨rn', hrn', hrnv⟩, -⟩ := base_image_reads hl h1 h20
  rw [hsb] at hsb'; cases Result.ok_injective hsb'
  rw [hrn] at hrn'; cases Result.ok_injective hrn'
  refine ⟨hS, hrnv, ?_⟩
  have hSv := (sectionBytes_eq hS).1
  have hlen : (bytesN sb.val).length = sb.val.length := by simp [bytesN]
  rw [← hlen, hSv]
  simp [Directory.lo, Directory.hi, Directory.rangeOf]

private theorem flatDecode_length {α : Type} {width : Usize} {word : Array U8 width → α}
    {bs : List U8} {ws : Slice α} (h : KernelModel.FlatCast.decode word bs = some ws) :
    ws.val.length = bs.length / width.val := by
  unfold KernelModel.FlatCast.decode at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    unfold KernelModel.FlatCast.bounded at h
    split at h
    · cases Option.some.inj h
      have := (mapM_some_forall₂ hl).length_eq
      simpa using this.symm
    · cases h

/-- The `u32` words of a base section are a quarter of its bytes. -/
theorem base_u32s_length {img : alloc.sync.Arc flat.Image} {sec : Usize} {sb : Slice U8} {ws : Slice U32}
    (hsb : flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb)
    (hws : flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) :
    4 * ws.val.length = sb.val.length := by
  rw [u32s_eq, hsb, Std.bind_ok] at hws
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32] at hws
  split at hws
  · rename_i xs hx
    cases Result.ok_injective hws
    have hal := flatDecode_aligned hx
    have hlen := flatDecode_length hx
    have h4 : (4#usize : Usize).val = 4 := Usize.ofNatCore_val_eq _
    rw [h4] at hal hlen; omega
  · simp at hws

section suffix2
variable {fp : U64} {source : U64 × U64} {c : U64} {secs : List (List U8)}

/-- Records past a prefix of `n` records read back from the appended words. -/
theorem record_sec_suffix (h20 : secs.length = 20) (hmax : (streamOf fp source c secs).length ≤ Usize.max)
    {id : Nat} (h1 : 1 ≤ id) (hid : id ≤ 20) {P : List U8} {ws : List U32} {width n N k : Nat}
    (hsec : secs.getD (id - 1) List.nil = P ++ leBytes32 ws)
    (hdiv : (P ++ leBytes32 ws).length % widths.getD (id - 1) 0 = 0)
    (hP : P.length = 4 * k) (hk : k = width * n) (hhi : width * N ≤ (P.length + 4 * ws.length) / 4)
    (hwl : ws.length = width * (N - n)) {i : Nat} (hni : n ≤ i) (hi : i < N) :
    record (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id width i =
      some (wordsN ((ws.drop (width * (i - n))).take width)) := by
  have hsuf : ∀ j (hj : j < ws.length),
      u32At (bytesOfL (streamOf fp source c secs)) (streamDir c.val secs) id (width * n + j) =
        some (ws[j]'hj).val := fun j hj => by
    rw [← hk]; exact u32At_sec_suffix h20 hmax h1 hid hsec hP hdiv hj
  refine record_of_suffix hsuf ?_ hwl hni hi
  rw [streamDir_lo _ _ _ h1 hid, streamDir_hi _ _ _ h1 hid (by rw [hsec]; exact hdiv), hsec,
    Nat.add_sub_cancel_left, List.length_append, leBytes32_length]
  exact hhi

end suffix2

/-! ### 3. Assembly of `ExtendingWriterDecodes` from the section specs -/

private theorem writtenExtendedSection {fp : U64} {source : U64 × U64} {count64 : U64}
    {sections : List (List U8)} {B : ByteArray} {dir : Directory} {id baseCount count : Nat}
    {baseBytes suffix : List U8}
    (bytes : B = bytesOfL (streamOf fp source count64 sections))
    (directory : streamDir count64.val sections = dir)
    (allSections : sections.length = 20) (size : (streamOf fp source count64 sections).length ≤ Usize.max)
    (first : 1 ≤ id) (last : id ≤ 20)
    (written : sections.getD (id - 1) List.nil = baseBytes ++ suffix)
    (positive : 0 < widths.getD (id - 1) 0)
    (baseLength : baseBytes.length = baseCount * widths.getD (id - 1) 0)
    (suffixLength : suffix.length = widths.getD (id - 1) 0 * (count - baseCount))
    (countGrows : baseCount ≤ count) :
    (sections.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0 ∧
      sectionBytes B dir id = some (bytesN baseBytes ++ bytesN suffix) ∧ dir.countOf id = count := by
  have length : (sections.getD (id - 1) List.nil).length = widths.getD (id - 1) 0 * count := by
    rw [written, List.length_append, baseLength, suffixLength, Nat.mul_comm baseCount,
      ← Nat.mul_add, Nat.add_sub_of_le countGrows]
  have divides : (sections.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0 := by
    rw [length, Nat.mul_mod_right]
  refine ⟨divides, ?_, ?_⟩
  · have read := sectionBytes_sec (id := id) allSections size first last divides
    rw [written] at read
    rw [bytes, ← directory, read]
    simp only [bytesN, List.map_append]
  · rw [← directory, streamDir_count _ _ _ first last, length, Nat.mul_div_cancel_left _ positive]

private theorem writerExtendedSectionFromBase
    {fp : U64} {source : U64 × U64} {c : U64} {sections : List (List U8)}
    {B : ByteArray} {dir baseDir : Directory} {base sb : Slice U8} {img : alloc.sync.Arc flat.Image}
    {sec rn : Usize} {id baseCount count stride : Nat} {suffix : List U8}
    (bytes : B = bytesOfL (streamOf fp source c sections)) (directory : streamDir c.val sections = dir)
    (allSections : sections.length = 20) (size : (streamOf fp source c sections).length ≤ Usize.max)
    (loaded : Loaded base baseDir img) (sectionId : sec.val = id)
    (first : 1 ≤ id) (last : id ≤ 20)
    (baseRead : flat.Image.section_bytes (alloc.sync.Arc.deref img) sec = Result.ok sb)
    (baseRecords : flat.Image.records (alloc.sync.Arc.deref img) sec = Result.ok rn)
    (baseRecordCount : rn.val = baseCount)
    (written : sections.getD (id - 1) List.nil = sb.val ++ suffix)
    (strideEq : widths.getD (id - 1) 0 = stride) (positive : 0 < stride)
    (suffixLength : suffix.length = stride * (count - baseCount)) (grows : baseCount ≤ count) :
    sectionBytes (bytesOf base) baseDir id = some (bytesN sb.val) ∧
    baseCount = baseDir.countOf id ∧ sb.val.length = baseCount * widths.getD (id - 1) 0 ∧
    (sections.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0 ∧
    sectionBytes B dir id = some (bytesN sb.val ++ bytesN suffix) ∧ dir.countOf id = count := by
  obtain ⟨read, prefixCount, prefixLength⟩ :=
    base_section_of loaded (sectionId.symm ▸ first) (sectionId.symm ▸ last) baseRead baseRecords
  simp only [sectionId, baseRecordCount] at read prefixCount prefixLength
  rw [← prefixCount] at prefixLength
  exact ⟨read, prefixCount, prefixLength,
    writtenExtendedSection bytes directory allSections size first last written
      (strideEq.symm ▸ positive) prefixLength (strideEq.symm ▸ suffixLength) grows⟩

private theorem writerRecordSuffix {fp : U64} {source : U64 × U64} {c : U64}
    {sections : List (List U8)} {B : ByteArray} {dir : Directory} {id width n total : Nat}
    {baseBytes : List U8} {ws : List U32}
    (bytes : B = bytesOfL (streamOf fp source c sections))
    (directory : streamDir c.val sections = dir)
    (allSections : sections.length = 20) (size : (streamOf fp source c sections).length ≤ Usize.max)
    (first : 1 ≤ id) (last : id ≤ 20)
    (written : sections.getD (id - 1) List.nil = baseBytes ++ leBytes32 ws)
    (divides : (sections.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0)
    (stride : widths.getD (id - 1) 0 = 4 * width)
    (baseLength : baseBytes.length = n * widths.getD (id - 1) 0)
    (suffixLength : ws.length = width * (total - n)) :
    ∀ i, n ≤ i → i < total →
      record B dir id width i = some (wordsN ((ws.drop (width * (i - n))).take width)) := by
  intro i lo hi
  rw [bytes, ← directory]
  have align : baseBytes.length = 4 * (width * n) := by
    rw [baseLength, stride, Nat.mul_comm n, Nat.mul_assoc]
  have residual : (baseBytes ++ leBytes32 ws).length / 4 = width * total := by
    rw [List.length_append, align, leBytes32_length, suffixLength, ← Nat.mul_add,
      ← Nat.mul_add, Nat.add_sub_of_le (lo.trans hi.le)]
    exact Nat.mul_div_cancel_left _ (by decide)
  exact record_sec_suffix allSections size first last written (written ▸ divides)
    (k := width * n) align rfl (by simpa only [List.length_append, leBytes32_length] using residual.ge)
    suffixLength lo hi

private theorem writerWord32Extension {fp : U64} {source : U64 × U64} {c : U64}
    {sections : List (List U8)} {B B₀ : ByteArray} {dir dir₀ : Directory} {id n : Nat}
    {baseBytes : List U8} {ws : List U32}
    (bytes : B = bytesOfL (streamOf fp source c sections))
    (directory : streamDir c.val sections = dir)
    (allSections : sections.length = 20) (size : (streamOf fp source c sections).length ≤ Usize.max)
    (first : 1 ≤ id) (last : id ≤ 20)
    (written : sections.getD (id - 1) List.nil = baseBytes ++ leBytes32 ws)
    (divides : (sections.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0)
    (baseRead : sectionBytes B₀ dir₀ id = some (bytesN baseBytes))
    (sectionRead : sectionBytes B dir id = some (bytesN baseBytes ++ bytesN (leBytes32 ws)))
    (baseLength : baseBytes.length = 4 * n) :
    (∀ i < n, u32At B dir id i = u32At B₀ dir₀ id i) ∧
      ∀ i (hi : i - n < ws.length), n ≤ i → u32At B dir id i = some (ws[i - n]'hi).val := by
  constructor
  · intro i hi
    unfold u32At
    apply wordAt_prefix baseRead sectionRead
    simp only [bytesN, List.length_map, baseLength]
    omega
  · intro i hi lo
    rw [bytes, ← directory]
    have read := u32At_sec_suffix allSections size first last written (k := n) baseLength (written ▸ divides) hi
    rwa [Nat.add_sub_cancel' lo] at read

private theorem writerWord64Extension {fp : U64} {source : U64 × U64} {c : U64}
    {sections : List (List U8)} {B B₀ : ByteArray} {dir dir₀ : Directory} {id n : Nat}
    {baseBytes : List U8} {ws : List U64}
    (bytes : B = bytesOfL (streamOf fp source c sections))
    (directory : streamDir c.val sections = dir)
    (allSections : sections.length = 20) (size : (streamOf fp source c sections).length ≤ Usize.max)
    (first : 1 ≤ id) (last : id ≤ 20)
    (written : sections.getD (id - 1) List.nil = baseBytes ++ leBytes64 ws)
    (divides : (sections.getD (id - 1) List.nil).length % widths.getD (id - 1) 0 = 0)
    (baseRead : sectionBytes B₀ dir₀ id = some (bytesN baseBytes))
    (sectionRead : sectionBytes B dir id = some (bytesN baseBytes ++ bytesN (leBytes64 ws)))
    (baseLength : baseBytes.length = 8 * n) :
    (∀ i < n, u64At B dir id i = u64At B₀ dir₀ id i) ∧
      ∀ i (hi : i - n < ws.length), n ≤ i → u64At B dir id i = some (ws[i - n]'hi).val := by
  constructor
  · intro i hi
    unfold u64At
    apply wordAt_prefix baseRead sectionRead
    simp only [bytesN, List.length_map, baseLength]
    omega
  · intro i hi lo
    rw [bytes, ← directory]
    have read := u64At_sec_suffix allSections size first last written (k := n) baseLength (written ▸ divides) hi
    rwa [Nat.add_sub_cancel' lo] at read

private theorem writerExtendedWord {Word Cell : Type} {size count : Nat}
    {cells : Nat → Option Word} {readBase read : Nat → Option Cell}
    (value : Word → Cell) (suffix : List Word)
    (suffixLen : suffix.length = size - count)
    (prefixRead : ∀ i, i < count → read i = readBase i)
    (prefixCell : ∀ i, i < count → ∀ w, cells i = some w → readBase i = some (value w))
    (suffixRead : ∀ i (inSuffix : i - count < suffix.length), count ≤ i →
      read i = some (value (suffix[i - count]'inSuffix)))
    (suffixCell : ∀ i (inSuffix : i - count < suffix.length), ∀ w, count ≤ i →
      cells i = some w → suffix[i - count]'inSuffix = w)
    (i : Nat) (within : i < size) (w : Word) (cell : cells i = some w) : read i = some (value w) := by
  by_cases inPrefix : i < count
  · exact (prefixRead i inPrefix).trans (prefixCell i inPrefix w cell)
  · have afterPrefix := Nat.le_of_not_lt inPrefix
    have inSuffix : i - count < suffix.length := by omega
    exact (suffixRead i inSuffix afterPrefix).trans
      (congrArg (fun word => some (value word)) (suffixCell i inSuffix w afterPrefix cell))

private theorem writerExtendedNameRow {Cell Row : Type} {B base : ByteArray} {dir baseDir : Directory}
    {prefixSize totalSize : Nat} {read : ByteArray → Directory → Nat → Option Row}
    {cells : Nat → Option Cell} {view : Cell → Option Row} {entries : Array Row}
    (size : entries.size = prefixSize)
    (prefixRead : ∀ i (within : i < entries.size),
      (cells i).bind view = some (entries[i]'within))
    (baseRead : ∀ i (within : i < entries.size), read base baseDir i = some (entries[i]'within))
    (transfer : ∀ i row, read base baseDir i = some row → read B dir i = some row)
    (suffix : ∀ i, prefixSize ≤ i → i < totalSize → ∀ cell row,
      cells i = some cell → view cell = some row → read B dir i = some row)
    (i : Nat) (within : i < totalSize) (cell : Cell) (row : Row)
    (cellAt : cells i = some cell) (viewAt : view cell = some row) :
    read B dir i = some row := by
  by_cases inPrefix : i < prefixSize
  · have inBase : i < entries.size := size.symm ▸ inPrefix
    have readAt := prefixRead i inBase
    rw [cellAt, Option.bind_some, viewAt] at readAt
    cases Option.some.inj readAt
    exact transfer i _ (baseRead i inBase)
  · exact suffix i (Nat.le_of_not_lt inPrefix) within cell row cellAt viewAt

private theorem writerExtendedLevel {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (Wt : ExtendingBaseWitness input baseImg)
    {B : ByteArray} {dir : Directory} {count : Nat}
    (baseSize : Wt.baseV.levels.size = count)
    (sectionExtends : SectionExtends (bytesOf Wt.all) Wt.baseDir B dir LEVELS)
    (baseDecode : ∀ i (within : i < Wt.baseV.levels.size),
      decodeLevel (bytesOf Wt.all) Wt.baseDir i = some (Wt.baseV.levels[i]'within))
    (suffixDecode : ∀ i, count ≤ i → i < arenaLen input.t.u.levels → ∀ u,
      arenaCell input.t.u.levels i = some u → decodeLevel B dir i = some (levelView u))
    (i : Nat) (within : i < arenaLen input.t.u.levels) (u : level_ast.Univ)
    (cell : arenaCell input.t.u.levels i = some u) : decodeLevel B dir i = some (levelView u) := by
  by_cases inPrefix : i < count
  · have inBase : i < Wt.baseV.levels.size := baseSize.symm ▸ inPrefix
    have read := Wt.prefixLevels i inBase
    rw [cell] at read
    have equal : levelView u = Wt.baseV.levels[i]'inBase := by simpa using read
    rw [equal]
    exact decodeLevel_ext sectionExtends (baseDecode i inBase)
  · exact suffixDecode i (Nat.le_of_not_lt inPrefix) within u cell

private theorem writerExtendedPools {fp : U64} {source : U64 × U64} {c : U64}
    {sections : List (List U8)} {B : ByteArray} {dir : Directory}
    {base sbW sbB : Slice U8} {baseDir : Directory} {baseImg : alloc.sync.Arc flat.Image}
    {pool4 : snapshot.encode.Pools} {nW0 : U32} {rW0 rB0 : Usize}
    (bytes : B = bytesOfL (streamOf fp source c sections)) (hdd : streamDir c.val sections = dir)
    (h20 : sections.length = 20) (hmax : (streamOf fp source c sections).length ≤ Usize.max)
    (loaded : Loaded base baseDir baseImg)
    (hsbW : flat.Image.section_bytes (alloc.sync.Arc.deref baseImg) flat.WORDS = Result.ok sbW)
    (hsbB : flat.Image.section_bytes (alloc.sync.Arc.deref baseImg) flat.BYTES = Result.ok sbB)
    (hrW0 : flat.Image.records (alloc.sync.Arc.deref baseImg) flat.WORDS = Result.ok rW0)
    (hrB0 : flat.Image.records (alloc.sync.Arc.deref baseImg) flat.BYTES = Result.ok rB0)
    (hnW0 : snapshot.encode.narrow rW0 = Result.ok nW0)
    (hpe : PoolExt (snapshot.encode.Pools.mk nW0 (UScalar.cast UScalarTy.U64 rB0)
      (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U8)) pool4)
    (hsec9 : sections.getD (WORDS - 1) List.nil = sbW.val ++ leBytes32 pool4.words.val)
    (hsec10 : sections.getD (BYTES - 1) List.nil = sbB.val ++ pool4.bytes.val) :
    ∃ baseWords : Slice U32,
      PoolReads B dir (wordsN baseWords.val ++ wordsN pool4.words.val) (bytesN sbB.val ++ bytesN pool4.bytes.val) ∧
      PoolIn (wordsN baseWords.val ++ wordsN pool4.words.val) (bytesN sbB.val ++ bytesN pool4.bytes.val) pool4 ∧
      BasePoolsPrefix baseImg (wordsN baseWords.val ++ wordsN pool4.words.val)
        (bytesN sbB.val ++ bytesN pool4.bytes.val) ∧
      SectionExtends (bytesOf base) baseDir B dir BYTES := by
  -- Pools: the base's WORDS and BYTES followed by the appended pool
  obtain ⟨hbSW, hbnW, hsbWl⟩ := base_section_of loaded (sec := flat.WORDS)
    (by rw [sec_WORDS_val]; decide) (by rw [sec_WORDS_val]; decide) hsbW hrW0
  obtain ⟨hbSB, hbnB, hsbBl⟩ := base_section_of loaded (sec := flat.BYTES)
    (by rw [sec_BYTES_val]; decide) (by rw [sec_BYTES_val]; decide) hsbB hrB0
  rw [sec_WORDS_val] at hbSW hbnW hsbWl
  rw [sec_BYTES_val] at hbSB hbnB hsbBl
  obtain ⟨-, -, hW3, hW4, -⟩ := base_image_reads loaded (sec := flat.WORDS)
    (by rw [sec_WORDS_val]; decide) (by rw [sec_WORDS_val]; decide)
  obtain ⟨wsW, hwsW⟩ := hW3 (by rw [sec_WORDS_val]; decide)
  have hwsWl := base_u32s_length hsbW hwsW
  have hwsWr := hW4 wsW hwsW
  rw [sec_WORDS_val] at hwsWr
  have hdivW : (sections.getD (WORDS - 1) List.nil).length % widths.getD (WORDS - 1) 0 = 0 := by
    rw [hsec9, List.length_append, ← hwsWl, leBytes32_length]; simp [WORDS, widths]
  have hnSW : sectionBytes B dir WORDS = some (bytesN sbW.val ++ bytesN (leBytes32 pool4.words.val)) := by
    have h := sectionBytes_sec (id := WORDS) h20 hmax (by decide) (by decide) hdivW
    rw [hsec9] at h
    rw [bytes, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hdivBy : (sections.getD (BYTES - 1) List.nil).length % widths.getD (BYTES - 1) 0 = 0 := by
    simp [BYTES, widths, Nat.mod_one]
  have hnSB : sectionBytes B dir BYTES = some (bytesN sbB.val ++ bytesN pool4.bytes.val) := by
    have h := sectionBytes_sec (id := BYTES) h20 hmax (by decide) (by decide) hdivBy
    rw [hsec10] at h
    rw [bytes, ← hdd, h, bytesN, bytesN, bytesN, List.map_append]
  have hreads : PoolReads B dir (wordsN wsW.val ++ wordsN pool4.words.val)
      (bytesN sbB.val ++ bytesN pool4.bytes.val) := by
    refine poolReads_of_sections (fun j hj => ?_) ?_ hnSB
    · by_cases hjw : j < wsW.val.length
      · have e := hwsWr j hjw
        rw [List.getElem_append_left (by simp [wordsN]; exact hjw)]
        simp only [wordsN, List.getElem_map]
        unfold u32At at e ⊢
        rw [wordAt_prefix hbSW hnSW (by simp only [bytesN, List.length_map]; omega)]
        exact e
      · have hj2 : j - wsW.val.length < pool4.words.val.length := by
          simp [wordsN] at hj; omega
        have e := u32At_sec_suffix h20 hmax (id := WORDS) (by decide) (by decide) hsec9
          (k := wsW.val.length) (by omega) (by rw [← hsec9]; exact hdivW) hj2
        rw [Nat.add_sub_cancel' (by omega)] at e
        rw [List.getElem_append_right (by simp [wordsN]; omega)]
        simp only [wordsN, List.getElem_map, List.length_map]
        rw [bytes, ← hdd]; exact e
    · have hlen := congrArg List.length (sectionBytes_eq hnSW).1
      simp only [List.length_append, List.length_map, List.length_range, bytesN, leBytes32_length] at hlen
      simp only [List.length_append, wordsN, List.length_map]; omega
  have hcB0 : (UScalar.cast UScalarTy.U64 rB0).val = rB0.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    exact lt_of_lt_of_le rB0.hBounds (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]))
  have hin4 : PoolIn (wordsN wsW.val ++ wordsN pool4.words.val)
      (bytesN sbB.val ++ bytesN pool4.bytes.val) pool4 := by
    have hwb : pool4.words_base.val = (wordsN wsW.val).length := by
      rw [hpe.1, narrow_val hnW0, hbnW]
      simp only [wordsN, List.length_map]
      simp [widths] at hsbWl; omega
    have hbb : pool4.bytes_base.val = (bytesN sbB.val).length := by
      rw [hpe.2.1]
      change (UScalar.cast UScalarTy.U64 rB0).val = _
      rw [hcB0, hbnB]
      simp only [bytesN, List.length_map]
      simp [widths] at hsbBl; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwb, List.drop_left]
    · rw [hbb, List.drop_left]
    · rw [hwb]; simp
    · rw [hbb]; simp
  have hbpp : BasePoolsPrefix baseImg (wordsN wsW.val ++ wordsN pool4.words.val)
      (bytesN sbB.val ++ bytesN pool4.bytes.val) :=
    ⟨wsW, sbB, hwsW, hsbB, List.prefix_append _ _, List.prefix_append _ _⟩
  have hxB : SectionExtends (bytesOf base) baseDir B dir BYTES := ⟨_, _, hbSB, hnSB⟩
  exact ⟨wsW, hreads, hin4, hbpp, hxB⟩

private theorem extendingWriterReadback (hDecode : PackedDecodeRoundTripSpec) (hTable : StorageTableSpec)
  (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (bootstrapBytes : List U8)
  (source : U64 × U64) {fp : U64} (boot : Bool) (reg : Option RegistryProjection) (hok : WriterStoreOK input)
  (fnames fbounds lh : alloc.vec.Vec U32) (tn : Usize) (htnVal : ↑tn = arenaLen input.env.names)
  (nh dh : alloc.vec.Vec U32) (pool4 : snapshot.encode.Pools) (idx : alloc.vec.Vec U32) (sbB : Slice U8)
  (nodeCount nameCount : U32) (hnodeCountVal : ↑nodeCount = arenaLen input.t.scope.packed)
  (hnameCountVal : ↑nameCount = arenaLen input.env.names) (ltbl : alloc.vec.Vec U64)
  (hltbl : storage.table lh.deref = Result.ok ltbl) (ntbl : alloc.vec.Vec U64) (hntbl : storage.table nh.deref = Result.ok ntbl)
  (dtbl : alloc.vec.Vec U64) (hdtbl : storage.table dh.deref = Result.ok dtbl) (fnPairs : List (Nat × Nat))
  (hfnLen : fnames.val.length = 2 * fnPairs.length)
  (hfnGet :
    ∀ (k : Nat) (hk : k < fnPairs.length) (h0 : 2 * k < fnames.val.length) (h1 : 2 * k + 1 < fnames.val.length),
      (fnames.val[2 * k]'h0).val = (fnPairs[k]'hk).1 ∧ (fnames.val[2 * k + 1]'h1).val = (fnPairs[k]'hk).2)
  (hfnPerm :
    fnPairs.Perm
      (List.filterMap
        (fun i =>
          match termCell input.t.scope i with
          | some (expr_ast.Node.Free v) => some (↑v, i)
          | _ => none)
        (List.range (arenaLen input.t.scope.packed))))
  (fbPairs : List (Nat × Nat)) (hfbLen : fbounds.val.length = 2 * fbPairs.length)
  (hfbGet :
    ∀ (k : Nat) (hk : k < fbPairs.length) (h0 : 2 * k < fbounds.val.length) (h1 : 2 * k + 1 < fbounds.val.length),
      (fbounds.val[2 * k]'h0).val = (fbPairs[k]'hk).1 ∧ (fbounds.val[2 * k + 1]'h1).val = (fbPairs[k]'hk).2)
  (hfbOK : freeBoundsOK (arenaLen input.t.scope.packed) fbPairs = true)
  (hfbMem :
    ∀ i < arenaLen input.t.scope.packed,
      ∀ (p : scope_backend.PackedNode) (e f : U32),
        ↑e = i →
          arenaCell input.t.scope.packed i = some p →
            ¬Terms.inlineFree p < scope_backend.FREE_SAT →
              input.t.scope.free_bound_lookup e = Result.ok (some f) → (i, ↑f) ∈ fbPairs)
  (hlhLen : lh.val.length = arenaLen input.t.u.levels)
  (hlhHash :
    ∀ (i : Nat) (hi : i < lh.val.length) (u : level_ast.Univ),
      arenaCell input.t.u.levels i = some u → (lh.val[i]'hi).val = levelHash (levelView u))
  (hnhLen : nh.val.length = ↑tn) (hdhLen : dh.val.length = ↑tn)
  (hnhHash :
    ∀ (i : Nat) (hi : i < nh.val.length) (k : env.NameKey) (kv : KeyView Nat),
      arenaCell input.env.name_keys i = some k → keyView k = some kv → (nh.val[i]'hi).val = keyHash kv)
  (hdhHash :
    ∀ (i : Nat) (hi : i < dh.val.length) (s : alloc.sync.Arc Str) (ds : String),
      arenaCell input.env.names i = some s → displayView s = some ds → (dh.val[i]'hi).val = strHash ds)
  (es : List (U32 × env.Decl)) (recs : List (List U32)) (hasc : List.Pairwise (fun a b => ↑a.1 < ↑b.1) es)
  (hesMem : ∀ (k : U32) (d : env.Decl), (k, d) ∈ es ↔ lookupDeclInMap input.env.decls k = Result.ok (some d))
  (habsent : ∀ (k : U32), (∀ (d : env.Decl), (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none)
  (hrl : recs.length = es.length) (hl8 : ∀ r ∈ recs, r.length = 8)
  (hidxA : wordsN ↑idx = idxAfter (List.replicate (↑tn) 0) 0 es)
  (hdeclDec :
    ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8),
      PoolReads b dir Wd Bd →
        PoolIn Wd Bd pool4 →
          BasePoolsPrefix baseImg Wd Bd →
            dir.countOf DECLS = recs.length →
              (∀ (i : Nat) (hi : i < recs.length), record b dir DECLS 8 i = some (wordsN (recs[i]'hi))) →
                ∀ (i : Nat) (hi : i < es.length),
                  ∃ row, decodeDecl b dir i = some (↑(es[i]'hi).1, row) ∧ declK row = some (es[i]'hi).2)
  (hintWs htblWs : List U32)
  (hHintsPost :
    ∀ (b : ByteArray) (dir : Directory) (V : ImageProjection),
      dir.countOf PACKED_NODES = ↑nodeCount →
        dir.countOf NAMES = ↑nameCount →
          dir.countOf HINTS = hintWs.length / 2 →
            dir.countOf HINT_TABLE = htblWs.length →
              (∀ (j : Nat) (hj : j < hintWs.length), u32At b dir HINTS j = some (hintWs[j]'hj).val) →
                (∀ (j : Nat) (hj : j < htblWs.length), u32At b dir HINT_TABLE j = some (htblWs[j]'hj).val) →
                  List.map (fun x => x.bind nodeView) (termList input.t.scope) = List.map some V.nodes.toList →
                    V.keys.size = ↑nameCount →
                      BaseHintTableOK b dir V ∧
                        ∃ ids,
                          hintIds b dir = some ids ∧
                            ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome = true)
  (sections : List (List U8)) (h20 : sections.length = 20) (B : ByteArray)
  (streamBytes : B = bytesOfL (streamOf fp source (u64of input.count.val) sections))
  (hboot :
    match boot, reg with
    | false, none => bootstrapBytes = List.nil
    | true, some R =>
      ∀ (d : Directory) (V : ImageProjection),
        loadDirectory (formatOfWith true source fp) B = Except.ok d →
          WriterRowsWith input (some R) V.rows →
            List.Pairwise (fun a b => a.name < b.name) V.decls.toList →
              d.countOf DECLS = V.decls.size →
                d.countOf NAMES = V.display.size →
                  (∀ row ∈ V.decls, row.name < 2 ^ 32) →
                    (∀ row ∈ V.decls, (declK row).isSome = true) →
                      decodeRegistry (u8ListToUInt8 bootstrapBytes) (d.countOf DECLS) (d.countOf NAMES) = some R ∧
                        RegistryOwnership V R ∧ RegistryLevelsClosed V R
    | _, _ => False)
  (dir : Directory) (hload : loadDirectory (formatOfWith boot source fp) B = Except.ok dir)
  (hmax : (streamOf fp source (u64of ↑input.count) sections).length ≤ Usize.max)
  (hdd : streamDir (↑(u64of ↑input.count)) sections = dir)
  (hdcount : dir.count = ↑input.count) (hsec8 : sections.getD (DECLS - 1) List.nil = leBytes32 recs.flatten)
  (hsec19 : sections.getD (BOOTSTRAP - 1) List.nil = bootstrapBytes)
  (hsec16 : sections.getD (DECL_INDEX - 1) List.nil = leBytes32 ↑idx)
  (hcPacked : dir.countOf PACKED_NODES = arenaLen input.t.scope.packed)
  (hcExtra : dir.countOf EXTRA = arenaLen input.t.scope.extra)
  (hcLA : dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args)
  (hcWM : dir.countOf WIDE_MASKS = arenaLen input.t.scope.wide_masks)
  (hcNats : dir.countOf NATS = arenaLen input.t.scope.nats) (hcStrs : dir.countOf STRS = arenaLen input.t.scope.strs)
  (hcLevels : dir.countOf LEVELS = arenaLen input.t.u.levels) (hcNames : dir.countOf NAMES = ↑tn)
  (hcHints : dir.countOf HINTS = hintWs.length / 2)
  (hu32Hints : ∀ (j : Nat) (hj : j < hintWs.length), u32At B dir HINTS j = some (hintWs[j]'hj).val)
  (hcHtbl : dir.countOf HINT_TABLE = htblWs.length)
  (hu32Htbl : ∀ (j : Nat) (hj : j < htblWs.length), u32At B dir HINT_TABLE j = some (htblWs[j]'hj).val)
  (hcLtbl : dir.countOf LEVEL_TABLE = ltbl.val.length)
  (hu64Ltbl : ∀ (j : Nat) (hj : j < ltbl.val.length), u64At B dir LEVEL_TABLE j = some (ltbl.val[j]'hj).val)
  (hcNtbl : dir.countOf NAME_TABLE = ntbl.val.length)
  (hu64Ntbl : ∀ (j : Nat) (hj : j < ntbl.val.length), u64At B dir NAME_TABLE j = some (ntbl.val[j]'hj).val)
  (hcDtbl : dir.countOf DISPLAY_TABLE = dtbl.val.length)
  (hu64Dtbl : ∀ (j : Nat) (hj : j < dtbl.val.length), u64At B dir DISPLAY_TABLE j = some (dtbl.val[j]'hj).val)
  (hcFNames : dir.countOf FREE_NAMES = fnPairs.length)
  (hu32FNames : ∀ (j : Nat) (hj : j < fnames.val.length), u32At B dir FREE_NAMES j = some (fnames.val[j]'hj).val)
  (hcFBounds : dir.countOf FREE_BOUNDS = fbPairs.length)
  (hu32FBounds : ∀ (j : Nat) (hj : j < fbounds.val.length), u32At B dir FREE_BOUNDS j = some (fbounds.val[j]'hj).val)
  (hpackRec :
    ∀ i < arenaLen input.t.scope.packed,
      ∀ (p : scope_backend.PackedNode) (rw : Std.Array U32 4#usize),
        arenaCell input.t.scope.packed i = some p →
          p.to_raw_words = Result.ok rw → record B dir PACKED_NODES 4 i = some (wordsN ↑rw))
  (hextraRec :
    ∀ i < arenaLen input.t.scope.extra,
      ∀ (pair : Std.Array U32 2#usize),
        arenaCell input.t.scope.extra i = some pair → record B dir EXTRA 2 i = some (wordsN ↑pair))
  (hlaRead :
    ∀ i < arenaLen input.t.scope.level_args,
      ∀ (w : U32), arenaCell input.t.scope.level_args i = some w → u32At B dir LEVEL_ARGS i = some ↑w)
  (hwmRead :
    ∀ i < arenaLen input.t.scope.wide_masks,
      ∀ (w : U64), arenaCell input.t.scope.wide_masks i = some w → u64At B dir WIDE_MASKS i = some ↑w)
  (baseWords : Slice U32)
  (hreads : PoolReads B dir (wordsN ↑baseWords ++ wordsN ↑pool4.words) (bytesN ↑sbB ++ bytesN ↑pool4.bytes))
  (hin4 : PoolIn (wordsN ↑baseWords ++ wordsN ↑pool4.words) (bytesN ↑sbB ++ bytesN ↑pool4.bytes) pool4)
  (hbpp : BasePoolsPrefix baseImg (wordsN ↑baseWords ++ wordsN ↑pool4.words) (bytesN ↑sbB ++ bytesN ↑pool4.bytes))
  (hdecNat :
    ∀ i < arenaLen input.t.scope.nats,
      ∀ (n : alloc.sync.Arc num_bigint.biguint.BigUint),
        arenaCell input.t.scope.nats i = some n → decodeNat B dir i = some n.val)
  (hdecStr :
    ∀ i < arenaLen input.t.scope.strs,
      ∀ (s : alloc.sync.Arc String), arenaCell input.t.scope.strs i = some s → decodeStr B dir i = some s)
  (hdecLvl :
    ∀ i < arenaLen input.t.u.levels,
      ∀ (u : level_ast.Univ), arenaCell input.t.u.levels i = some u → decodeLevel B dir i = some (levelView u))
  (hdecName :
    ∀ i < ↑tn,
      ∀ (cell : env.NameKey) (row : KeyView Nat),
        arenaCell input.env.name_keys i = some cell → keyView cell = some row → decodeName B dir i = some row)
  (hdecDisp :
    ∀ i < ↑tn,
      ∀ (cell : alloc.sync.Arc Str) (row : String),
        arenaCell input.env.names i = some cell → displayView cell = some row → decodeDisplay B dir i = some row) :
  ∃ d V,
    loadDirectory (formatOfWith boot source fp) B = Except.ok d ∧
      decodeProjection (formatOfWith boot source fp) B = some V ∧
        DerivedAgree (formatOfWith boot source fp) B V ∧
          EncoderTablesOK B d V ∧
            WriterRowsWith input reg V.rows ∧ WriterSectionsAgree input B d (u8ListToUInt8 bootstrapBytes) := by
  -- Decode the NATS and STRS arrays, FREE_BOUNDS and FREE_NAMES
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
  obtain ⟨levelsView, hdecAllLvls, hlvlsRows, hlvlLen, levelSource⟩ :=
    writerDecodedLevels input hok hcLevels hdecLvl
  obtain ⟨keysView, displayViewRows, hdecAllKeys, hdecAllDisp, hkeysRows, hdispRows,
    hkeyLen, hdispLen, keySource, displaySource⟩ :=
    writerDecodedNames input hok htnVal hcNames hdecName hdecDisp
  -- Decode DECLS
  have hflen := flatten_length8 recs hl8
  have hdivD : (leBytes32 recs.flatten).length % widths.getD (DECLS - 1) 0 = 0 := by
    rw [leBytes32_length, hflen]; simp [DECLS, widths]; omega
  have hrecD : ∀ i (hi : i < recs.length), record B dir DECLS 8 i = some (wordsN recs[i]) := by
    intro i hi
    unfold record
    rw [streamBytes]
    rw [← hdd, u32Slice_sec h20 hmax (by decide) (by decide) hsec8 hdivD (by rw [hflen]; omega),
      Nat.mul_comm, flatten_record recs hl8 i hi]
  have hcDr : dir.countOf DECLS = recs.length := by
    rw [← hdd, streamDir_count _ _ _ (by decide) (by decide), hsec8, leBytes32_length, hflen]
    simp [DECLS, widths]; omega
  have hcD : dir.countOf DECLS = es.length := hcDr.trans hrl
  have hdecodeD : ∀ i (hi : i < es.length), ∃ row, decodeDecl B dir i = some (es[i].1.val, row) ∧
      declK row = some { es[i].2 with «name» := es[i].1 } := by
    intro i hi
    obtain ⟨row, decoded, declaration⟩ := hdeclDec B dir _ _ hreads hin4 hbpp hcDr hrecD i hi
    have found : lookupDeclInMap input.env.decls es[i].1 = Result.ok (some es[i].2) :=
      (hesMem es[i].1 es[i].2).mp (List.getElem_mem hi)
    have declName := hok.writerInput.keyName es[i].1 es[i].2 found
    have same : { es[i].2 with «name» := es[i].1 } = es[i].2 := by
      rw [← declName]
    exact ⟨row, decoded, same.symm ▸ declaration⟩
  obtain ⟨declPairs, hdecAllDecls, hdeclSize, hdeclK⟩ := writerDeclRows hcD hdecodeD
  let declArr := declPairs.map Prod.snd
  -- Decode PACKED_NODES and Metadata via PackedDecodeRoundTripSpec
  obtain ⟨nodesArr, metaArr, hdecNodes, hdecMeta, hnodesRows, hmetaAgree⟩ :=
    hDecode input B dir keysView displayViewRows levelsView declArr input.count.val reg
      fbPairs hok hcPacked hcExtra hcLA hcWM hcNats hcStrs hpackRec hextraRec hlaRead hwmRead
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
  have hasc' : (es.map fun e => e.1.val).Pairwise (· < ·) := List.pairwise_map.mpr hasc
  have hdeclsAsc : V.decls.toList.Pairwise (fun left right => left.name < right.name) :=
    writerDeclOrder hdeclSize hasc' (fun i hi => (hdeclK i hi).2)
  have hlook : ∀ k, (∀ d, (k, d) ∈ es → lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
      ((∀ d, (k, d) ∉ es) → lookupDeclInMap input.env.decls k = Result.ok none) :=
    fun k => ⟨fun d member => (hesMem k d).mp member, habsent k⟩
  have hdeclEq := writerDeclLookup input hok hdeclSize hlook hdeclK
  have hrows : WriterRowsWith input reg V.rows :=
    ⟨hkeysRows, hdispRows, hlvlsRows, hnodesRows, hdeclEq, rfl, rfl⟩
  -- Bootstrap section decode + RegistryOwnership/RegistryLevelsClosed
  have hbootSec : sectionBytes B dir BOOTSTRAP = some (u8ListToUInt8 bootstrapBytes) := by
    rw [streamBytes, ← hdd, ← bytesN_eq_u8ListToUInt8]
    have hdivB : (sections.getD (BOOTSTRAP - 1) List.nil).length % widths.getD (BOOTSTRAP - 1) 0 = 0 := by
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
  have indexWords : wordsN idx.val = idxAfter (List.replicate tn.val 0) 0 es := hidxA
  have indexLength : idx.val.length = tn.val := by
    simpa only [wordsN, List.length_map, idxAfter_length, List.length_replicate]
      using congrArg List.length indexWords
  obtain ⟨hcI, indexRead, -⟩ := writtenSection32 streamBytes
    hdd h20 hmax (by decide) (by decide) hsec16 (stride := 1) rfl (by decide)
    (by simpa only [Nat.one_mul] using indexLength)
  have nameBounds : ∀ e ∈ es, e.1.val < tn.val := fun e member =>
    htnVal.symm ▸ hok.declNames e.1 e.2 ((hesMem _ _).mp member)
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
    ⟨hcPacked, hcExtra, hcLA, hcWM, hcNats, hcStrs, hcLevels, hcNames.trans htnVal,
     hpackRec, hextraRec, hlaRead, hwmRead, hdecNat, hdecStr, hbootSec⟩⟩
  refine ⟨⟨dir, hload, hkeysNodup, hlookN, hlookD, hlookL, hdeclsAsc, hdeclBound, hdeclIdx,
    hhintIds, hfreePairwise, fnPairs, hfnPairsDec, hfnAgree⟩, hmetaAgree, hbootDec.2⟩

private theorem extendingWriterFromWrites (hPacked : WritePackedNodesExtendingSpec) (hExtra : WriteExtraExtendingSpec)
  (hLevelArgs : WriteLevelArgsExtendingSpec) (hWideMasks : WriteWideMasksExtendingSpec) (hNats : WriteNatsExtendingSpec)
  (hStrs : WriteStrsExtendingSpec) (hDecode : PackedDecodeRoundTripSpec) (hLevels : WriteLevelsExtendingSpec)
  (hNames : WriteNamesExtendingSpec) (hDecls : WriteDeclsExtendingSpec) (hTable : StorageTableSpec)
  (hHints : WriteHintsExtendingSpec) (hkl : Leap.Statement.SortUnstableByKeyLaw) (hsl : Leap.Statement.SortUnstableByLaw) {W : Type}
  (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink) (input : parse.Input)
  (baseImg : alloc.sync.Arc flat.Image) (bootstrap : Slice U8)
  (sections : Slice (U32 × Array U8 32#usize)) (tailBytes : List U8)
  (source : U64 × U64) (w : W) (val : flat.writer.Writer W)
  {fp : U64} (boot : Bool) (reg : Option RegistryProjection) (hs : SinkFollows wi si abs)
  (hfp : flat.fingerprint = Result.ok fp) (hok : WriterStoreOK input)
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
  (Wt : ExtendingBaseWitness input baseImg) (hbase : ExtendingBaseOK input baseImg) (hx0 : WriterAt abs val List.nil List.nil)
  (rW0 : Usize) (hrW0 : flat.Image.records baseImg flat.WORDS = Result.ok rW0) (nW0 : U32)
  (hnW0 : snapshot.encode.narrow rW0 = Result.ok nW0) (rB0 : Usize) (hrB0 : flat.Image.records baseImg flat.BYTES = Result.ok rB0)
  (x1 : flat.writer.Writer W) (fnames fbounds : alloc.vec.Vec U32)
  (h1 :
    snapshot.encode.write_packed_nodes wi si val input (some baseImg) =
      Result.ok (.Ok (fnames, fbounds), x1))
  (x2 : flat.writer.Writer W)
  (h2 : snapshot.encode.write_extra wi si x1 input (some baseImg) = Result.ok (.Ok (), x2))
  (x3 : flat.writer.Writer W)
  (h3 : snapshot.encode.write_level_args wi si x2 input (some baseImg) = Result.ok (.Ok (), x3))
  (x4 : flat.writer.Writer W)
  (h4 : snapshot.encode.write_wide_masks wi si x3 input (some baseImg) = Result.ok (.Ok (), x4))
  (x5 : flat.writer.Writer W) (pool1 : snapshot.encode.Pools)
  (h5 :
    snapshot.encode.write_nats wi si x4 input (some baseImg)
        { words_base := nW0, bytes_base := UScalar.cast UScalarTy.U64 rB0, words := alloc.vec.Vec.new U32,
          bytes := alloc.vec.Vec.new U8 } =
      Result.ok (.Ok (), x5, pool1))
  (x6 : flat.writer.Writer W) (pool2 : snapshot.encode.Pools)
  (h6 :
    snapshot.encode.write_strs wi si x5 input (some baseImg) pool1 = Result.ok (.Ok (), x6, pool2))
  (x7 : flat.writer.Writer W) (lh : alloc.vec.Vec U32)
  (h7 : snapshot.encode.write_levels wi si x6 input (some baseImg) = Result.ok (.Ok lh, x7)) (tn : Usize)
  (htnVal : tn.val = arenaLen input.env.names) (x8 : flat.writer.Writer W) (pool3 : snapshot.encode.Pools)
  (nh dh : alloc.vec.Vec U32)
  (h8 :
    snapshot.encode.write_names wi si x7 input (some baseImg) pool2 tn =
      Result.ok (.Ok (nh, dh), x8, pool3))
  (x9 : flat.writer.Writer W) (pool4 : snapshot.encode.Pools) (idx : alloc.vec.Vec U32)
  (h9 :
    snapshot.encode.write_decls wi si x8 input (some baseImg) pool3 tn = Result.ok (.Ok idx, x9, pool4))
  (sbW : Slice U8) (hsbW : flat.Image.section_bytes baseImg flat.WORDS = Result.ok sbW) (xW : flat.writer.Writer W)
  (hWput : flat.writer.Writer.put wi si x9 flat.WORDS sbW = Result.ok (.Ok (), xW))
  (x10 : flat.writer.Writer W)
  (h10 : flat.writer.Writer.u32s wi si xW flat.WORDS pool4.words.deref = Result.ok (.Ok (), x10))
  (sbB : Slice U8) (hsbB : flat.Image.section_bytes baseImg flat.BYTES = Result.ok sbB) (xB : flat.writer.Writer W)
  (hBput : flat.writer.Writer.put wi si x10 flat.BYTES sbB = Result.ok (.Ok (), xB))
  (x11 : flat.writer.Writer W)
  (h11 : flat.writer.Writer.put wi si xB flat.BYTES pool4.bytes.deref = Result.ok (.Ok (), x11))
  (nodeCount nameCount : U32)
  (hnodeCountVal : nodeCount.val = arenaLen input.t.scope.packed) (hnameCountVal : nameCount.val = arenaLen input.env.names)
  (totalKeys : U32) (htotVal : totalKeys.val = hintKeys nodeCount.val nameCount.val) (x12 : flat.writer.Writer W)
  (h12 :
    snapshot.encode.write_hints_extending wi si x11 input baseImg.deref nodeCount nameCount totalKeys =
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
  -- Section specs
  obtain ⟨d1, c1, n1, packedWs, hx1, hBA1, hn1, hpl, hpRaw, ⟨fnPairs, hfnLen, hfnGet, hfnPerm⟩,
    ⟨fbPairs, hfbLen, hfbGet, hfbOK, hfbMem⟩⟩ :=
    hPacked wi si abs input baseImg val x1 fnames fbounds hs hok hbase h1 _ _ hx0
  obtain ⟨d2, c2, n2, extraWs, hx2, hBA2, hn2, hel, heGet⟩ :=
    hExtra wi si abs input baseImg x1 x2 hs hok hbase h2 _ _ hx1
  obtain ⟨d3, c3, n3, laWs, hx3, hBA3, hn3, hlal, hlaGet⟩ :=
    hLevelArgs wi si abs input baseImg x2 x3 hs hok hbase h3 _ _ hx2
  obtain ⟨d4, c4, n4, wmWs, hx4, hBA4, hn4, hwml, hwmGet⟩ :=
    hWideMasks wi si abs input baseImg x3 x4 hs hok hbase h4 _ _ hx3
  obtain ⟨hpe5, hNatsW⟩ := hNats wi si abs input baseImg x4 x5 _ pool1 hs hok hbase h5
  obtain ⟨d5, c5, n5, natWs, hx5, hBA5, hn5, hnatl, hnatDec⟩ := hNatsW _ _ hx4
  obtain ⟨hpe6, hStrsW⟩ := hStrs wi si abs input baseImg x5 x6 pool1 pool2 hs hok hbase h6
  obtain ⟨d6, c6, n6, strWs, hx6, hBA6, hn6, hstrl, hstrDec⟩ := hStrsW _ _ hx5
  obtain ⟨hlhLen, hlhHash, hLevelsW⟩ := hLevels wi si abs input baseImg x6 x7 lh hs hok hbase h7
  obtain ⟨d7, c7, n7, lvlWs, hx7, hBA7, hn7, hlvll, hlvlDec⟩ := hLevelsW _ _ hx6
  obtain ⟨hpe8, hnhLen, hdhLen, hnhHash, hdhHash, hNamesW⟩ :=
    hNames wi si abs input baseImg x7 x8 pool2 pool3 tn nh dh hs hok hbase htnVal h8
  obtain ⟨d8, c8, n8, nmWs, hx8, hBA8, hn8, hnml, hnmDec⟩ := hNamesW _ _ hx7
  obtain ⟨hpe9, hDeclsW⟩ := hDecls wi si abs input baseImg x8 x9 pool3 pool4 tn idx hsl hs hok hbase htnVal h9
  obtain ⟨d9, c9, es, recs, hx9, -, hv9, hs9, hasc, hesMem, habsent, hrl, hl8, hidxA, hdeclDec⟩ := hDeclsW _ _ hx8
  obtain ⟨dW, cW, hxW, -, -, hvW⟩ := put_view hs hx9 hWput
  obtain ⟨d10, c10, hx10, -, -, hv10⟩ := u32s_view hs hxW h10
  obtain ⟨dB, cB, hxB, -, -, hvB⟩ := put_view hs hx10 hBput
  obtain ⟨d11, c11, hx11, -, -, hv11⟩ := put_view hs hxB h11
  obtain ⟨d12, c12, hintWs, htblWs, hx12, _, hv12, hs12a, hs12b, hhintEven, hhtblLen, hHintsPost⟩ :=
    hHints wi si abs input baseImg x11 x12 nodeCount nameCount totalKeys hkl hs hok hbase hnodeCountVal
      hnameCountVal htotVal h12 _ _ hx11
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
  -- Base sections appended by the first eight writers
  obtain ⟨sb1, rn1, hsb1, hrn1, hrn1v, -, hv1, hs1⟩ := hBA1
  rw [show flat.PACKED_NODES.val = PACKED_NODES from sec_PACKED_NODES_val] at hv1 hs1
  rw [List.append_assoc] at hs1
  obtain ⟨sb2, rn2, hsb2, hrn2, hrn2v, -, hv2, hs2⟩ := hBA2
  rw [show flat.EXTRA.val = EXTRA from sec_EXTRA_val] at hv2 hs2
  rw [List.append_assoc] at hs2
  obtain ⟨sb3, rn3, hsb3, hrn3, hrn3v, -, hv3, hs3⟩ := hBA3
  rw [show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val] at hv3 hs3
  rw [List.append_assoc] at hs3
  obtain ⟨sb4, rn4, hsb4, hrn4, hrn4v, -, hv4, hs4⟩ := hBA4
  rw [show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val] at hv4 hs4
  rw [List.append_assoc] at hs4
  obtain ⟨sb5, rn5, hsb5, hrn5, hrn5v, -, hv5, hs5⟩ := hBA5
  rw [show flat.NATS.val = NATS from sec_NATS_val] at hv5 hs5
  rw [List.append_assoc] at hs5
  obtain ⟨sb6, rn6, hsb6, hrn6, hrn6v, -, hv6, hs6⟩ := hBA6
  rw [show flat.STRS.val = STRS from sec_STRS_val] at hv6 hs6
  rw [List.append_assoc] at hs6
  obtain ⟨sb7, rn7, hsb7, hrn7, hrn7v, -, hv7, hs7⟩ := hBA7
  rw [show flat.LEVELS.val = LEVELS from sec_LEVELS_val] at hv7 hs7
  rw [List.append_assoc] at hs7
  obtain ⟨sb8, rn8, hsb8, hrn8, hrn8v, -, hv8, hs8⟩ := hBA8
  rw [show flat.NAMES.val = NAMES from sec_NAMES_val] at hv8 hs8
  rw [List.append_assoc] at hs8
  have declsWrite : ∀ j, secView d9 c9 j =
      if j = flat.DECLS.val - 1 then secView d8 c8 j ++ leBytes32 recs.flatten else secView d8 c8 j := by
    intro j
    rw [show flat.DECLS.val = DECLS from sec_DECLS_val]
    by_cases atDecls : j = DECLS - 1
    · subst j
      rw [ite_eq_left rfl]
      exact hs9
    · rw [ite_eq_right atDecls]
      exact hv9 j atDecls
  have wordsWrite : ∀ j, secView d10 c10 j =
      if j = flat.WORDS.val - 1 then secView d9 c9 j ++ (sbW.val ++ leBytes32 pool4.words.val)
        else secView d9 c9 j := by
    intro j
    rw [hv10 j, hvW j]
    by_cases atWords : j = flat.WORDS.val - 1
    · rw [ite_eq_left atWords, ite_eq_left atWords, ite_eq_left atWords, List.append_assoc, vec_deref_val]
    · rw [ite_eq_right atWords, ite_eq_right atWords, ite_eq_right atWords]
  have bytesWrite : ∀ j, secView d11 c11 j =
      if j = flat.BYTES.val - 1 then secView d10 c10 j ++ (sbB.val ++ pool4.bytes.val)
        else secView d10 c10 j := by
    intro j
    rw [hv11 j, hvB j]
    by_cases atBytes : j = flat.BYTES.val - 1
    · rw [ite_eq_left atBytes, ite_eq_left atBytes, ite_eq_left atBytes, List.append_assoc, vec_deref_val]
    · rw [ite_eq_right atBytes, ite_eq_right atBytes, ite_eq_right atBytes]
  have hsec : ∀ j, j < 20 → (closedSecs dF cF).getD j List.nil = secView dF cF j :=
    fun j hj => closedSecs_getD hxF.le hj
  obtain ⟨hsec0, hsec1, hsec2, hsec3, hsec4, hsec5, hsec6, hsec7, hsec8, hsec9, hsec10, hsec11, hsec12,
    hsec13, hsec14, hsec15, hsec16, hsec17, hsec18, hsec19⟩ :=
    writtenSections hv1 hs1 hv2 hs2 hv3 hs3 hv4 hs4 hv5 hs5 hv6 hs6 hv7 hs7 hv8 hs8
      declsWrite wordsWrite bytesWrite hv12 hs12a hs12b hv13 hv14 hv15 hv16 hv17 hv18 hv19 hsec
  simp only [vec_deref_val] at hsec13 hsec14 hsec15 hsec16 hsec17 hsec18
  have streamBytes := hBdef.trans (congrArg bytesOfL hb)
  obtain ⟨hbS1, hbn1, hsb1l, hdiv1, hnS1, hcPacked⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.PACKED_NODES.val = PACKED_NODES from sec_PACKED_NODES_val) (by decide) (by decide)
      hsb1 hrn1 hrn1v hsec0 (stride := 16) rfl (by decide)
      (by rw [leBytes32_length, hpl, ← Nat.mul_assoc]) hn1
  obtain ⟨hbS2, hbn2, hsb2l, hdiv2, hnS2, hcExtra⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.EXTRA.val = EXTRA from sec_EXTRA_val) (by decide) (by decide)
      hsb2 hrn2 hrn2v hsec1 (stride := 8) rfl (by decide)
      (by rw [leBytes32_length, hel, ← Nat.mul_assoc]) hn2
  obtain ⟨hbS3, hbn3, hsb3l, hdiv3, hnS3, hcLA⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.LEVEL_ARGS.val = LEVEL_ARGS from sec_LEVEL_ARGS_val) (by decide) (by decide)
      hsb3 hrn3 hrn3v hsec2 (stride := 4) rfl (by decide)
      (by rw [leBytes32_length, hlal]) hn3
  obtain ⟨hbS4, hbn4, hsb4l, hdiv4, hnS4, hcWM⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.WIDE_MASKS.val = WIDE_MASKS from sec_WIDE_MASKS_val) (by decide) (by decide)
      hsb4 hrn4 hrn4v hsec3 (stride := 8) rfl (by decide)
      (by rw [leBytes64_length, hwml]) hn4
  obtain ⟨hbS5, hbn5, hsb5l, hdiv5, hnS5, hcNats⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.NATS.val = NATS from sec_NATS_val) (by decide) (by decide)
      hsb5 hrn5 hrn5v hsec4 (stride := 12) rfl (by decide)
      (by rw [leBytes32_length, hnatl, ← Nat.mul_assoc]) hn5
  obtain ⟨hbS6, hbn6, hsb6l, hdiv6, hnS6, hcStrs⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.STRS.val = STRS from sec_STRS_val) (by decide) (by decide)
      hsb6 hrn6 hrn6v hsec5 (stride := 12) rfl (by decide)
      (by rw [leBytes32_length, hstrl, ← Nat.mul_assoc]) hn6
  obtain ⟨hbS7, hbn7, hsb7l, hdiv7, hnS7, hcLevels⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.LEVELS.val = LEVELS from sec_LEVELS_val) (by decide) (by decide)
      hsb7 hrn7 hrn7v hsec6 (stride := 12) rfl (by decide)
      (by rw [leBytes32_length, hlvll, ← Nat.mul_assoc]) hn7
  obtain ⟨hbS8, hbn8, hsb8l, hdiv8, hnS8, hcNames⟩ :=
    writerExtendedSectionFromBase streamBytes hdd h20 hmax Wt.loaded
      (show flat.NAMES.val = NAMES from sec_NAMES_val) (by decide) (by decide)
      hsb8 hrn8 hrn8v hsec7 (stride := 32) rfl (by decide)
      (by rw [leBytes32_length, hnml, ← Nat.mul_assoc]) hn8
  obtain ⟨hcHints, hu32Hints, -⟩ :=
    writtenSection32 streamBytes hdd h20 hmax (by decide) (by decide) hsec11 (count := hintWs.length / 2) (stride := 2) rfl
      (by decide) (by omega)
  obtain ⟨hcHtbl, hu32Htbl, -⟩ :=
    writtenSection32 streamBytes hdd h20 hmax (by decide) (by decide) hsec12 (count := htblWs.length) (stride := 1) rfl
      (by decide) (by rw [Nat.one_mul])
  obtain ⟨hcLtbl, hu64Ltbl⟩ :=
    writtenSection64 streamBytes hdd h20 hmax (by decide) (by decide) hsec13 rfl
  obtain ⟨hcNtbl, hu64Ntbl⟩ :=
    writtenSection64 streamBytes hdd h20 hmax (by decide) (by decide) hsec14 rfl
  obtain ⟨hcDtbl, hu64Dtbl⟩ :=
    writtenSection64 streamBytes hdd h20 hmax (by decide) (by decide) hsec15 rfl
  obtain ⟨hcFNames, hu32FNames, -⟩ :=
    writtenSection32 streamBytes hdd h20 hmax (by decide) (by decide) hsec17 (stride := 2) rfl
      (by decide) hfnLen
  obtain ⟨hcFBounds, hu32FBounds, -⟩ :=
    writtenSection32 streamBytes hdd h20 hmax (by decide) (by decide) hsec18 (stride := 2) rfl
      (by decide) hfbLen
  -- The base projection, read through the base directory
  obtain ⟨mappedB, fB, hobsB, hdB, himgB⟩ := Wt.loaded
  obtain ⟨dV, hdV, hVkeys, hVdisp, hVlv⟩ := decodeProjection_rows Wt.decoded
  cases loadDirectory_det hdV hdB
  obtain ⟨hbLvSize, hbLv⟩ := decodeAll_at hVlv
  obtain ⟨hbKSize, hbK⟩ := decodeAll_at hVkeys
  obtain ⟨hbDSize, hbD⟩ := decodeAll_at hVdisp
  -- Appended records of the eight base-prefixed sections
  have hpackRec : ∀ i (hi : i < arenaLen input.t.scope.packed) (p : scope_backend.PackedNode)
      (rw : Array U32 4#usize),
      arenaCell input.t.scope.packed i = some p →
      scope_backend.PackedNode.to_raw_words p = Result.ok rw →
      record B dir PACKED_NODES 4 i = some (wordsN rw.val) := by
    intro i hi p rw hp hrw
    by_cases hni : i < n1
    · exact record_prefix hbS1 hnS1 (Wt.prefixPacked i (hbn1 ▸ hni) p rw hp hrw)
    · obtain ⟨rw', hrw', hdrop⟩ := hpRaw i p (by omega) hi hp
      rw [hrw] at hrw'; cases Result.ok_injective hrw'
      rw [← hdrop]
      exact writerRecordSuffix streamBytes hdd h20 hmax (by decide) (by decide) hsec0 hdiv1 rfl
        (by rw [hsb1l]) hpl i (Nat.le_of_not_lt hni) hi
  have hextraRec : ∀ i (hi : i < arenaLen input.t.scope.extra) (pair : Array U32 2#usize),
      arenaCell input.t.scope.extra i = some pair →
      record B dir EXTRA 2 i = some (wordsN pair.val) := by
    intro i hi pair hp
    by_cases hni : i < n2
    · exact record_prefix hbS2 hnS2 (Wt.prefixExtra i (hbn2 ▸ hni) pair hp)
    · rw [← heGet i pair (Nat.le_of_not_lt hni) hi hp]
      exact writerRecordSuffix streamBytes hdd h20 hmax (by decide) (by decide) hsec1 hdiv2 rfl
        (by rw [hsb2l]) hel i (Nat.le_of_not_lt hni) hi
  obtain ⟨laPrefix, laSuffix⟩ := writerWord32Extension streamBytes hdd h20 hmax (by decide)
    (by decide) hsec2 hdiv3 hbS3 hnS3
    (n := n3) (by rw [hsb3l, show widths.getD (LEVEL_ARGS - 1) 0 = 4 from rfl, Nat.mul_comm])
  have hlaRead : ∀ i < arenaLen input.t.scope.level_args, ∀ w : U32,
      arenaCell input.t.scope.level_args i = some w → u32At B dir LEVEL_ARGS i = some w.val :=
    writerExtendedWord (fun w : U32 => w.val) laWs hlal laPrefix
      (fun i inside w cell => Wt.prefixLevelArgs i (hbn3 ▸ inside) w cell) laSuffix hlaGet
  obtain ⟨wmPrefix, wmSuffix⟩ := writerWord64Extension streamBytes hdd h20 hmax (by decide)
    (by decide) hsec3 hdiv4 hbS4 hnS4
    (n := n4) (by rw [hsb4l, show widths.getD (WIDE_MASKS - 1) 0 = 8 from rfl, Nat.mul_comm])
  have hwmRead : ∀ i < arenaLen input.t.scope.wide_masks, ∀ w : U64,
      arenaCell input.t.scope.wide_masks i = some w → u64At B dir WIDE_MASKS i = some w.val :=
    writerExtendedWord (fun w : U64 => w.val) wmWs hwml wmPrefix
      (fun i inside w cell => Wt.prefixWideMasks i (hbn4 ▸ inside) w cell) wmSuffix hwmGet
  have poolGrowth := ((hpe5.trans hpe6).trans hpe8).trans hpe9
  obtain ⟨baseWords, hreads, hin4, hbpp, hxB⟩ :=
    writerExtendedPools streamBytes hdd h20 hmax Wt.loaded hsbW hsbB hrW0 hrB0 hnW0 poolGrowth hsec9 hsec10
  have hin3 := hin4.of_ext hpe9
  have hin2 := hin3.of_ext hpe8
  have hin1 := hin2.of_ext hpe6
  -- Decode NATS, STRS, LEVELS and NAMES: base records through the base image, the rest appended
  have hdecNat : ∀ i (_ : i < arenaLen input.t.scope.nats) (n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint),
      arenaCell input.t.scope.nats i = some n → decodeNat B dir i = some n.val := by
    intro i hi nv hnv
    by_cases hni : i < n5
    · exact decodeNat_ext ⟨_, _, hbS5, hnS5⟩ hxB
        (Wt.prefixNats i (hbn5 ▸ hni) nv hnv)
    · refine hnatDec B dir _ _ hreads hin1 hcNats (fun i hni hi => ?_) i nv (by omega) hi hnv
      exact writerRecordSuffix streamBytes hdd h20 hmax (by decide) (by decide) hsec4 hdiv5 rfl
        (by rw [hsb5l]) hnatl i hni hi
  have hdecStr : ∀ i (_ : i < arenaLen input.t.scope.strs) (s : alloc.sync.Arc String),
      arenaCell input.t.scope.strs i = some s → decodeStr B dir i = some s := by
    intro i hi sv hsv
    by_cases hni : i < n6
    · exact decodeStr_ext ⟨_, _, hbS6, hnS6⟩ hxB
        (Wt.prefixStrs i (hbn6 ▸ hni) sv hsv)
    · refine hstrDec B dir _ _ hreads hin2 hcStrs (fun i hni hi => ?_) i sv (by omega) hi hsv
      exact writerRecordSuffix streamBytes hdd h20 hmax (by decide) (by decide) hsec5 hdiv6 rfl
        (by rw [hsb6l]) hstrl i hni hi
  have hdecLvl : ∀ i, i < arenaLen input.t.u.levels → ∀ u : level_ast.Univ,
      arenaCell input.t.u.levels i = some u → decodeLevel B dir i = some (levelView u) :=
    writerExtendedLevel Wt (hbLvSize.trans hbn7.symm) ⟨_, _, hbS7, hnS7⟩ hbLv
      (fun i after within u cell => hlvlDec B dir hcLevels
        (fun j lo hi => writerRecordSuffix streamBytes hdd h20 hmax (by decide) (by decide)
          hsec6 hdiv7 rfl (by rw [hsb7l]) hlvll j lo hi) i u after within cell)
  obtain ⟨hdecNameS, hdecDispS⟩ := hnmDec B dir _ _ hreads hin3 hcNames
    (fun i after within => writerRecordSuffix streamBytes hdd h20 hmax (by decide) (by decide)
      hsec7 hdiv8 rfl (by rw [hsb8l]) hnml i after within)
  have nameSection : SectionExtends (bytesOf Wt.all) Wt.baseDir B dir NAMES := ⟨_, _, hbS8, hnS8⟩
  have hdecName :=
    writerExtendedNameRow (hbKSize.trans hbn8.symm) Wt.prefixKeys hbK
      (fun i row => decodeName_ext (i := i) (v := row) nameSection hxB)
      (fun i after within cell row => hdecNameS i cell row after within)
  have hdecDisp :=
    writerExtendedNameRow (hbDSize.trans hbn8.symm) Wt.prefixDisplay hbD
      (fun i row => decodeDisplay_ext (i := i) (v := row) nameSection hxB)
      (fun i after within cell row => hdecDispS i cell row after within)
  exact extendingWriterReadback hDecode hTable input baseImg (bootstrap.val ++ tailBytes) source boot reg hok fnames fbounds lh tn htnVal nh dh pool4 idx sbB nodeCount nameCount hnodeCountVal
    hnameCountVal ltbl hltbl ntbl hntbl dtbl hdtbl fnPairs hfnLen hfnGet hfnPerm fbPairs hfbLen hfbGet
    hfbOK hfbMem hlhLen hlhHash hnhLen hdhLen hnhHash hdhHash es recs hasc hesMem habsent hrl hl8 hidxA
    hdeclDec hintWs htblWs hHintsPost (closedSecs dF cF) h20 B streamBytes hboot dir hload hmax hdd hdcount hsec8
    hsec19 hsec16 hcPacked hcExtra hcLA hcWM hcNats hcStrs hcLevels hcNames hcHints hu32Hints hcHtbl
    hu32Htbl hcLtbl hu64Ltbl hcNtbl hu64Ntbl hcDtbl hu64Dtbl hcFNames hu32FNames hcFBounds hu32FBounds
    hpackRec hextraRec hlaRead hwmRead baseWords hreads hin4 hbpp hdecNat hdecStr hdecLvl hdecName
    hdecDisp

/-- `ExtendingWriterDecodes` from the extending section specs, the shared `PackedDecodeRoundTripSpec`
and `StorageTableSpec`, and `base_image_reads`: each section's base bytes decode through the base
directory to the witness's `baseV`, which agrees with the input's arena prefixes
(`ExtendingBaseWitness.prefix*`), and the suffix records decode to the rest. -/
theorem extending_writer_decodes_of_sections
    (hPacked : WritePackedNodesExtendingSpec) (hExtra : WriteExtraExtendingSpec)
    (hLevelArgs : WriteLevelArgsExtendingSpec) (hWideMasks : WriteWideMasksExtendingSpec)
    (hNats : WriteNatsExtendingSpec) (hStrs : WriteStrsExtendingSpec)
    (hDecode : PackedDecodeRoundTripSpec)
    (hLevels : WriteLevelsExtendingSpec) (hNames : WriteNamesExtendingSpec)
    (hDecls : WriteDeclsExtendingSpec) (hTable : StorageTableSpec)
    (hHints : WriteHintsExtendingSpec) :
    ExtendingWriterDecodes := by
  intro hkl hsl W wi si abs input baseImg bootstrap sections tailBytes source w0 w val fp boot reg hs hfp hok hbase hnew
    hbody hstream hchk hboot
  obtain ⟨Wt⟩ := hbase
  have hbase : ExtendingBaseOK input baseImg := ⟨Wt⟩
  have hx0 := writer_new hs hnew
  unfold encodeBody at hbody
  obtain ⟨pool0, hp0, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hp0
  obtain ⟨rW0, hrW0, hp0⟩ := bind_eq_ok hp0
  obtain ⟨nW0, hnW0, hp0⟩ := bind_eq_ok hp0
  obtain ⟨rB0, hrB0, hp0⟩ := bind_eq_ok hp0
  unfold snapshot.encode.Pools.new at hp0
  cases Result.ok_injective hp0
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
  obtain ⟨sW, hsW, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hsW
  obtain ⟨sbW, hsbW, hsW⟩ := bind_eq_ok hsW
  obtain ⟨⟨rW, xW⟩, hWput, hsW⟩ := bind_eq_ok hsW
  cases rW with
  | Err e => cases Result.ok_injective hsW; exact absurd (Result.ok_injective hbody) (by simp)
  | Ok returned =>
  cases returned
  cases Result.ok_injective hsW
  obtain ⟨⟨r10, x10⟩, h10, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  obtain ⟨⟨⟩, rfl⟩ := writer_successful_result r10 hbody (by intro failure refused; rw [refused]; rfl)
  obtain ⟨sB, hsB, more⟩ := bind_eq_ok hbody
  clear hbody
  have hbody := more
  clear more
  simp only [lift, Std.bind_ok, alloc.sync.Arc.deref] at hsB
  obtain ⟨sbB, hsbB, hsB⟩ := bind_eq_ok hsB
  obtain ⟨⟨rB, xB⟩, hBput, hsB⟩ := bind_eq_ok hsB
  cases rB with
  | Err e => cases Result.ok_injective hsB; exact absurd (Result.ok_injective hbody) (by simp)
  | Ok returned =>
  cases returned
  cases Result.ok_injective hsB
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
  simp only [lift, Std.bind_ok] at hs5
  obtain ⟨⟨r12, x12⟩, h12, hs5⟩ := bind_eq_ok hs5
  cases r12 with
  | Err e =>
    cases Result.ok_injective hs5
    exact absurd (Result.ok_injective hbody) (by simp)
  | Ok returned =>
  cases returned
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
  exact extendingWriterFromWrites hPacked hExtra hLevelArgs hWideMasks hNats hStrs hDecode hLevels
    hNames hDecls hTable hHints hkl hsl wi si abs input baseImg bootstrap sections tailBytes source w val boot reg hs hfp
    hok hstream hchk hboot Wt hbase hx0 rW0 hrW0 nW0 hnW0 rB0 hrB0 x1 fnames fbounds h1 x2 h2 x3 h3 x4 h4 x5
    pool1 h5 x6 pool2 h6 x7 lh h7 tn htnVal x8 pool3 nh dh h8 x9 pool4 idx h9 sbW hsbW xW hWput x10
    h10 sbB hsbB xB hBput x11 h11 nodeCount nameCount hnodeCountVal hnameCountVal totalKeys
    htotVal x12 h12 ltbl hltbl x13 h13 ntbl hntbl x14 h14 dtbl hdtbl x15 h15 x16 h16 x17 h17
    x18 h18 x19 h19 x20 h20s hfin

/-! ### 7. Proof of `writeDeclsExtendingSpec` -/

namespace DeclsExtendingProof


private theorem flatDecode_aligned {α : Type} {width : Usize} {word : Array U8 width → α}
    {bs : List U8} {ws : Slice α} (h : KernelModel.FlatCast.decode word bs = some ws) :
    bs.length % width.val = 0 := by
  unfold KernelModel.FlatCast.decode at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, ne_eq, Decidable.not_not] at hc
    exact hc.2

section decls_extending

private theorem base_image_u32s_len {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20)
    {ws : Slice U32} (hws : flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) :
    ws.val.length = (d.hi sec.val - d.lo sec.val) / 4 := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hderef : alloc.sync.Arc.deref img = img := rfl
  rw [hderef] at hws
  have h17 : sec.val ≤ sectionCount := h20
  obtain ⟨sb, hsb, hsbv⟩ := spec_eq_ok (section_bytes_spec mapped all hobs hd himg sec h1 h17)
  have hlo : (d.rangeOf sec.val).1 = d.lo sec.val := rfl
  have hhi : (d.rangeOf sec.val).2 = d.hi sec.val := rfl
  rw [hlo, hhi] at hsbv
  have hlohi : d.lo sec.val ≤ d.hi sec.val := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  have hsbl : sb.val.length = d.hi sec.val - d.lo sec.val := by rw [hsbv]; simp [List.slice]; omega
  have hws' := hws
  rw [u32s_eq, hsb, Std.bind_ok] at hws'
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32] at hws'
  have hal : sb.val.length % (4#usize : Usize).val = 0 := by
    split at hws'
    · rename_i xs hx; exact flatDecode_aligned hx
    · simp at hws'
  have h4 : (4#usize : Usize).val = 4 := Usize.ofNatCore_val_eq _
  rw [h4, hsbl] at hal
  obtain ⟨ws', hws'', hlen, -⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg sec h1 h17 hal)
  have hww : ws' = ws := Result.ok_injective (hws''.symm.trans hws)
  subst hww
  exact hlen

theorem decodeProjection_decls {f : ImageFormat} {b : ByteArray} {V : ImageProjection}
    (h : decodeProjection f b = some V) :
    ∃ d pairs, loadDirectory f b = .ok d ∧
      decodeAll (decodeDecl b d) (d.countOf DECLS) = some pairs ∧
      V.decls = pairs.map (·.2) := by
  obtain ⟨d, pairs, hld, hk, hds, hlv, -, hc, heq⟩ := decodeProjection_fields h
  exact ⟨d, pairs, hld, hc, heq⟩

private theorem opt_bind_some_iff {α β : Type} {o : Option α} {f : α → Option β} {y : β} :
    (o >>= f) = some y ↔ ∃ x, o = some x ∧ f x = some y :=
  Option.bind_eq_some_iff

private theorem opt_bind_eq_of_eq {α β : Type} {o1 o2 : Option α} {f1 f2 : α → Option β} {y : β}
    (h : (o1 >>= f1) = some y)
    (ho : ∀ x, o1 = some x → o2 = some x)
    (hf : ∀ x, o1 = some x → f1 x = some y → f2 x = some y) : (o2 >>= f2) = some y := by
  obtain ⟨x, hx, hfx⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x, ho x hx, hf x hx hfx⟩

private theorem ite_none_bind {α : Type} {P : Prop} [Decidable P] {f : Unit → Option α} {y : α}
    (h : (if P then (none >>= f) else f ()) = some y) : ¬ P ∧ f () = some y := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem ite_none_eq {α : Type} {P : Prop} [Decidable P] {f : Unit → Option α}
    (hp : ¬ P) : (if P then (none >>= f) else f ()) = f () :=
  ite_eq_right hp

private theorem decodeDecl_record_key {b : ByteArray} {d : Directory} {i k : Nat} {row : RowView Nat}
    (h : decodeDecl b d i = some (k, row)) :
    ∃ words, record b d DECLS 8 i = some words ∧ Leap.Image.idx words 0 = some k ∧ k = row.name := by
  unfold decodeDecl at h
  obtain ⟨r, read, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨r6, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨r7, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨p, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨tag, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨kind, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨-, h⟩ := ite_none_bind h
  obtain ⟨ident, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨flags, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨-, h⟩ := ite_none_bind h
  obtain ⟨nm, key, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨r1, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨r2, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨ps, -, h⟩ := opt_bind_some_iff.mp h
  obtain ⟨ty, -, h⟩ := opt_bind_some_iff.mp h
  cases Option.some.inj h
  exact ⟨r, read, key, rfl⟩

theorem decodeDecl_fst_eq_name {b : ByteArray} {d : Directory} {i k : Nat} {row : RowView Nat}
    (h : decodeDecl b d i = some (k, row)) : k = row.name := by
  obtain ⟨words, read, key, named⟩ := decodeDecl_record_key h
  exact named

private theorem poolWords_base_prefix {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hb : ExtendingBaseWitness input baseImg) {b : ByteArray} {dir : Directory}
    {Wd : List Nat} {Bd : List UInt8}
    (hpr : PoolReads b dir Wd Bd) (hbpp : BasePoolsPrefix baseImg Wd Bd)
    {off len : Nat} {ws : List Nat}
    (h : poolWords (bytesOf hb.all) hb.baseDir off len = some ws) :
    poolWords b dir off len = some ws := by
  obtain ⟨wsW, _, hwsW, _, ⟨tw, rfl⟩, _⟩ := hbpp
  have hreadW := base_image_reads hb.loaded (sec := flat.WORDS)
    (by rw [sec_WORDS_val]; decide) (by rw [sec_WORDS_val]; decide)
  have hlenW : wsW.val.length = (hb.baseDir.hi WORDS - hb.baseDir.lo WORDS) / 4 := by
    have := base_image_u32s_len hb.loaded (sec := flat.WORDS)
      (by rw [sec_WORDS_val]; decide) (by rw [sec_WORDS_val]; decide) hwsW
    rwa [show flat.WORDS.val = WORDS from sec_WORDS_val] at this
  have hlenWn : (wordsN wsW.val).length = (hb.baseDir.hi WORDS - hb.baseDir.lo WORDS) / 4 := by
    simp [wordsN, hlenW]
  unfold poolWords u32Slice at h
  split at h
  swap
  · cases h
  rename_i hle
  have hleWd : off + len ≤ (wordsN wsW.val ++ tw).length := by
    rw [List.length_append, hlenWn]; omega
  rw [hpr.words off len hleWd]
  congr 1
  have hf := mapM_some_forall₂ h
  have hwsLen : ws.length = len := by simpa using hf.length_eq.symm
  refine List.ext_getElem (by simp [hwsLen, hlenWn]; omega) fun j hj1 hj2 => ?_
  have hj : j < len := by omega
  have hstep := (List.forall₂_iff_get.mp hf).2 j (by simp [hj]) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at hstep
  have hu := hreadW.2.2.2.1 wsW hwsW (off + j) (by rw [hlenW]; omega)
  rw [show flat.WORDS.val = WORDS from sec_WORDS_val] at hu
  rw [hu] at hstep
  have hget : (ws[j]'hj2) = (wsW.val[off + j]'(by rw [hlenW]; omega)).val :=
    (Option.some.inj hstep).symm
  rw [hget, List.getElem_take, List.getElem_drop]
  have hidx : off + j < (wordsN wsW.val).length := by rw [hlenWn]; omega
  rw [List.getElem_append_left hidx]
  simp [wordsN]

private theorem poolBytes_base_prefix {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hb : ExtendingBaseWitness input baseImg) {b : ByteArray} {dir : Directory}
    {Wd : List Nat} {Bd : List UInt8}
    (hpr : PoolReads b dir Wd Bd) (hbpp : BasePoolsPrefix baseImg Wd Bd)
    {lo hi len : Nat} {bs : List UInt8}
    (h : poolBytes (bytesOf hb.all) hb.baseDir lo hi len = some bs) :
    poolBytes b dir lo hi len = some bs := by
  obtain ⟨_, sbB, _, hsbB, _, ⟨tb, rfl⟩⟩ := hbpp
  have hreadB := base_image_reads hb.loaded (sec := flat.BYTES)
    (by rw [sec_BYTES_val]; decide) (by rw [sec_BYTES_val]; decide)
  obtain ⟨sbB', hsbB', hsecB⟩ := hreadB.1
  rcases Result.ok_injective (hsbB'.symm.trans hsbB) with rfl
  rw [show flat.BYTES.val = BYTES from sec_BYTES_val] at hsecB
  have hlenB : (bytesN sbB'.val).length = hb.baseDir.hi BYTES - hb.baseDir.lo BYTES := by
    rw [(sectionBytes_eq hsecB).1]; simp
  unfold poolBytes at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i hle
  have hlohi : hb.baseDir.lo BYTES ≤ hb.baseDir.hi BYTES := by
    simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hleB : lo + hi * 2 ^ 32 + len ≤ (bytesN sbB'.val).length := by omega
  have hleBd : lo + hi * 2 ^ 32 + len ≤ (bytesN sbB'.val ++ tb).length := by
    rw [List.length_append]; omega
  rw [hpr.bytes lo hi len hleBd]
  rw [bytesAt_in_section hsecB hleB] at h
  cases Option.some.inj h
  congr 1
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  have hj : j < len := by simpa using hj2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  have hidx : lo + hi * 2 ^ 32 + j < (bytesN sbB'.val).length := by omega
  rw [getElem!_pos (bytesN sbB'.val) _ hidx, List.getElem_append_left hidx]

private theorem decodeKind_base_prefix {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hb : ExtendingBaseWitness input baseImg) {b : ByteArray} {dir : Directory}
    {Wd : List Nat} {Bd : List UInt8}
    (hpr : PoolReads b dir Wd Bd) (hbpp : BasePoolsPrefix baseImg Wd Bd)
    {p : List Nat} {kv : KindView Nat} {tag : Nat}
    (h : decodeKind (bytesOf hb.all) hb.baseDir tag p = some kv) :
    decodeKind b dir tag p = some kv := by
  by_cases h0 : tag = 0; · subst h0; simp only [decodeKind] at h ⊢; exact h
  by_cases h1 : tag = 1; · subst h1; simp only [decodeKind] at h ⊢; exact h
  by_cases h2 : tag = 2; · subst h2; simp only [decodeKind] at h ⊢; exact h
  by_cases h3 : tag = 3
  · subst h3
    simp only [decodeKind] at h ⊢
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ h
    exact h
  by_cases h4 : tag = 4; · subst h4; simp only [decodeKind] at h ⊢; exact h
  by_cases h5 : tag = 5
  · subst h5
    simp only [decodeKind] at h ⊢
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    obtain ⟨hlt, h⟩ := ite_none_bind h
    rw [ite_none_eq hlt]
    apply opt_bind_eq_of_eq h (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ h
    exact h
  by_cases h6 : tag = 6
  · subst h6
    simp only [decodeKind] at h ⊢
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => poolBytes_base_prefix hb hpr hbpp hx); intro _ _ h
    exact h
  have hnone : decodeKind (bytesOf hb.all) hb.baseDir tag p = none := by
    unfold decodeKind; split <;> first | contradiction | rfl
  rw [hnone] at h; cases h

private theorem decodeIdentity_base_prefix {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hb : ExtendingBaseWitness input baseImg) {b : ByteArray} {dir : Directory}
    {Wd : List Nat} {Bd : List UInt8}
    (hpr : PoolReads b dir Wd Bd) (hbpp : BasePoolsPrefix baseImg Wd Bd)
    {q : List Nat} {iv : Option (IdentityView Nat)}
    (h : decodeIdentity (bytesOf hb.all) hb.baseDir q = some iv) :
    decodeIdentity b dir q = some iv := by
  unfold decodeIdentity at h ⊢
  apply opt_bind_eq_of_eq h (fun _ hx => hx); intro t _ h
  by_cases h0 : t = 0; · subst h0; simp only at h ⊢; exact h
  by_cases h1 : t = 1; · subst h1; simp only at h ⊢; exact h
  by_cases h2 : t = 2; · subst h2; simp only at h ⊢; exact h
  by_cases h3 : t = 3
  · subst h3
    simp only at h ⊢
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => hx); intro _ _ h
    apply opt_bind_eq_of_eq h (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ h
    exact h
  by_cases h4 : t = 4; · subst h4; simp only at h ⊢; exact h
  by_cases h5 : t = 5; · subst h5; simp only at h ⊢; exact h
  split at h <;> contradiction

private theorem decodeDecl_base_copy {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hb : ExtendingBaseWitness input baseImg) {b : ByteArray} {dir : Directory}
    {Wd : List Nat} {Bd : List UInt8}
    (hpr : PoolReads b dir Wd Bd) (hbpp : BasePoolsPrefix baseImg Wd Bd)
    {bi idxPos : Nat} {rec : List Nat} {k : Nat} {row : RowView Nat}
    (hrBase : record (bytesOf hb.all) hb.baseDir DECLS 8 bi = some rec)
    (hrNew : record b dir DECLS 8 idxPos = some rec)
    (hdec : decodeDecl (bytesOf hb.all) hb.baseDir bi = some (k, row)) :
    decodeDecl b dir idxPos = some (k, row) := by
  unfold decodeDecl at hdec ⊢
  apply opt_bind_eq_of_eq hdec (fun _ hx => by rw [hrBase] at hx; cases Option.some.inj hx; exact hrNew)
  intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => decodeKind_base_prefix hb hpr hbpp hx); intro _ _ hdec
  obtain ⟨hpre, hdec⟩ := ite_none_bind hdec
  rw [ite_none_eq hpre]
  apply opt_bind_eq_of_eq hdec (fun _ hx => decodeIdentity_base_prefix hb hpr hbpp hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  obtain ⟨hfl, hdec⟩ := ite_none_bind hdec
  rw [ite_none_eq hfl]
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => hx); intro _ _ hdec
  apply opt_bind_eq_of_eq hdec (fun _ hx => poolWords_base_prefix hb hpr hbpp hx); intro _ _ hdec
  exact hdec

private theorem shadowed_iff_lookup {m : storage.Map U32 (alloc.sync.Arc env.Decl)} {k : U32} :
    Shadowed m k ↔
      (∃ v, m.«local».contents.lookup k = some v) ∨ m.removed.map.contents.lookup k = some () := by
  constructor
  · rintro (⟨v, hv⟩ | hr)
    · exact .inl ⟨v, (finite_lookup_some _ k v).mpr hv⟩
    · obtain ⟨⟨k', u⟩, hm, hk⟩ := List.mem_map.mp hr
      simp only at hk; subst hk
      exact .inr ((finite_lookup_some _ k' ()).mpr (by cases u; exact hm))
  · rintro (⟨v, hv⟩ | hr)
    · exact .inl ⟨v, (finite_lookup_some _ k v).mp hv⟩
    · exact .inr (List.mem_map.mpr ⟨(k, ()), (finite_lookup_some _ k ()).mp hr, rfl⟩)

private theorem baseUncached_det {T : Type} {inst : storage.PageRecord T}
    {b : storage.Base T} {i : Usize} {v1 v2 : T}
    (h1 : BaseUncached inst b i v1) (h2 : BaseUncached inst b i v2) : v1 = v2 := by
  obtain ⟨er1, hg1, ha1⟩ := h1
  obtain ⟨er2, hg2, ha2⟩ := h2
  have her := Result.ok_injective (hg1.symm.trans hg2)
  subst her
  exact Result.ok_injective (ha1.symm.trans ha2)

private theorem usize_max_lt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp [Usize.max, UScalarTy.numBits, Usize.numBits]

private theorem slice_index_u32 {s : Slice U32} {i : Usize} {v : U32}
    (h : Slice.index_usize s i = Result.ok v) :
    ∃ hi : i.val < s.val.length, v = s.val[i.val]'hi := by
  unfold Slice.index_usize at h
  split at h
  · exact (fail_not_ok h).elim
  · rename_i x hx
    cases Result.ok_injective h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hlt, hget.symm⟩

private theorem write_decls_loop1_loop0_spec {W : Type}
    (out : flat.writer.Writer W) (inp : parse.Input) (img : alloc.sync.Arc flat.Image)
    (pool : snapshot.encode.Pools) (total_names written : Usize) (decl_index : alloc.vec.Vec U32)
    (base_decls : Slice U32) (base_count : Usize)
    (decls : storage.Map U32 (alloc.sync.Arc env.Decl))
    (loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl))
    (li i1 i2 : Usize) (i3 : flat.Image)
    (hlen : base_decls.val.length = 8 * base_count.val) :
    ∀ (bi : Usize) (inp' : parse.Input) (bi1 : Usize),
      bi.val ≤ base_count.val →
      snapshot.encode.write_decls_loop1_loop0 out inp img pool total_names written decl_index
        base_decls base_count decls loc bi li i1 i2 i3 = Result.ok (inp', bi1) →
      inp' = inp ∧ bi.val ≤ bi1.val ∧ bi1.val ≤ base_count.val ∧
        (∀ j (hj : j < base_count.val), bi.val ≤ j → j < bi1.val →
          Shadowed decls (base_decls.val[8 * j]'(by omega))) ∧
        (∀ hlt : bi1.val < base_count.val,
          ¬ Shadowed decls (base_decls.val[8 * bi1.val]'(by omega))) := by
  have hmain : ∀ (n : Nat) (bi : Usize) (inp' : parse.Input) (bi1 : Usize),
      base_count.val - bi.val = n → bi.val ≤ base_count.val →
      snapshot.encode.write_decls_loop1_loop0 out inp img pool total_names written decl_index
        base_decls base_count decls loc bi li i1 i2 i3 = Result.ok (inp', bi1) →
      inp' = inp ∧ bi.val ≤ bi1.val ∧ bi1.val ≤ base_count.val ∧
        (∀ j (hj : j < base_count.val), bi.val ≤ j → j < bi1.val →
          Shadowed decls (base_decls.val[8 * j]'(by omega))) ∧
        (∀ hlt : bi1.val < base_count.val,
          ¬ Shadowed decls (base_decls.val[8 * bi1.val]'(by omega))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro bi inp' bi1 hmeas hle0 h
      rw [snapshot.encode.write_decls_loop1_loop0.eq_1] at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      by_cases hlt : bi < base_count
      · simp only [hlt, ↓reduceIte] at hs
        have hltNat : bi.val < base_count.val := hlt
        have hmul : (Usize.wrapping_mul bi 8#usize).val = 8 * bi.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          have hbd : 8 * bi.val < 2 ^ UScalarTy.Usize.numBits := by
            have := base_decls.property; have := usize_max_lt_pow; omega
          have h8 : (8#usize : Usize).val = 8 := Usize.ofNatCore_val_eq _
          rw [h8, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
        obtain ⟨i4, hi4, hs⟩ := bind_eq_ok hs
        simp only [lift] at hi4; cases Result.ok_injective hi4
        obtain ⟨i5, hi5, hs⟩ := bind_eq_ok hs
        have hi5Eq : i5 = base_decls.val[8 * bi.val]'(by omega) := by
          obtain ⟨_, hidx⟩ := slice_index_u32 hi5
          simpa [hmul] using hidx
        obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
        have hshad := isOverriddenOrRemovedSpec decls i5 b hb
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs
          cases Result.ok_injective hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          refine ⟨rfl, Nat.le_refl _, hle0, fun j _ hge hj => by omega, fun _ => ?_⟩
          rw [← hi5Eq, shadowed_iff_lookup]
          intro hsh; exact Bool.false_ne_true (hshad.mpr hsh)
        | true =>
          simp only [↓reduceIte] at hs
          obtain ⟨bi1', hbi1', hs⟩ := bind_eq_ok hs
          simp only [lift] at hbi1'; cases Result.ok_injective hbi1'
          cases Result.ok_injective hs
          have hbi1Val : (Usize.wrapping_add bi 1#usize).val = bi.val + 1 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            have h1v : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
            have hbd : bi.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have := base_count.hBounds; omega
            rw [h1v, Nat.mod_eq_of_lt hbd]
          have ⟨hinp, hle1, hle2, hskip, hstop⟩ :=
            ih (base_count.val - (Usize.wrapping_add bi 1#usize).val) (by omega)
              (Usize.wrapping_add bi 1#usize) inp' bi1 rfl (by omega) h
          refine ⟨hinp, by omega, hle2, fun j hj hge hjlt => ?_, hstop⟩
          by_cases hjeq : j = bi.val
          · subst hjeq; rw [← hi5Eq, shadowed_iff_lookup]; exact hshad.mp rfl
          · exact hskip j hj (by omega) hjlt
      · simp only [hlt, ↓reduceIte] at hs
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hge : base_count.val ≤ bi.val := Nat.le_of_not_lt hlt
        refine ⟨rfl, Nat.le_refl _, hle0, fun j _ hgej hjlt => by omega, fun hlt' => by omega⟩
  intro bi inp' bi1 hle hcall
  exact hmain (base_count.val - bi.val) bi inp' bi1 rfl hle hcall

private theorem slice_index_range_u32 {s rec : Slice U32} {lo hi : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) s
      { start := lo, «end» := hi } = Result.ok rec) :
    lo.val ≤ hi.val ∧ hi.val ≤ s.val.length ∧ rec.val = (s.val.drop lo.val).take (hi.val - lo.val) := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hc
    cases Result.ok_injective h
    exact ⟨hc.1, hc.2, by simp [Slice.from_val, List.slice]⟩
  · exact (fail_not_ok h).elim

private theorem vec_index_u32_decl {v : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)} {i : Usize}
    {e : U32 × alloc.sync.Arc env.Decl}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × alloc.sync.Arc env.Decl))
      v i = Result.ok e) :
    ∃ hi : i.val < v.val.length, e = v.val[i.val]'hi := by
  simp only [alloc.vec.Vec.index, Slice.index_usize] at h
  split at h
  · exact (fail_not_ok h).elim
  · rename_i x hx
    cases Result.ok_injective h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hlt, hget.symm⟩

private theorem usize_cast_u32_val (k : U32) : (UScalar.cast UScalarTy.Usize k).val = k.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))

private theorem wordsN_set (words : List U32) (index : Nat) (word : U32) :
    wordsN (words.set index word) = (wordsN words).set index word.val := by
  exact List.map_set

private def DeclRecordRead (baseImg : alloc.sync.Arc flat.Image) (pool : snapshot.encode.Pools)
    (entry : U32 × env.Decl) (words : List U32) : Prop :=
  ∀ (b : ByteArray) (dir : Directory) (Wd : List Nat) (Bd : List UInt8) (idxPos : Nat),
    PoolReads b dir Wd Bd → PoolIn Wd Bd pool → BasePoolsPrefix baseImg Wd Bd →
    record b dir DECLS 8 idxPos = some (wordsN words) →
      ∃ row, decodeDecl b dir idxPos = some (entry.1.val, row) ∧ declK row = some entry.2

private def DeclWriteRows {W : Type} (abs : W → FileSink) (baseImg : alloc.sync.Arc flat.Image)
    (dest : flat.writer.Writer W) (pool : snapshot.encode.Pools) (index : List Nat)
    (startIndex : List Nat) (minKey written : Nat) (members : U32 × env.Decl → Prop)
    (startSecs : List (List U8)) (startBytes : List U8) : Prop :=
  ∃ finalSecs finalBytes, ∃ entries : List (U32 × env.Decl), ∃ records : List (List U32),
    WriterAt abs dest finalSecs finalBytes ∧ startSecs.length ≤ finalSecs.length ∧
    (∀ j, j ≠ DECLS - 1 → secView finalSecs finalBytes j = secView startSecs startBytes j) ∧
    secView finalSecs finalBytes (DECLS - 1) =
      secView startSecs startBytes (DECLS - 1) ++ leBytes32 records.flatten ∧
    entries.Pairwise (fun left right => left.1.val < right.1.val) ∧
    (∀ entry ∈ entries, minKey ≤ entry.1.val) ∧
    (∀ k d, (k, d) ∈ entries ↔ members (k, d)) ∧
    records.length = entries.length ∧ (∀ r ∈ records, r.length = 8) ∧
    index = idxAfter startIndex written entries ∧
    ∀ i (inEntries : i < entries.length) (inRecords : i < records.length),
      DeclRecordRead baseImg pool (entries[i]'inEntries) (records[i]'inRecords)

private theorem prependDeclWrite {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W} {abs : W → FileSink}
    {baseImg : alloc.sync.Arc flat.Image} {pool : snapshot.encode.Pools}
    {out mid dest : flat.writer.Writer W} {index startIndex nextIndex : List Nat} {minKey written : Nat}
    {members nextMembers : U32 × env.Decl → Prop} {entry : U32 × env.Decl} {rec : Slice U32}
    (hs : SinkFollows wi si abs)
    (write : flat.writer.Writer.u32s wi si out flat.DECLS rec = Result.ok (.Ok (), mid))
    (indexUpdate : nextIndex = startIndex.set entry.1.val (written + 1))
    (headMin : minKey ≤ entry.1.val) (recordLength : rec.val.length = 8)
    (headRead : DeclRecordRead baseImg pool entry rec.val)
    (membership : ∀ k d, members (k, d) ↔ (k, d) = entry ∨ nextMembers (k, d))
    (tail : ∀ ds cs, WriterAt abs mid ds cs →
      DeclWriteRows abs baseImg dest pool index nextIndex (entry.1.val + 1) (written + 1) nextMembers ds cs)
    (ds : List (List U8)) (cs : List U8) (state : WriterAt abs out ds cs) :
    DeclWriteRows abs baseImg dest pool index startIndex minKey written members ds cs := by
  obtain ⟨midSecs, midBytes, midState, initialLength, -, midView⟩ := u32s_view hs state write
  obtain ⟨finalSecs, finalBytes, entries, records, final, finalLength, other, sectionBytes,
    increasing, tailMin, tailMem, recordsLength, recordLengths, finalIndex, decode⟩ := tail midSecs midBytes midState
  refine ⟨finalSecs, finalBytes, entry :: entries, rec.val :: records, final, initialLength.trans finalLength,
    ?_, ?_, ?_, ?_, ?_, by simp only [List.length_cons, recordsLength], ?_, ?_, ?_⟩
  · intro j hj
    rw [other j hj, midView j, show flat.DECLS.val = DECLS from sec_DECLS_val, ite_eq_right hj]
  · rw [sectionBytes, midView (DECLS - 1), show flat.DECLS.val = DECLS from sec_DECLS_val, ite_eq_left rfl,
      List.flatten_cons, leBytes32_append, List.append_assoc]
  · exact .cons (fun e he => tailMin e he) increasing
  · intro e he
    rcases List.mem_cons.mp he with equal | inTail
    · exact equal.symm ▸ headMin
    · exact headMin.trans (Nat.le_of_succ_le (tailMin e inTail))
  · intro k d
    rw [List.mem_cons, tailMem, membership]
  · intro r hr
    exact (List.mem_cons.mp hr).elim (fun equal => equal.symm ▸ recordLength) (recordLengths r)
  · rw [finalIndex, indexUpdate, idxAfter]
  · intro i inEntries inRecords
    cases i with
    | zero => exact headRead
    | succ earlier => exact decode earlier (by simpa using inEntries) (by simpa using inRecords)

private abbrev DeclMergeError (W : Type) :=
  core.result.Result (alloc.vec.Vec U32) core.io.error.Error × flat.writer.Writer W × snapshot.encode.Pools

private abbrev DeclMergeNext (W : Type) :=
  flat.writer.Writer W × snapshot.encode.Pools × Usize × alloc.vec.Vec U32 × Usize × Usize

private abbrev DeclMergeLocals := alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)

private def compareBaseDecl (base : Slice U32) (loc : DeclMergeLocals) (bi li : Usize) :
    Result (Sum Unit Unit) :=
  if li = alloc.vec.Vec.len loc then Result.ok (.inl ()) else do
    let pos ← lift (bi.wrapping_mul 8#usize)
    let baseName ← Slice.index_usize base pos
    let (localName, _) ← alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (U32 × alloc.sync.Arc env.Decl)) loc li
    if baseName < localName then Result.ok (.inl ()) else Result.ok (.inr ())

private noncomputable def emitBaseDecl {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (out : flat.writer.Writer W) (pool : snapshot.encode.Pools) (wr : Usize)
    (idx : alloc.vec.Vec U32) (base : Slice U32) (bi li : Usize) :
    Result (Sum Unit (Sum (DeclMergeError W) (DeclMergeNext W))) := do
  let start ← lift (bi.wrapping_mul 8#usize)
  let pos ← lift (bi.wrapping_mul 8#usize)
  let limit ← lift (pos.wrapping_add 8#usize)
  let rec ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) base
    { start, «end» := limit }
  let written ← lift (wr.wrapping_add 1#usize)
  let word ← snapshot.encode.narrow written
  let declName ← Slice.index_usize rec 0#usize
  let key ← lift (UScalar.cast .Usize declName)
  let (_, changeIndex) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) idx key
  let (result, dest) ← flat.writer.Writer.u32s wi si out flat.DECLS rec
  match result with
  | .Ok _ =>
    let next ← lift (bi.wrapping_add 1#usize)
    Result.ok (.inr (.inr (dest, pool, written, changeIndex word, next, li)))
  | .Err failure => Result.ok (.inr (.inl (.Err failure, dest, pool)))

private noncomputable def chooseBaseDecl {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (out : flat.writer.Writer W) (pool : snapshot.encode.Pools) (wr : Usize)
    (idx : alloc.vec.Vec U32) (base : Slice U32) (count : Usize) (loc : DeclMergeLocals) (bi li : Usize) :
    Result (Sum Unit (Sum (DeclMergeError W) (DeclMergeNext W))) :=
  if bi < count then do
    let choice ← compareBaseDecl base loc bi li
    match choice with
    | .inl _ => emitBaseDecl wi si out pool wr idx base bi li
    | .inr _ => Result.ok (.inl ())
  else Result.ok (.inl ())

private noncomputable def emitLocalDecl {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (out : flat.writer.Writer W) (pool : snapshot.encode.Pools) (wr : Usize)
    (idx : alloc.vec.Vec U32) (loc : DeclMergeLocals) (bi li : Usize) :
    Result (Sum (DeclMergeError W) (DeclMergeNext W)) :=
  if li < alloc.vec.Vec.len loc then do
    let (declName, decl) ← alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (U32 × alloc.sync.Arc env.Decl)) loc li
    let owned ← lift (alloc.sync.Arc.deref decl)
    let (rec, nextPool) ← snapshot.encode.encode_decl_record declName owned pool
    let written ← lift (wr.wrapping_add 1#usize)
    let word ← snapshot.encode.narrow written
    let key ← lift (UScalar.cast .Usize declName)
    let (_, changeIndex) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) idx key
    let slice ← lift (Array.to_slice rec)
    let (result, dest) ← flat.writer.Writer.u32s wi si out flat.DECLS slice
    match result with
    | .Ok _ =>
      let next ← lift (li.wrapping_add 1#usize)
      Result.ok (.inr (dest, nextPool, written, changeIndex word, bi, next))
    | .Err failure => Result.ok (.inl (.Err failure, dest, nextPool))
  else Result.ok (.inr (out, pool, wr, idx, bi, li))

private theorem writeDeclsLoop_step {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (out : flat.writer.Writer W) (input : parse.Input) (img : alloc.sync.Arc flat.Image)
    (pool : snapshot.encode.Pools) (tn wr : Usize) (idx : alloc.vec.Vec U32)
    (base : Slice U32) (count : Usize) (loc : DeclMergeLocals) (bi li i1 i2 : Usize) (i3 : flat.Image) :
    snapshot.encode.write_decls_loop1 wi si out input img pool tn wr idx base count input.env.decls loc
      bi li i1 i2 i3 = (do
      let action : Sum Unit (flat.writer.Writer W × snapshot.encode.Pools × alloc.vec.Vec U32) ←
        if bi < count then Result.ok (.inl ())
        else if li < alloc.vec.Vec.len loc then Result.ok (.inl ()) else Result.ok (.inr (out, pool, idx))
      match action with
      | .inl _ =>
        let (input1, bi1) ← snapshot.encode.write_decls_loop1_loop0 out input img pool tn wr idx
          base count input.env.decls loc bi li i1 i2 i3
        let baseWrite ← chooseBaseDecl wi si out pool wr idx base count loc bi1 li
        let next ← match baseWrite with
          | .inl _ => emitLocalDecl wi si out pool wr idx loc bi1 li
          | .inr result => Result.ok result
        let branch ← match next with
          | .inl failure => Result.ok (Sum.inr failure)
          | .inr continuation => Result.ok (Sum.inl continuation)
        match branch with
        | .inl continuation =>
          let (dest, pool1, wr1, idx1, bi2, li1) := continuation
          snapshot.encode.write_decls_loop1 wi si dest input1 img pool1 tn wr1 idx1
            base count input.env.decls loc bi2 li1 i1 i2 i3
        | .inr failure => Result.ok (.inl failure)
      | .inr done => Result.ok (.inr done)) := by
  rw [snapshot.encode.write_decls_loop1.eq_1]
  rfl

private theorem emitBaseDecl_result {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out : flat.writer.Writer W} {pool : snapshot.encode.Pools} {wr : Usize} {idx : alloc.vec.Vec U32}
    {base : Slice U32} {bi li : Usize} {result : Sum Unit (Sum (DeclMergeError W) (DeclMergeNext W))}
    (run : emitBaseDecl wi si out pool wr idx base bi li = Result.ok result) :
    (∃ next, result = .inr (.inr next)) ∨
      ∃ (err : core.io.error.Error) (dest : flat.writer.Writer W), result = .inr (.inl (.Err err, dest, pool)) := by
  unfold emitBaseDecl at run
  obtain ⟨start, -, run⟩ := bind_eq_ok run
  obtain ⟨pos, -, run⟩ := bind_eq_ok run
  obtain ⟨limit, -, run⟩ := bind_eq_ok run
  obtain ⟨rec, -, run⟩ := bind_eq_ok run
  obtain ⟨written, -, run⟩ := bind_eq_ok run
  obtain ⟨word, -, run⟩ := bind_eq_ok run
  obtain ⟨declName, -, run⟩ := bind_eq_ok run
  obtain ⟨key, -, run⟩ := bind_eq_ok run
  obtain ⟨changeIndex, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨write, dest⟩, -, run⟩ := bind_eq_ok run
  cases write with
  | Ok success =>
    cases success
    obtain ⟨next, -, run⟩ := bind_eq_ok run
    exact .inl ⟨_, (Result.ok_injective run).symm⟩
  | Err err => exact .inr ⟨err, dest, (Result.ok_injective run).symm⟩

private theorem emitBaseDecl_ne_skipped {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out : flat.writer.Writer W} {pool : snapshot.encode.Pools} {wr : Usize} {idx : alloc.vec.Vec U32}
    {base : Slice U32} {bi li : Usize} :
    emitBaseDecl wi si out pool wr idx base bi li ≠ Result.ok (.inl ()) := by
  intro run
  rcases emitBaseDecl_result run with ⟨next, impossible⟩ | ⟨err, dest, impossible⟩ <;> cases impossible

private theorem baseDeclRefused {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out : flat.writer.Writer W} {pool : snapshot.encode.Pools} {wr : Usize} {idx : alloc.vec.Vec U32}
    {base : Slice U32} {count : Usize} {loc : DeclMergeLocals} {bi li : Usize} {failure : DeclMergeError W}
    (run : chooseBaseDecl wi si out pool wr idx base count loc bi li = Result.ok (.inr (.inl failure))) :
    ∀ result, failure.1 ≠ .Ok result := by
  unfold chooseBaseDecl at run
  split at run
  · obtain ⟨choice, -, run⟩ := bind_eq_ok run
    cases choice with
    | inr advice => cases advice; cases Result.ok_injective run
    | inl advice =>
      cases advice
      rcases emitBaseDecl_result run with ⟨next, impossible⟩ | ⟨err, dest, failed⟩
      · cases impossible
      · cases Sum.inl.inj (Sum.inr.inj failed)
        intro result impossible
        cases impossible
  · cases Result.ok_injective run

private theorem localDeclRefused {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out : flat.writer.Writer W} {pool : snapshot.encode.Pools} {wr : Usize} {idx : alloc.vec.Vec U32}
    {loc : DeclMergeLocals} {bi li : Usize} {failure : DeclMergeError W}
    (run : emitLocalDecl wi si out pool wr idx loc bi li = Result.ok (.inl failure)) :
    ∀ result, failure.1 ≠ .Ok result := by
  unfold emitLocalDecl at run
  split at run
  · obtain ⟨⟨declName, value⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨owned, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨rec, nextPool⟩, -, run⟩ := bind_eq_ok run
    obtain ⟨written, -, run⟩ := bind_eq_ok run
    obtain ⟨word, -, run⟩ := bind_eq_ok run
    obtain ⟨key, -, run⟩ := bind_eq_ok run
    obtain ⟨changeIndex, -, run⟩ := bind_eq_ok run
    obtain ⟨slice, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨result, dest⟩, -, run⟩ := bind_eq_ok run
    cases result with
    | Ok success =>
      cases success
      obtain ⟨next, -, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
    | Err err =>
      cases Sum.inl.inj (Result.ok_injective run)
      intro value impossible
      cases impossible
  · cases Result.ok_injective run

private theorem localDeclBeforeBase {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out : flat.writer.Writer W} {pool : snapshot.encode.Pools} {wr : Usize} {idx : alloc.vec.Vec U32}
    {input : parse.Input} {base_decls : Slice U32} {base_count : Usize} {loc : DeclMergeLocals}
    {bi1 li : Usize} {rows : List (U32 × env.Decl)} {nm : U32} {d : env.Decl}
    (hbdLen : base_decls.val.length = 8 * base_count.val)
    (hrowsLen : rows.length = base_count.val)
    (hrowsAsc : rows.Pairwise (fun left right => left.1.val < right.1.val))
    (hrowsKey : ∀ j (hj : j < base_count.val),
      (rows[j]'(by omega)).1 = base_decls.val[8 * j]'(by omega))
    (hliLtN : li.val < loc.val.length) (hnmEq : nm = (loc.val[li.val]'hliLtN).1)
    (hlocLookup : input.env.decls.«local».contents.lookup nm = some d)
    (hnotShad : ∀ (within : bi1.val < base_count.val),
      ¬ Shadowed input.env.decls (base_decls.val[8 * bi1.val]'(by omega)))
    (hs1 : chooseBaseDecl wi si out pool wr idx base_decls base_count loc bi1 li = Result.ok (.inl ())) :
    ∀ j (hj : j < base_count.val), bi1.val ≤ j → nm.val < (rows[j]'(by omega)).1.val := by
  unfold chooseBaseDecl at hs1
  intro j hj hge
  have hbi1LtN : bi1.val < base_count.val := by omega
  have hbi1Lt : bi1 < base_count := hbi1LtN
  simp only [hbi1Lt, ↓reduceIte] at hs1
  obtain ⟨s2c, hs2c, hs1⟩ := bind_eq_ok hs1
  have hs2r : s2c = .inr () := by
    cases s2c with
    | inr u => cases u; rfl
    | inl selected => cases selected; exact (emitBaseDecl_ne_skipped hs1).elim
  subst hs2r
  have hliNe : li ≠ alloc.vec.Vec.len loc := fun hEq => by
    have : li.val = loc.val.length := congrArg UScalar.val hEq; omega
  unfold compareBaseDecl at hs2c
  rw [ite_eq_right hliNe] at hs2c
  obtain ⟨i6, hi6, hs2c⟩ := bind_eq_ok hs2c
  simp only [lift] at hi6; cases Result.ok_injective hi6
  obtain ⟨i7, hi7, hs2c⟩ := bind_eq_ok hs2c
  obtain ⟨⟨i8, d8⟩, hi8, hs2c⟩ := bind_eq_ok hs2c
  change (if i7 < i8 then _ else _) = _ at hs2c
  have hnotLt : ¬ i7 < i8 := by
    split at hs2c
    · cases Result.ok_injective hs2c
    · assumption
  have hmul : (Usize.wrapping_mul bi1 8#usize).val = 8 * bi1.val := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    have hbd : 8 * bi1.val < 2 ^ UScalarTy.Usize.numBits := by
      have := base_decls.property; have := usize_max_lt_pow; omega
    have h8 : (8#usize : Usize).val = 8 := Usize.ofNatCore_val_eq _
    rw [h8, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
  have hi7Eq : i7 = (rows[bi1.val]'(by omega)).1 := by
    rw [hrowsKey bi1.val hbi1LtN]
    obtain ⟨_, hidx⟩ := slice_index_u32 hi7
    simpa [hmul] using hidx
  obtain ⟨_, hi8Eq⟩ := vec_index_u32_decl hi8
  have hi8EqNm : i8 = nm := by rw [hnmEq]; exact congrArg Prod.fst hi8Eq
  have hleBi1 : nm.val ≤ (rows[bi1.val]'(by omega)).1.val := by
    have hge1 : i8.val ≤ i7.val := Nat.le_of_not_lt hnotLt
    rw [← hi8EqNm, ← hi7Eq]; exact hge1
  have hneBi1 : nm ≠ (rows[bi1.val]'(by omega)).1 := by
    intro hEq
    have hsh : Shadowed input.env.decls (rows[bi1.val]'(by omega)).1 :=
      shadowed_iff_lookup.mpr (.inl ⟨d, hEq ▸ hlocLookup⟩)
    rw [hrowsKey bi1.val hbi1LtN] at hsh
    exact hnotShad hbi1LtN hsh
  have hltBi1 : nm.val < (rows[bi1.val]'(by omega)).1.val := by
    have : nm.val ≠ (rows[bi1.val]'(by omega)).1.val :=
      fun hEq => hneBi1 (UScalar.eq_of_val_eq hEq)
    omega
  by_cases hje : j = bi1.val
  · subst hje; exact hltBi1
  · have hlt2 := (List.pairwise_iff_getElem.mp hrowsAsc) bi1.val j (by omega) (by omega) (by omega)
    omega

private def RemainingDecls (input : parse.Input) (rows : List (U32 × env.Decl)) (loc : DeclMergeLocals)
    (baseCount : Nat) (baseLen : rows.length = baseCount) (bi li : Nat) (entry : U32 × env.Decl) : Prop :=
  (∃ (j : Nat) (within : j < baseCount), bi ≤ j ∧
    ¬ Shadowed input.env.decls (rows[j]'(baseLen.symm ▸ within)).1 ∧
    rows[j]'(baseLen.symm ▸ within) = entry) ∨
  (∃ (j : Nat) (within : j < loc.val.length), li ≤ j ∧ loc.val[j]'within = entry)

private theorem nextBaseDeclMembers {input : parse.Input} {rows : List (U32 × env.Decl)} {loc : DeclMergeLocals}
    {baseCount start read li : Nat} {baseLen : rows.length = baseCount} (within : read < baseCount)
    (advance : start ≤ read)
    (skipped : ∀ j (hj : j < baseCount), start ≤ j → j < read →
      Shadowed input.env.decls (rows[j]'(baseLen.symm ▸ hj)).1)
    (kept : ¬Shadowed input.env.decls (rows[read]'(baseLen.symm ▸ within)).1) (k : U32) (d : env.Decl) :
    RemainingDecls input rows loc baseCount baseLen start li (k, d) ↔
      (k, d) = rows[read]'(baseLen.symm ▸ within) ∨
      RemainingDecls input rows loc baseCount baseLen (read + 1) li (k, d) := by
  constructor
  · rintro (⟨j, hj, hge, unshadowed, readRow⟩ | ⟨j, hj, hge, readRow⟩)
    · by_cases before : j < read
      · exact (unshadowed (skipped j hj hge before)).elim
      · by_cases same : j = read
        · subst same
          exact .inl readRow.symm
        · exact .inr (.inl ⟨j, hj, by omega, unshadowed, readRow⟩)
    · exact .inr (.inr ⟨j, hj, hge, readRow⟩)
  · rintro (same | ⟨j, hj, hge, unshadowed, readRow⟩ | ⟨j, hj, hge, readRow⟩)
    · exact .inl ⟨read, within, advance, kept, same.symm⟩
    · exact .inl ⟨j, hj, by omega, unshadowed, readRow⟩
    · exact .inr ⟨j, hj, hge, readRow⟩

private theorem nextLocalDeclMembers {input : parse.Input} {rows : List (U32 × env.Decl)} {loc : DeclMergeLocals}
    {baseCount start read li : Nat} {baseLen : rows.length = baseCount}
    {next : U32 × env.Decl} (within : li < loc.val.length) (advance : start ≤ read)
    (skipped : ∀ j (hj : j < baseCount), start ≤ j → j < read →
      Shadowed input.env.decls (rows[j]'(baseLen.symm ▸ hj)).1)
    (localRow : next = loc.val[li]'within) (k : U32) (d : env.Decl) :
    RemainingDecls input rows loc baseCount baseLen start li (k, d) ↔
      (k, d) = next ∨ RemainingDecls input rows loc baseCount baseLen read (li + 1) (k, d) := by
  constructor
  · rintro (⟨j, hj, hge, unshadowed, readRow⟩ | ⟨j, hj, hge, readRow⟩)
    · by_cases before : j < read
      · exact (unshadowed (skipped j hj hge before)).elim
      · exact .inr (.inl ⟨j, hj, Nat.le_of_not_lt before, unshadowed, readRow⟩)
    · by_cases same : j = li
      · subst same
        exact .inl (localRow.trans readRow).symm
      · exact .inr (.inr ⟨j, hj, by omega, readRow⟩)
  · rintro (same | ⟨j, hj, hge, unshadowed, readRow⟩ | ⟨j, hj, hge, readRow⟩)
    · exact .inr ⟨li, within, Nat.le_refl _, localRow.symm.trans same.symm⟩
    · exact .inl ⟨j, hj, advance.trans hge, unshadowed, readRow⟩
    · exact .inr ⟨j, hj, Nat.le_of_succ_le hge, readRow⟩

private theorem write_decls_loop1_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image)
    (hok : WriterStoreOK input) (hb : ExtendingBaseWitness input baseImg)
    (base_decls : Slice U32) (base_count : Usize)
    (rows : List (U32 × env.Decl))
    (loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl))
    (hbdLen : base_decls.val.length = 8 * base_count.val)
    (hrowsLen : rows.length = base_count.val)
    (hrowsAsc : rows.Pairwise (fun a b => a.1.val < b.1.val))
    (hrowsKey : ∀ j (hj : j < base_count.val),
      (rows[j]'(by omega)).1 = base_decls.val[8 * j]'(by omega))
    (hrowsDec : ∀ j (hj : j < base_count.val),
      ∃ row, decodeDecl (bytesOf hb.all) hb.baseDir j = some ((rows[j]'(by omega)).1.val, row) ∧
        declK row = some (rows[j]'(by omega)).2 ∧
        record (bytesOf hb.all) hb.baseDir DECLS 8 j =
          some (wordsN ((base_decls.val.drop (8 * j)).take 8)))
    (hlocAsc : loc.val.Pairwise (fun a b => a.1.val < b.1.val))
    (hlocMem : ∀ k d, (k, d) ∈ loc.val ↔ input.env.decls.«local».contents.lookup k = some d)
    (img0 : alloc.sync.Arc flat.Image) (tn i1 i2 : Usize) (i3 : flat.Image) :
    ∀ (n : Nat) (out : flat.writer.Writer W) (pool : snapshot.encode.Pools)
      (wr : Usize) (idx : alloc.vec.Vec U32) (bi li : Usize)
      (res : _root_.Sum (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer W × snapshot.encode.Pools)
        (flat.writer.Writer W × snapshot.encode.Pools × alloc.vec.Vec U32)),
      (base_count.val - bi.val) + (loc.val.length - li.val) = n →
      snapshot.encode.write_decls_loop1 wi si out input img0 pool tn wr idx
        base_decls base_count input.env.decls loc bi li i1 i2 i3 = Result.ok res →
      bi.val ≤ base_count.val → li.val ≤ loc.val.length →
      ∀ (minKey : Nat),
        wr.val ≤ minKey →
        (∀ j (hj : j < base_count.val), bi.val ≤ j →
          ¬ Shadowed input.env.decls (rows[j]'(by omega)).1 → minKey ≤ (rows[j]'(by omega)).1.val) →
        (∀ j (hj : j < loc.val.length), li.val ≤ j → minKey ≤ (loc.val[j]'hj).1.val) →
      match res with
      | .inl errT => ∀ v, errT.1 ≠ .Ok v
      | .inr (out', pool', idx') =>
        PoolExt pool pool' ∧
        ∀ d0 c0, WriterAt abs out d0 c0 →
          DeclWriteRows abs baseImg out' pool' (wordsN idx'.val) (wordsN idx.val) minKey wr.val
            (RemainingDecls input rows loc base_count.val hrowsLen bi.val li.val) d0 c0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro out pool wr idx bi li res hmeas h hbi hli minKey hwrMin hbaseMin hlocMin
  rw [writeDeclsLoop_step] at h
  obtain ⟨s, hs0, h⟩ := bind_eq_ok h
  have hdone : ∀ out' pool' idx', s = .inr (out', pool', idx') →
      bi.val = base_count.val ∧ li.val = loc.val.length ∧ out' = out ∧ pool' = pool ∧ idx' = idx := by
    intro out' pool' idx' hsr
    by_cases hb1 : bi < base_count
    · simp only [hb1, ↓reduceIte] at hs0; cases Result.ok_injective hs0; cases hsr
    · simp only [hb1, ↓reduceIte] at hs0
      by_cases hl1 : li < alloc.vec.Vec.len loc
      · simp only [hl1, ↓reduceIte] at hs0; cases Result.ok_injective hs0; cases hsr
      · simp only [hl1, ↓reduceIte] at hs0
        cases Result.ok_injective hs0
        obtain ⟨rfl, rfl, rfl⟩ := Sum.inr.inj hsr
        have h1 : base_count.val ≤ bi.val := Nat.le_of_not_lt hb1
        have h2 : loc.val.length ≤ li.val := Nat.le_of_not_lt hl1
        exact ⟨by omega, by omega, rfl, rfl, rfl⟩
  cases s with
  | inr t =>
    obtain ⟨out', pool', idx'⟩ := t
    obtain ⟨hbiEq, hliEq, rfl, rfl, rfl⟩ := hdone out' pool' idx' rfl
    cases Result.ok_injective h
    refine ⟨PoolExt.refl _, fun d0 c0 hx0 =>
      ⟨d0, c0, [], [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32],
        .nil, by simp, fun k d => ?_, rfl, by simp, rfl, fun i hi => by simp at hi⟩⟩
    constructor
    · intro hm; cases hm
    · rintro (⟨j, hj, hge, _, _⟩ | ⟨j, hj, hge, _⟩) <;> omega
  | inl u =>
    cases u
    obtain ⟨⟨inp1, bi1⟩, hloop0, h⟩ := bind_eq_ok h
    obtain ⟨hinp1, hbiLe1, hbi1Le, hskipped, hnotShad⟩ :=
      write_decls_loop1_loop0_spec out input img0 pool tn wr idx base_decls base_count
        input.env.decls loc li i1 i2 i3 hbdLen bi inp1 bi1 hbi hloop0
    have skippedRows : ∀ j (hj : j < base_count.val), bi.val ≤ j → j < bi1.val →
        Shadowed input.env.decls (rows[j]'(hrowsLen.symm ▸ hj)).1 :=
      fun j hj after before => (hrowsKey j hj).symm ▸ hskipped j hj after before
    have hinp1' := hinp1.symm; subst hinp1'
    obtain ⟨s1, hs1, h1⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h2⟩ := bind_eq_ok h1
    obtain ⟨s3, hs3, h3⟩ := bind_eq_ok h2
    cases s3 with
    | inr errT =>
      cases Result.ok_injective h3
      cases s2 with
      | inr step => cases Result.ok_injective hs3
      | inl failure =>
        cases Sum.inr.inj (Result.ok_injective hs3)
        cases s1 with
        | inl advice =>
          cases advice
          exact localDeclRefused hs2
        | inr baseResult =>
          cases Result.ok_injective hs2
          exact baseDeclRefused hs1
    | inl stepT =>
      obtain ⟨out1, pool1, wr1, idx1, bi2, li1⟩ := stepT
      have hs2Eq : s2 = .inr (out1, pool1, wr1, idx1, bi2, li1) := by
        cases s2 with
        | inl e => cases Result.ok_injective hs3
        | inr t => exact congrArg Sum.inr (Sum.inl.inj (Result.ok_injective hs3))
      subst hs2Eq
      -- Distinguish the two branches: base-record copy (s1 = inr (inr ...)) vs local-record encode (s1 = inl ())
      cases s1 with
      | inr s1r =>
        cases s1r with
        | inl _ => cases Result.ok_injective hs2
        | inr t1 =>
          cases Sum.inr.inj (Result.ok_injective hs2)
          -- Base-copy branch: bi1 < base_count, and either li = loc.len or base_key[bi1] < loc[li].1
          unfold chooseBaseDecl at hs1
          have hbi1Lt : bi1 < base_count := by
            by_cases hlt : bi1 < base_count
            · exact hlt
            · simp only [hlt, ↓reduceIte] at hs1; cases Result.ok_injective hs1
          simp only [hbi1Lt, ↓reduceIte] at hs1
          have hbi1LtN : bi1.val < base_count.val := hbi1Lt
          have hnotShBi1 : ¬ Shadowed input.env.decls (rows[bi1.val]'(by omega)).1 := by
            rw [hrowsKey bi1.val hbi1LtN]; exact hnotShad hbi1LtN
          obtain ⟨s2c, hs2c, hs1⟩ := bind_eq_ok hs1
          have hbaseSmaller : ∀ j (hj : j < loc.val.length), li.val ≤ j →
              (rows[bi1.val]'(by omega)).1.val < (loc.val[j]'hj).1.val := by
            cases s2c with
            | inr _ => cases Result.ok_injective hs1
            | inl _ =>
              unfold compareBaseDecl at hs2c
              by_cases hliEq : li = alloc.vec.Vec.len loc
              · intro j hj hge; have : li.val = loc.val.length := congrArg UScalar.val hliEq; omega
              · simp only [hliEq, ↓reduceIte] at hs2c
                obtain ⟨i6, hi6, hs2c⟩ := bind_eq_ok hs2c
                simp only [lift] at hi6; cases Result.ok_injective hi6
                obtain ⟨i7, hi7, hs2c⟩ := bind_eq_ok hs2c
                obtain ⟨⟨i8, d8⟩, hi8, hs2c⟩ := bind_eq_ok hs2c
                change (if i7 < i8 then _ else _) = _ at hs2c
                split at hs2c
                · rename_i hcmp
                  have hmul : (Usize.wrapping_mul bi1 8#usize).val = 8 * bi1.val := by
                    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
                    have hbd : 8 * bi1.val < 2 ^ UScalarTy.Usize.numBits := by
                      have := base_decls.property; have := usize_max_lt_pow; omega
                    have h8 : (8#usize : Usize).val = 8 := Usize.ofNatCore_val_eq _
                    rw [h8, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
                  have hi7Eq : i7 = (rows[bi1.val]'(by omega)).1 := by
                    rw [hrowsKey bi1.val hbi1LtN]
                    obtain ⟨_, hidx⟩ := slice_index_u32 hi7
                    simpa [hmul] using hidx
                  obtain ⟨hliLt, hi8Eq⟩ := vec_index_u32_decl hi8
                  have hi8Fst : i8 = (loc.val[li.val]'hliLt).1 := congrArg Prod.fst hi8Eq
                  have hltLi : (rows[bi1.val]'(by omega)).1.val < (loc.val[li.val]'hliLt).1.val := by
                    rw [← hi7Eq, ← hi8Fst]; exact hcmp
                  intro j hj hge
                  by_cases hje : j = li.val
                  · subst hje; exact hltLi
                  · have hlt2 := (List.pairwise_iff_getElem.mp hlocAsc) li.val j hliLt hj (by omega)
                    omega
                · cases Result.ok_injective hs2c
          cases s2c with
          | inr _ => cases Result.ok_injective hs1
          | inl _ =>
          unfold emitBaseDecl at hs1
          obtain ⟨i6, hi6, hs1⟩ := bind_eq_ok hs1
          obtain ⟨i7, hi7, hs1⟩ := bind_eq_ok hs1
          obtain ⟨i8, hi8, hs1⟩ := bind_eq_ok hs1
          simp only [lift] at hi6 hi7 hi8
          cases Result.ok_injective hi6; cases Result.ok_injective hi7; cases Result.ok_injective hi8
          obtain ⟨rec, hrec, hs1⟩ := bind_eq_ok hs1
          obtain ⟨wr1', hwr1', hs1⟩ := bind_eq_ok hs1
          simp only [lift] at hwr1'; cases Result.ok_injective hwr1'
          obtain ⟨i9, hi9, hs1⟩ := bind_eq_ok hs1
          obtain ⟨i10, hi10, hs1⟩ := bind_eq_ok hs1
          obtain ⟨i11, hi11, hs1⟩ := bind_eq_ok hs1
          simp only [lift] at hi11; cases Result.ok_injective hi11
          obtain ⟨⟨_, idxBack⟩, hidxMut, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨rW, out1'⟩, hWrite, hs1⟩ := bind_eq_ok hs1
          cases rW with
          | Err _ => cases Result.ok_injective hs1
          | Ok _ =>
          obtain ⟨bi2', hbi2', hs1⟩ := bind_eq_ok hs1
          simp only [lift] at hbi2'; cases Result.ok_injective hbi2'
          obtain ⟨houtEq, hpoolEq, hwrEq, hidxEq, hbiEq, hliEq⟩ :
              out1' = out1 ∧ pool = pool1 ∧ Usize.wrapping_add wr 1#usize = wr1 ∧
              idxBack i9 = idx1 ∧ Usize.wrapping_add bi1 1#usize = bi2 ∧ li = li1 := by
            simpa only [Result.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] using hs1
          rw [← houtEq, ← hpoolEq, ← hwrEq, ← hidxEq, ← hbiEq, ← hliEq] at h3
          have hmul : (Usize.wrapping_mul bi1 8#usize).val = 8 * bi1.val := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
            have hbd : 8 * bi1.val < 2 ^ UScalarTy.Usize.numBits := by
              have := base_decls.property; have := usize_max_lt_pow; omega
            have h8 : (8#usize : Usize).val = 8 := Usize.ofNatCore_val_eq _
            rw [h8, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
          have hadd8 : (Usize.wrapping_add (Usize.wrapping_mul bi1 8#usize) 8#usize).val =
              8 * bi1.val + 8 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def, hmul]
            have h8 : (8#usize : Usize).val = 8 := Usize.ofNatCore_val_eq _
            have hbd : 8 * bi1.val + 8 < 2 ^ UScalarTy.Usize.numBits := by
              have := base_decls.property; have := usize_max_lt_pow; omega
            rw [h8, Nat.mod_eq_of_lt hbd]
          obtain ⟨_, _, hrecVal⟩ := slice_index_range_u32 hrec
          rw [hmul, hadd8, show 8 * bi1.val + 8 - 8 * bi1.val = 8 from by omega] at hrecVal
          have hrecLen : rec.val.length = 8 := by rw [hrecVal]; simp; omega
          have hi10Eq : i10 = (rows[bi1.val]'(by omega)).1 := by
            obtain ⟨_, h0⟩ := slice_index_u32 hi10
            rw [hrowsKey bi1.val hbi1LtN]
            have h0v : (0#usize : Usize).val = 0 := Usize.ofNatCore_val_eq _
            simp only [h0v] at h0
            rw [h0]
            simp only [hrecVal, List.getElem_take, List.getElem_drop, Nat.add_zero]
          obtain ⟨hkLt, hidxBack⟩ := vec_index_mut_spec hidxMut
          rw [usize_cast_u32_val] at hkLt hidxBack
          have hwrLt : wr.val < Usize.max := by
            have h1 := hbaseMin bi1.val hbi1LtN hbiLe1 hnotShBi1
            have h2 : (rows[bi1.val]'(by omega)).1.val < idx.val.length := by rw [← hi10Eq]; exact hkLt
            exact (Nat.lt_of_le_of_lt (by omega) h2).trans_le idx.property
          have hwr1Val : (Usize.wrapping_add wr 1#usize).val = wr.val + 1 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            have h1v : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
            have hbd : wr.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have := usize_max_lt_pow; omega
            rw [h1v, Nat.mod_eq_of_lt hbd]
          have hi9Val : i9.val = wr.val + 1 := by rw [narrow_val hi9, hwr1Val]
          have hbi2Val : (Usize.wrapping_add bi1 1#usize).val = bi1.val + 1 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            have h1v : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
            have hbd : bi1.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have := base_count.hBounds; omega
            rw [h1v, Nat.mod_eq_of_lt hbd]
          set curEntry := rows[bi1.val]'(by omega)
          have hcurMin : minKey ≤ curEntry.1.val := hbaseMin bi1.val hbi1LtN hbiLe1 hnotShBi1
          have ih' := ih ((base_count.val - (Usize.wrapping_add bi1 1#usize).val) + (loc.val.length - li.val))
            (by omega) out1' pool (Usize.wrapping_add wr 1#usize) (idxBack i9)
            (Usize.wrapping_add bi1 1#usize) li res rfl h3 (by omega) hli (curEntry.1.val + 1) (by omega)
            (fun j hj hge _ => by
              have hlt := (List.pairwise_iff_getElem.mp hrowsAsc) bi1.val j (by omega) (by omega) (by omega)
              exact hlt)
            (fun j hj hge => hbaseSmaller j hj hge)
          cases res with
          | inl _ => exact ih'
          | inr resT =>
            obtain ⟨out', pool', idx'⟩ := resT
            obtain ⟨hpeRest, hrest⟩ := ih'
            have keysUpdate := congrArg wordsN (hidxBack i9)
            rw [wordsN_set, hi9Val, hi10Eq] at keysUpdate
            have headRead : DeclRecordRead baseImg pool' curEntry rec.val := by
              intro b dir Wd Bd idxPos hpr hpin hbpp hrecAt
              obtain ⟨row, hdecB, hdkB, hrecB⟩ := hrowsDec bi1.val hbi1LtN
              rw [← hrecVal] at hrecB
              exact ⟨row, decodeDecl_base_copy hb hpr hbpp hrecB hrecAt hdecB, hdkB⟩
            rw [hwr1Val, hbi2Val] at hrest
            exact ⟨hpeRest, prependDeclWrite hs hWrite keysUpdate hcurMin hrecLen headRead
              (nextBaseDeclMembers hbi1LtN hbiLe1 skippedRows hnotShBi1) hrest⟩
      | inl _ =>
        -- Local-encode branch (or empty tail when all remaining base entries were shadowed and li = loc.len)
        unfold emitLocalDecl at hs2
        by_cases hliLt : li < alloc.vec.Vec.len loc
        · simp only [hliLt, ↓reduceIte] at hs2
          have hliLtN : li.val < loc.val.length := hliLt
          obtain ⟨⟨nm, d⟩, hlocIdx, hs2⟩ := bind_eq_ok hs2
          obtain ⟨hliLt2, hlocEq⟩ := vec_index_u32_decl hlocIdx
          have hnmEq : nm = (loc.val[li.val]'hliLtN).1 := congrArg Prod.fst hlocEq
          have hdEq : d = (loc.val[li.val]'hliLtN).2 := congrArg Prod.snd hlocEq
          have hlocLookup : input.env.decls.«local».contents.lookup nm = some d :=
            (hlocMem nm d).mp (by rw [hnmEq, hdEq]; exact List.getElem_mem hliLtN)
          have hlocLookMap : lookupDeclInMap input.env.decls nm = Result.ok (some d) :=
            lookup_local ((finite_lookup_some _ nm d).mp hlocLookup)
          have hnmName : d.«name» = nm := hok.writerInput.keyName nm d hlocLookMap
          have hlocSmaller := localDeclBeforeBase hbdLen hrowsLen hrowsAsc hrowsKey hliLtN hnmEq
            hlocLookup hnotShad hs1
          obtain ⟨d1, hd1, hs2⟩ := bind_eq_ok hs2
          simp only [lift, alloc.sync.Arc.deref] at hd1; cases Result.ok_injective hd1
          obtain ⟨⟨rec, poolMid⟩, hEnc, hs2⟩ := bind_eq_ok hs2
          obtain ⟨wr1', hwr1', hs2⟩ := bind_eq_ok hs2
          simp only [lift] at hwr1'; cases Result.ok_injective hwr1'
          obtain ⟨i6, hi6, hs2⟩ := bind_eq_ok hs2
          obtain ⟨i7, hi7, hs2⟩ := bind_eq_ok hs2
          simp only [lift] at hi7; cases Result.ok_injective hi7
          obtain ⟨⟨_, idxBack⟩, hidxMut, hs2⟩ := bind_eq_ok hs2
          obtain ⟨sl, hsl, hs2⟩ := bind_eq_ok hs2
          simp only [lift] at hsl; cases Result.ok_injective hsl
          obtain ⟨⟨rW, out1'⟩, hWrite, hs2⟩ := bind_eq_ok hs2
          cases rW with
          | Err _ => cases Result.ok_injective hs2
          | Ok _ =>
          obtain ⟨li1', hli1', hs2⟩ := bind_eq_ok hs2
          simp only [lift] at hli1'; cases Result.ok_injective hli1'
          obtain ⟨houtEq, hpoolEq, hwrEq, hidxEq, hbiEq, hliEq⟩ :
              out1' = out1 ∧ poolMid = pool1 ∧ Usize.wrapping_add wr 1#usize = wr1 ∧
              idxBack i6 = idx1 ∧ bi1 = bi2 ∧ Usize.wrapping_add li 1#usize = li1 := by
            simpa only [Result.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] using hs2
          rw [← houtEq, ← hpoolEq, ← hwrEq, ← hidxEq, ← hbiEq, ← hliEq] at h3
          obtain ⟨hkLt, hidxBack⟩ := vec_index_mut_spec hidxMut
          rw [usize_cast_u32_val] at hkLt hidxBack
          have hcurMin : minKey ≤ nm.val := by rw [hnmEq]; exact hlocMin li.val hliLtN (Nat.le_refl _)
          have hwrLt : wr.val < Usize.max := by
            have lengthBound := idx.property
            clear * - hkLt lengthBound hwrMin hcurMin
            omega
          have hwr1Val : (Usize.wrapping_add wr 1#usize).val = wr.val + 1 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            have h1v : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
            have hbd : wr.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have := usize_max_lt_pow; omega
            rw [h1v, Nat.mod_eq_of_lt hbd]
          have hi6Val : i6.val = wr.val + 1 := by rw [narrow_val hi6, hwr1Val]
          have hli1Val : (Usize.wrapping_add li 1#usize).val = li.val + 1 := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            have h1v : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
            have hbd : li.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have := loc.property; have := usize_max_lt_pow; omega
            rw [h1v, Nat.mod_eq_of_lt hbd]
          obtain ⟨hpeMid, hrecReads⟩ := decl_record_reads hEnc
          have ih' := ih ((base_count.val - bi1.val) + (loc.val.length - (Usize.wrapping_add li 1#usize).val))
            (by omega) out1' poolMid (Usize.wrapping_add wr 1#usize) (idxBack i6)
            bi1 (Usize.wrapping_add li 1#usize) res rfl h3 hbi1Le (by omega) (nm.val + 1) (by omega)
            (fun j hj hge _ => hlocSmaller j hj hge)
            (fun j hj hge => by
              have hlt := (List.pairwise_iff_getElem.mp hlocAsc) li.val j hliLtN hj (by omega)
              rw [hnmEq]; exact hlt)
          cases res with
          | inl _ => exact ih'
          | inr resT =>
            obtain ⟨out', pool', idx'⟩ := resT
            obtain ⟨hpeRest, hrest⟩ := ih'
            have keysUpdate := congrArg wordsN (hidxBack i6)
            rw [wordsN_set, hi6Val] at keysUpdate
            have headRead : DeclRecordRead baseImg pool' (nm, d) (Array.to_slice rec).val := by
              intro b dir Wd Bd idxPos hpr hpin hbpp hrecAt
              obtain ⟨row, decoded, declared⟩ :=
                hrecReads b dir Wd Bd idxPos hpr (hpin.of_ext hpeRest) (by simpa [Array.to_slice] using hrecAt)
              have same : { d with «name» := nm } = d := by
                rw [← hnmName]
              exact ⟨row, decoded, same ▸ declared⟩
            rw [hwr1Val, hli1Val] at hrest
            have recordLen : (Array.to_slice rec).val.length = 8 := by
              simp [Array.to_slice]
            exact ⟨hpeMid.trans hpeRest, prependDeclWrite (entry := (nm, d)) (rec := Array.to_slice rec)
              hs hWrite keysUpdate hcurMin recordLen headRead
              (nextLocalDeclMembers hliLtN hbiLe1 skippedRows hlocEq) hrest⟩
        · -- Empty step: li = loc.val.length and all remaining base entries were skipped (bi1 = base_count)
          simp only [hliLt, ↓reduceIte] at hs2
          obtain ⟨houtEq, hpoolEq, hwrEq, hidxEq, hbiEq, hliEq⟩ :
              out = out1 ∧ pool = pool1 ∧ wr = wr1 ∧ idx = idx1 ∧ bi1 = bi2 ∧ li = li1 := by
            simpa only [Result.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] using hs2
          rw [← houtEq, ← hpoolEq, ← hwrEq, ← hidxEq, ← hbiEq, ← hliEq] at h3
          have hliEq : li = alloc.vec.Vec.len loc := UScalar.eq_of_val_eq
            (Nat.le_antisymm hli (Nat.le_of_not_lt hliLt))
          have hbi1End : ¬ bi1 < base_count := by
            intro remaining
            have skipped : emitBaseDecl wi si out pool wr idx base_decls bi1 li = Result.ok (.inl ()) := by
              simpa only [chooseBaseDecl, remaining, ↓reduceIte, compareBaseDecl, hliEq, Std.bind_ok] using hs1
            exact emitBaseDecl_ne_skipped skipped
          change snapshot.encode.write_decls_loop1 wi si out input img0 pool tn wr idx
            base_decls base_count input.env.decls loc bi1 li i1 i2 i3 = Result.ok res at h3
          rw [writeDeclsLoop_step] at h3
          simp only [hbi1End, hliLt, ↓reduceIte, Std.bind_ok] at h3
          cases Result.ok_injective h3
          refine ⟨PoolExt.refl _, fun d0 c0 hx0 => ⟨d0, c0, [], [], hx0, Nat.le_refl _,
            fun j hj => rfl, by simp [leBytes32], .nil, by simp, fun k d => ?_,
            rfl, by simp, rfl, fun i inEntries => by exact (Nat.not_lt_zero i inEntries).elim⟩⟩
          constructor
          · intro member; cases member
          · rintro (⟨j, hj, hge, unshadowed, _⟩ | ⟨j, hj, hge, _⟩)
            · have through : base_count.val ≤ bi1.val := Nat.le_of_not_lt hbi1End
              exact (unshadowed ((hrowsKey j hj).symm ▸ hskipped j hj hge (hj.trans_le through))).elim
            · rw [hliEq] at hge
              exact (Nat.not_lt_of_ge hge hj).elim

private theorem extendingBaseDeclRows {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hok : WriterStoreOK input) (hb : ExtendingBaseWitness input baseImg)
    {base_decls : Slice U32} {base_count : Usize}
    (hbd : flat.Image.u32s (alloc.sync.Arc.deref baseImg) flat.DECLS = Result.ok base_decls)
    (hbc : flat.Image.records (alloc.sync.Arc.deref baseImg) flat.DECLS = Result.ok base_count) :
    ∃ (rows : List (U32 × env.Decl)) (rowLength : rows.length = base_count.val)
      (sectionLength : base_decls.val.length = 8 * base_count.val),
      rows.Pairwise (fun left right => left.1.val < right.1.val) ∧
      (∀ j (within : j < base_count.val),
        (rows[j]'(rowLength.symm ▸ within)).1 = base_decls.val[8 * j]'(by omega)) ∧
      (∀ j (within : j < base_count.val),
        ∃ row, decodeDecl (bytesOf hb.all) hb.baseDir j = some ((rows[j]'(rowLength.symm ▸ within)).1.val, row) ∧
          declK row = some (rows[j]'(rowLength.symm ▸ within)).2 ∧
          record (bytesOf hb.all) hb.baseDir DECLS 8 j = some (wordsN ((base_decls.val.drop (8 * j)).take 8))) ∧
      ∀ k, (∀ d, (k, d) ∈ rows → ¬ Shadowed input.env.decls k →
          lookupDeclInMap input.env.decls k = Result.ok (some d)) ∧
        ((∀ d, (k, d) ∉ rows) → ¬ Shadowed input.env.decls k → lookupDeclInMap input.env.decls k = Result.ok none) := by
  have hreadD := base_image_reads hb.loaded (sec := flat.DECLS)
    (by rw [sec_DECLS_val]; decide) (by rw [sec_DECLS_val]; decide)
  obtain ⟨bc', hbc', hbcVal⟩ := hreadD.2.1
  rw [Result.ok_injective (hbc'.symm.trans hbc), show flat.DECLS.val = DECLS from sec_DECLS_val] at hbcVal
  have hbdLen : base_decls.val.length = 8 * base_count.val := by
    obtain ⟨sbD, hsbD, -⟩ := hreadD.1
    have hsec := base_section_of hb.loaded (by rw [sec_DECLS_val]; decide) (by rw [sec_DECLS_val]; decide) hsbD hbc
    have h4 := base_u32s_length hsbD hbd
    have hw : widths.getD (flat.DECLS.val - 1) 0 = 32 := by rw [sec_DECLS_val]; decide
    rw [hw] at hsec
    omega
  obtain ⟨dP, pairs, hldP, hdecAll, hVdecls⟩ := decodeProjection_decls hb.decoded
  have hdPEq : dP = hb.baseDir := by
    obtain ⟨_, _, _, hldL, _⟩ := hb.loaded
    exact loadDirectory_det hldP hldL
  subst hdPEq
  obtain ⟨hpairsSize, hpairsAt⟩ := decodeAll_at hdecAll
  have hVsize : hb.baseV.decls.size = base_count.val := by
    rw [hVdecls, Array.size_map, hpairsSize, hbcVal]
  obtain ⟨fa, hfa, hfaLen, hfaBase⟩ := hb.declsFlat
  obtain ⟨rows, hrowsLen, hrowsUnc, hrowsNodup, hrowsLookup⟩ := hok.writerInput.flat fa hfa
  have hrowsLenBc : rows.length = base_count.val := by omega
  have hrowsAt : ∀ j (hj : j < base_count.val),
      (rows[j]'(by omega)).1.val = (hb.baseV.decls[j]'(by omega)).name ∧
      declK (hb.baseV.decls[j]'(by omega)) = some (rows[j]'(by omega)).2 := by
    intro j hj
    let ju : Usize := Usize.ofNatCore j (by have := base_count.hBounds; omega)
    have hjuVal : ju.val = j := Usize.ofNatCore_val_eq _
    obtain ⟨k, d, hk, hd, hbu⟩ := hfaBase ju (by omega)
    have hbu2 := hrowsUnc ju (by omega)
    have hEq := baseUncached_det hbu hbu2
    simp only [hjuVal] at hk hd hEq
    rw [← hEq]
    exact ⟨hk, hd⟩
  have hbaseRec : ∀ j (hj : j < base_count.val),
      record (bytesOf hb.all) hb.baseDir DECLS 8 j =
        some (wordsN ((base_decls.val.drop (8 * j)).take 8)) := by
    intro j hj
    unfold record u32Slice
    have hdiv : (hb.baseDir.hi DECLS - hb.baseDir.lo DECLS) / 4 = base_decls.val.length := by
      have hl := base_image_u32s_len hb.loaded (sec := flat.DECLS)
        (by rw [sec_DECLS_val]; decide) (by rw [sec_DECLS_val]; decide) hbd
      rw [show flat.DECLS.val = DECLS from sec_DECLS_val] at hl; exact hl.symm
    rw [ite_eq_left (by omega)]
    have hmapM : ∀ (m : Nat), m ≤ 8 →
        (List.range m).mapM (fun k => u32At (bytesOf hb.all) hb.baseDir DECLS (j * 8 + k)) =
          some (wordsN ((base_decls.val.drop (8 * j)).take m)) := by
      intro m
      induction m with
      | zero => intro _; simp [wordsN]
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.mapM_append, ih (by omega)]
        have hu := hreadD.2.2.2.1 base_decls hbd (j * 8 + m) (by omega)
        rw [show flat.DECLS.val = DECLS from sec_DECLS_val] at hu
        rw [List.mapM_cons, List.mapM_nil, hu]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1
        rw [show ((base_decls.val.drop (8 * j)).take (m + 1)) =
            (base_decls.val.drop (8 * j)).take m ++ [base_decls.val[8 * j + m]'(by omega)] from by
          rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]]
        simp [wordsN, Nat.mul_comm j 8]
    exact hmapM 8 (Nat.le_refl _)
  have hrowsKey : ∀ j (hj : j < base_count.val),
      (rows[j]'(by omega)).1 = base_decls.val[8 * j]'(by omega) := by
    intro j hj
    apply UScalar.eq_of_val_eq
    rw [(hrowsAt j hj).1]
    have hdecJ := hpairsAt j (by omega)
    obtain ⟨words, read, hnm, hfst⟩ :=
      decodeDecl_record_key (k := (pairs[j]'(by omega)).1) (row := (pairs[j]'(by omega)).2) hdecJ
    have hrowEq : (pairs[j]'(by omega)).2 = hb.baseV.decls[j]'(by omega) := by
      simp only [hVdecls, Array.getElem_map]
    rw [← hrowEq, ← hfst]
    rw [hbaseRec j hj] at read
    cases Option.some.inj read
    unfold Leap.Image.idx at hnm
    simp only [wordsN, List.getElem?_map, List.getElem?_take, List.getElem?_drop,
      show (0 : Nat) < 8 by decide, ↓reduceIte, Nat.add_zero,
      List.getElem?_eq_getElem (show 8 * j < base_decls.val.length by omega),
      Option.map_some, Option.some.injEq] at hnm
    exact hnm.symm
  have hrowsAsc : rows.Pairwise (fun a b => a.1.val < b.1.val) := by
    have hbaseAsc : hb.baseV.decls.toList.Pairwise (fun a b => a.name < b.name) := by
      obtain ⟨-, -, -, -, -, -, hasc, -⟩ := hb.derived.1
      exact hasc
    rw [List.pairwise_iff_getElem] at hbaseAsc ⊢
    intro i j hi hj hij
    rw [(hrowsAt i (by omega)).1, (hrowsAt j (by omega)).1]
    exact hbaseAsc i j
      (by simpa only [Array.length_toList, hVsize, ← hrowsLenBc] using hi)
      (by simpa only [Array.length_toList, hVsize, ← hrowsLenBc] using hj) hij
  have hrowsDec : ∀ j (hj : j < base_count.val),
      ∃ row, decodeDecl (bytesOf hb.all) hb.baseDir j = some ((rows[j]'(by omega)).1.val, row) ∧
        declK row = some (rows[j]'(by omega)).2 ∧
        record (bytesOf hb.all) hb.baseDir DECLS 8 j =
          some (wordsN ((base_decls.val.drop (8 * j)).take 8)) := by
    intro j hj
    have hdecJ := hpairsAt j (by omega)
    have hfst : (pairs[j]'(by omega)).1 = (pairs[j]'(by omega)).2.name := decodeDecl_fst_eq_name hdecJ
    have hrowEq : (pairs[j]'(by omega)).2 = hb.baseV.decls[j]'(by omega) := by
      simp only [hVdecls, Array.getElem_map]
    refine ⟨hb.baseV.decls[j]'(by omega), ?_, (hrowsAt j hj).2, hbaseRec j hj⟩
    rw [(hrowsAt j hj).1, ← hrowEq, ← hfst]; exact hdecJ
  exact ⟨rows, hrowsLenBc, hbdLen, hrowsAsc, hrowsKey, hrowsDec, hrowsLookup⟩

theorem writeDeclsExtendingSpec : WriteDeclsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 p0 p1 tn idx hsort hs hok ⟨hb⟩ htnVal hcall
  unfold snapshot.encode.write_decls at hcall
  obtain ⟨idx0, hidx0, hcall⟩ := bind_eq_ok hcall
  have hidx0Val : idx0.val = List.replicate tn.val 0#u32 := by
    have hsp := alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 tn rfl
    rw [hidx0] at hsp
    exact (by simpa using hsp : idx0.val = List.replicate tn.val 0#u32 ∧ _).1
  have hidx0Words : wordsN idx0.val = List.replicate tn.val 0 := by
    rw [hidx0Val, wordsN, List.map_replicate]; rfl
  simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hcall
  obtain ⟨base_decls, hbd, hcall⟩ := bind_eq_ok hcall
  obtain ⟨base_count, hbc, hcall⟩ := bind_eq_ok hcall
  obtain ⟨decls, hdecls, hcall⟩ := bind_eq_ok hcall
  have hdeclsEq : decls = input.env.decls := by
    unfold env.Environment.impl.decls at hdecls; exact (Result.ok_injective hdecls).symm
  subst hdeclsEq
  obtain ⟨loc, hloc, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hlocAsc, hlocMem⟩ := sortedLocalEntriesSpec input.env.decls loc hsort hloc
  obtain ⟨sLoop, hloop, hcall⟩ := bind_eq_ok hcall
  obtain ⟨rows, hrowsLenBc, hbdLen, hrowsAsc, hrowsKey, hrowsDec, hrowsLookup⟩ :=
    extendingBaseDeclRows hok hb hbd hbc
  have hspec := write_decls_loop1_spec wi si abs hs input baseImg hok hb
    base_decls base_count rows loc hbdLen hrowsLenBc hrowsAsc hrowsKey hrowsDec hlocAsc hlocMem
    baseImg tn flat.DECLS flat.DECLS baseImg
    ((base_count.val - (0#usize : Usize).val) + (loc.val.length - (0#usize : Usize).val))
    x0 p0 0#usize idx0 0#usize 0#usize sLoop rfl hloop
    (by scalar_tac) (by scalar_tac) 0 (by scalar_tac)
    (fun _ _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  cases sLoop with
  | inl errT =>
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact absurd hOk (hspec idx)
  | inr resT =>
    obtain ⟨out', pool', idx'⟩ := resT
    obtain ⟨hidxEq, hpair⟩ := Prod.mk.inj (Result.ok_injective hcall)
    obtain ⟨houtEq, hpoolEq⟩ := Prod.mk.inj hpair
    cases core.result.Result.Ok.inj hidxEq
    subst houtEq hpoolEq
    obtain ⟨hpe, hmain⟩ := hspec
    refine ⟨hpe, fun d0 c0 hx0 => ?_⟩
    obtain ⟨d1, c1, es, recs, hx1, hdm, hother, hsec, hasc, _, hmem, hlen, h8, hidx, hdec⟩ :=
      hmain d0 c0 hx0
    have hmemIff : ∀ k d, (k, d) ∈ es ↔ lookupDeclInMap input.env.decls k = Result.ok (some d) := by
      intro k d
      rw [hmem k d]
      constructor
      · rintro (⟨j, hj, _, hnsh, hjEq⟩ | ⟨j, hj, _, hjEq⟩)
        · exact (hrowsLookup k).1 d (hjEq ▸ List.getElem_mem (by omega))
            (by rwa [show (rows[j]'(by omega)).1 = k from congrArg Prod.fst hjEq] at hnsh)
        · exact lookup_local ((finite_lookup_some _ k d).mp ((hlocMem k d).mp (hjEq ▸ List.getElem_mem hj)))
      · intro hlook
        by_cases hlocC : ∃ v, input.env.decls.«local».contents.lookup k = some v
        · obtain ⟨v, hv⟩ := hlocC
          have hlk := lookup_local ((finite_lookup_some _ k v).mp hv)
          have hvd : v = d := Option.some.inj (Result.ok_injective (hlk.symm.trans hlook))
          subst hvd
          obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem ((hlocMem k v).mpr hv)
          exact .inr ⟨j, hj, Nat.zero_le _, hjEq⟩
        · have hlocNone : ∀ v, (k, v) ∉ input.env.decls.«local».contents.entries := by
            intro v hv; exact hlocC ⟨v, (finite_lookup_some _ k v).mpr hv⟩
          by_cases hrem : k ∈ input.env.decls.removed.map.contents.entries.map Prod.fst
          · rw [lookup_removed hlocNone hrem] at hlook; cases Result.ok_injective hlook
          · have hnsh : ¬ Shadowed input.env.decls k := by
              rintro (⟨v, hv⟩ | hr)
              · exact hlocNone v hv
              · exact hrem hr
            by_cases hin : ∃ v, (k, v) ∈ rows
            · obtain ⟨v, hv⟩ := hin
              have hlk := (hrowsLookup k).1 v hv hnsh
              have hvd : v = d := Option.some.inj (Result.ok_injective (hlk.symm.trans hlook))
              subst hvd
              obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hv
              have hkEq : (rows[j]'hj).1 = k := congrArg Prod.fst hjEq
              exact .inl ⟨j, by omega, Nat.zero_le _, hkEq ▸ hnsh, hjEq⟩
            · rw [(hrowsLookup k).2 (fun v hv => hin ⟨v, hv⟩) hnsh] at hlook
              cases Result.ok_injective hlook
    refine ⟨d1, c1, es, recs, hx1, hdm, hother, hsec, hasc, hmemIff, fun k hnot => ?_,
      hlen, h8, by simpa [hidx0Words] using hidx, fun b dir Wd Bd hpr hpin hbpp hcnt hrec i hi =>
        hdec i hi (by omega) b dir Wd Bd i hpr hpin hbpp (hrec i (by omega))⟩
    by_cases hlocC : ∃ v, input.env.decls.«local».contents.lookup k = some v
    · obtain ⟨v, hv⟩ := hlocC
      exact absurd ((hmemIff k v).mpr (lookup_local ((finite_lookup_some _ k v).mp hv))) (hnot v)
    · have hlocNone : ∀ v, (k, v) ∉ input.env.decls.«local».contents.entries := by
        intro v hv; exact hlocC ⟨v, (finite_lookup_some _ k v).mpr hv⟩
      by_cases hrem : k ∈ input.env.decls.removed.map.contents.entries.map Prod.fst
      · exact lookup_removed hlocNone hrem
      · have hnsh : ¬ Shadowed input.env.decls k := by
          rintro (⟨v, hv⟩ | hr)
          · exact hlocNone v hv
          · exact hrem hr
        refine (hrowsLookup k).2 (fun v hv => ?_) hnsh
        exact hnot v ((hmemIff k v).mpr ((hrowsLookup k).1 v hv hnsh))

end decls_extending

end DeclsExtendingProof

theorem writeDeclsExtendingSpec : WriteDeclsExtendingSpec :=
  DeclsExtendingProof.writeDeclsExtendingSpec

/-! ### 8. Proof of `writeHintsExtendingSpec` -/

namespace HintsExtendingProof

section hints_extending

private theorem sec_HINTS_val : flat.HINTS.val = HINTS := by
  unfold flat.HINTS HINTS; scalar_tac

private theorem sec_HINT_TABLE_val : flat.HINT_TABLE.val = HINT_TABLE := by
  unfold flat.HINT_TABLE HINT_TABLE; scalar_tac

private theorem sec_PACKED_NODES_val : flat.PACKED_NODES.val = PACKED_NODES := by
  unfold flat.PACKED_NODES PACKED_NODES; scalar_tac

private theorem sec_NAMES_val : flat.NAMES.val = NAMES := by
  unfold flat.NAMES NAMES; scalar_tac

private theorem usize_max_lt_pow_h : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp [Usize.max, UScalarTy.numBits, Usize.numBits]

private theorem usize_cast_u32_val_h (k : U32) : (UScalar.cast UScalarTy.Usize k).val = k.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))

private theorem u32_cast_usize_val_h {u : Usize} (hu : u.val ≤ U32.max) :
    (UScalar.cast UScalarTy.U32 u).val = u.val := by
  have hlt : u.val < 2 ^ UScalarTy.U32.numBits := by
    simp [U32.max, U32.numBits, UScalarTy.numBits] at hu ⊢; omega
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]

private theorem u32_checked_add_some {a b c : U32} (h : U32.checked_add a b = some c) :
    c.val = a.val + b.val ∧ a.val + b.val ≤ U32.max := by
  have hsp := U32.checked_add_bv_spec a b
  rw [h] at hsp
  exact ⟨by have := hsp.2; scalar_tac, by have := hsp.1; simp [U32.max, U32.numBits] at *; omega⟩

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

private theorem opt_some_bind_h {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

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

private theorem slice_index_u32_h {s : Slice U32} {i : Usize} {v : U32}
    (h : Slice.index_usize s i = Result.ok v) :
    ∃ (hi : i.val < s.val.length), v = s.val[i.val]'hi := by
  unfold Slice.index_usize at h
  split at h
  · exact (fail_not_ok h).elim
  · rename_i x hx
    cases Result.ok_injective h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hlt, hget.symm⟩

private theorem slice_index_range_u32_h {s rec : Slice U32} {lo hi : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) s
      { start := lo, «end» := hi } = Result.ok rec) :
    lo.val ≤ hi.val ∧ hi.val ≤ s.val.length ∧
      rec.val = (s.val.drop lo.val).take (hi.val - lo.val) := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hc
    cases Result.ok_injective h
    exact ⟨hc.1, hc.2, by simp [Slice.from_val, List.slice]⟩
  · exact (fail_not_ok h).elim

private theorem slice_index_rangeFrom_u32_h {s rec : Slice U32} {lo : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) s
      { start := lo } = Result.ok rec) :
    lo.val ≤ s.val.length ∧ rec.val = s.val.drop lo.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index at h
  dsimp only at h
  split at h
  · rename_i hc
    cases Result.ok_injective h
    exact ⟨hc, by simp [Slice.drop]⟩
  · exact (fail_not_ok h).elim

private theorem hint_range {s sl : Slice (U32 × U32)}
    {back : Slice (U32 × U32) → Slice (U32 × U32)} {lo hi : Usize}
    (h : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice (U32 × U32)) s
      { start := lo, «end» := hi } = Result.ok (sl, back)) :
    lo.val ≤ hi.val ∧ hi.val ≤ s.val.length ∧
    sl.val = (s.val.drop lo.val).take (hi.val - lo.val) ∧
    ∀ t : Slice (U32 × U32), t.val.length = sl.val.length →
      (back t).val = s.val.take lo.val ++ t.val ++ s.val.drop hi.val := by
  unfold core.slice.index.Slice.index_mut at h
  dsimp only [core.slice.index.SliceIndexRangeUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h
  split at h
  · rename_i hcond
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hle : lo.val ≤ hi.val := hcond.1
    have hhi : hi.val ≤ s.val.length := hcond.2
    refine ⟨hle, hhi, by simp [Slice.from_val, List.slice], ?_⟩
    intro t ht
    simp only [Slice.from_val, List.slice, List.length_take, List.length_drop] at ht
    have hlen : t.val.length = hi.val - lo.val := by omega
    simp only [Slice.from_val, List.setSlice!, hlen,
      Nat.min_eq_left (by omega : hi.val - lo.val ≤ s.val.length - lo.val),
      List.take_of_length_le (by omega : t.val.length ≤ hi.val - lo.val),
      show lo.val + (hi.val - lo.val) = hi.val by omega, List.append_assoc]
  · exact (fail_not_ok h).elim

private theorem hint_set_word {s : Slice (U32 × U32)} {i : Usize} {x : U32 × U32}
    {back : U32 × U32 → Slice (U32 × U32)}
    (h : Slice.index_mut_usize s i = Result.ok (x, back)) (word : U32)
    (hp : ∀ j (hj : j < s.val.length), j < i.val → (s.val[j]'hj).1 = word) :
    ∀ j (hj : j < (back (word, x.2)).val.length),
      j < i.val + 1 → ((back (word, x.2)).val[j]'hj).1 = word := by
  unfold Slice.index_mut_usize at h
  obtain ⟨y, _, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  simp only [Slice.set_val_eq, List.length_set]
  intro j hj hj'
  rw [List.getElem_set]
  split
  · rfl
  · exact hp j hj (by omega)

private theorem hint_uniform {s : List (U32 × U32)} {word : U32}
    (h : ∀ j (hj : j < s.length), (s[j]'hj).1 = word) :
    (s.map Prod.snd).map (fun id => (word, id)) = s := by
  apply List.ext_getElem
  · simp
  intro i h1 h2
  rw [List.getElem_map, List.getElem_map]
  exact Prod.ext (h i h2).symm rfl

private theorem hint_scan_uniform {s a : List (U32 × U32)} {word : U32} {lo hi : Nat}
    (ha : a = (s.drop lo).take (hi - lo))
    (h : ∀ j (hj : j < s.length), lo ≤ j → j < hi → (s[j]'hj).1 = word) :
    (a.map Prod.snd).map (fun id => (word, id)) = a := by
  apply hint_uniform
  subst a
  intro j hj
  rw [List.getElem_take, List.getElem_drop]
  simp only [List.length_take, List.length_drop] at hj
  exact h _ _ (by omega) (by omega)

private theorem hint_range_perm {s a b : List (U32 × U32)} {lo hi : Nat} {word : U32}
    (hle : lo ≤ hi) (ha : a = (s.drop lo).take (hi - lo))
    (h : ∀ j (hj : j < s.length), lo ≤ j → j < hi → (s[j]'hj).1 = word)
    (hids : (b.map Prod.snd).Perm (a.map Prod.snd)) :
    (s.take lo ++ (b.map Prod.snd).map (fun id => (word, id)) ++ s.drop hi).Perm s := by
  have heq : s.take lo ++ a ++ s.drop hi = s := by
    rw [ha, List.append_assoc, ← show (s.drop lo).drop (hi - lo) = s.drop hi by
      rw [List.drop_drop, show lo + (hi - lo) = hi by omega]]
    rw [List.take_append_drop, List.take_append_drop]
  have hp := hids.map (fun id => (word, id))
  rw [hint_scan_uniform ha h] at hp
  exact ((hp.append_left _).append_right _).trans (by rw [heq])

private theorem hint_succ {s : Slice (U32 × U32)} {i : Usize} (hlt : i < Slice.len s) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
  have hbd : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have := s.property
    have := usize_max_lt_pow_h
    change i.val < s.val.length at hlt
    omega
  rw [h1u, Nat.mod_eq_of_lt hbd]

private theorem hint_set_id {s : Slice (U32 × U32)} {i : Usize} {x : U32 × U32}
    {back : U32 × U32 → Slice (U32 × U32)}
    (h : Slice.index_mut_usize s i = Result.ok (x, back)) (word : U32) :
    (back (word, x.2)).val.map Prod.snd = s.val.map Prod.snd := by
  unfold Slice.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold Slice.index_usize at hy
  split at hy
  · exact (fail_not_ok hy).elim
  · rename_i hget
    obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hget
    cases Result.ok_injective hy
    rw [Slice.set_val_eq, List.map_set]
    have hi : i.val < (s.val.map Prod.snd).length := by simpa using hlt
    rw [show (word, y.2).2 = (s.val.map Prod.snd)[i.val]'hi by rw [List.getElem_map, hx]]
    exact List.set_getElem_self hi

private theorem hint_vec_range {v : alloc.vec.Vec (U32 × U32)} {sl : Slice (U32 × U32)}
    {back : Slice (U32 × U32) → alloc.vec.Vec (U32 × U32)} {lo hi : Usize}
    (h : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice (U32 × U32)) v
      { start := lo, «end» := hi } = Result.ok (sl, back)) :
    lo.val ≤ hi.val ∧ hi.val ≤ v.val.length ∧
    sl.val = (v.val.drop lo.val).take (hi.val - lo.val) ∧
    ∀ t : Slice (U32 × U32), t.val.length = sl.val.length →
      (back t).val = v.val.take lo.val ++ t.val ++ v.val.drop hi.val := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨a, k⟩, hak, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact hint_range (s := v.slice) (lo := lo) (hi := hi) (back := k) hak

private theorem slice_index_pair_h {s : Slice (U32 × U32)} {i : Usize}
    {v : U32 × U32} (h : Slice.index_usize s i = Result.ok v) :
    ∃ (hi : i.val < s.val.length), v = s.val[i.val]'hi := by
  unfold Slice.index_usize at h
  split at h
  · exact (fail_not_ok h).elim
  · rename_i x hx
    cases Result.ok_injective h
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hlt, hget.symm⟩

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

private theorem hintKey_mono {n1 m1 n2 m2 : Nat} {nv : NodeView Nat}
    (hn : n1 ≤ n2) (hm : m1 ≤ m2) (hsum : n2 + m2 < 2 ^ 32)
    (h : (hintKey n1 m1 nv).isSome) : (hintKey n2 m2 nv).isSome := by
  cases nv with
  | bound _ | free _ | sort _ | natLit _ | strLit _ =>
    simp only [hintKey, ite_eq_left hsum]; rfl
  | const c _ =>
    simp only [hintKey] at h ⊢
    split at h
    · rename_i hc
      have h2 : c < m2 ∧ n2 + c < 2 ^ 32 := by omega
      rw [ite_eq_left h2]; rfl
    · simp at h
  | app f _ | lam f _ | pi f _ | letE f _ _ | proj _ _ f =>
    simp only [hintKey] at h ⊢
    split at h
    · rename_i hf
      have h2 : f < n2 := by omega
      rw [ite_eq_left h2]; rfl
    · simp at h

private theorem packed_hintKey_eq {sc : scope_backend.Storage} {e : U32}
    {p : scope_backend.PackedNode} {nd : expr_ast.Node} {nodes names : U32}
    (hunc : ArenaUncachedMatches sc.packed)
    (hlt : e.val < arenaLen sc.packed)
    (hp : scope_backend.Storage.packed_uncached sc (UScalar.cast .Usize e) = Result.ok p)
    (hc : termCell sc e.val = some nd) :
    snapshot.encode.packed_hint_key p nodes names = hint_index.key nd nodes names := by
  unfold scope_backend.Storage.packed_uncached at hp
  obtain ⟨er, her, hp⟩ := bind_eq_ok hp
  have hpCell : arenaCell sc.packed e.val = some p := by
    rw [← usize_cast_u32_val_h e]
    exact arena_uncached_eq hunc (by rw [usize_cast_u32_val_h]; exact hlt) her hp
  unfold termCell at hc
  rw [hpCell, opt_some_bind_h] at hc
  unfold snapshot.encode.packed_hint_key
  simp only [scope_backend.PackedNode.impl.kind, scope_backend.PackedNode.unary, Std.bind_ok]
  cases hk : p.kind <;> rw [hk] at hc
  · cases Option.some.inj hc; rfl
  · cases Option.some.inj hc; rfl
  · cases Option.some.inj hc; rfl
  · obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc; rfl
  · cases Option.some.inj hc; rfl
  · cases Option.some.inj hc; rfl
  · cases Option.some.inj hc; rfl
  · obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc; rfl
  · obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc; rfl
  · obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc; rfl
  · obtain ⟨_, -, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases Option.some.inj hc; rfl

/-- Reachability along `s.hints.previous` from a head `h` to `x`. -/
private inductive InChain (s : scope_backend.Storage) : U32 → U32 → Prop
  | refl (h : U32) : InChain s h h
  | step {h a b : U32} : InChain s h a → hintGet s.hints.previous a = Result.ok (some b) → InChain s h b

private theorem inChain_unique_head {s : scope_backend.Storage} (hc : HintChainsOK s)
    {k1 h1 k2 h2 x : U32}
    (hh1 : hintGet s.hints.heads k1 = Result.ok (some h1))
    (hh2 : hintGet s.hints.heads k2 = Result.ok (some h2))
    (c1 : InChain s h1 x) (c2 : InChain s h2 x) : h1 = h2 := by
  induction c1 with
  | refl =>
    cases c2 with
    | refl => rfl
    | step _ hprev => exact absurd hprev (hc.headNotPrev k1 h1 _ hh1)
  | @step a b c1a hpa ih =>
    cases c2 with
    | refl => exact absurd hpa (hc.headNotPrev k2 h2 a hh2)
    | @step a2 _ c2a hpa2 =>
      have ha : a = a2 := hc.prevInj a a2 b hpa hpa2
      subst ha
      exact ih c2a

private def NewHintIdOK (input : parse.Input) (nodeCount nameCount : U32) (id : U32) : Prop :=
  id.val < arenaLen input.t.scope.packed ∧
  ∃ p k, scope_backend.Storage.packed_uncached input.t.scope (UScalar.cast .Usize id) = Result.ok p ∧
    snapshot.encode.packed_hint_key p nodeCount nameCount = Result.ok (some k)

private theorem new_hint_entries_loop0_loop0_spec (input : parse.Input) (hok : WriterStoreOK input)
    (nodeCount nameCount : U32) (k0 head0 : U32)
    (hhead0 : hintGet input.t.scope.hints.heads k0 = Result.ok (some head0)) :
    ∀ (n : Nat) (next : Option U32) (acc out : alloc.vec.Vec (U32 × U32)),
      (∀ id, next = some id → id.val < n) →
      (∀ id, next = some id → id.val < termLen input.t.scope ∧ InChain input.t.scope head0 id) →
      (∀ e ∈ acc.val, NewHintIdOK input nodeCount nameCount e.2) →
      (∀ e ∈ acc.val, ∀ id, next = some id → e.2 = id → False) →
      (∀ e ∈ acc.val, InChain input.t.scope head0 e.2 → ∀ id, next = some id → id.val < e.2.val) →
      (∀ e ∈ acc.val, ¬ InChain input.t.scope head0 e.2 →
        ∃ k h, hintGet input.t.scope.hints.heads k = Result.ok (some h) ∧ h ≠ head0 ∧ InChain input.t.scope h e.2) →
      (acc.val.map (·.2.val)).Nodup →
      snapshot.encode.new_hint_entries_loop0_loop0 next input nodeCount nameCount acc = Result.ok out →
      (∀ e ∈ out.val, NewHintIdOK input nodeCount nameCount e.2) ∧
      (∀ e ∈ out.val, ∃ k h, hintGet input.t.scope.hints.heads k = Result.ok (some h) ∧
        (h = head0 ∨ (∃ e0 ∈ acc.val, e0.2 = e.2)) ∧ InChain input.t.scope h e.2) ∧
      (out.val.map (·.2.val)).Nodup := by
  intro n
  induction n with
  | zero =>
    intro next acc out hlt _ hacc _ _ hother hnodup h
    cases next with
    | none =>
      rw [snapshot.encode.new_hint_entries_loop0_loop0.eq_1] at h
      cases Result.ok_injective h
      refine ⟨hacc, fun e he => ?_, hnodup⟩
      by_cases hin : InChain input.t.scope head0 e.2
      · exact ⟨k0, head0, hhead0, .inl rfl, hin⟩
      · obtain ⟨k, hd, hhd, _, hch⟩ := hother e he hin
        exact ⟨k, hd, hhd, .inr ⟨e, he, rfl⟩, hch⟩
    | some id => exact absurd (hlt id rfl) (Nat.not_lt_zero _)
  | succ n ih =>
    intro next acc out hlt hin hacc hnotIn hltPrev hother hnodup h
    cases next with
    | none =>
      rw [snapshot.encode.new_hint_entries_loop0_loop0.eq_1] at h
      cases Result.ok_injective h
      refine ⟨hacc, fun e he => ?_, hnodup⟩
      by_cases hinC : InChain input.t.scope head0 e.2
      · exact ⟨k0, head0, hhead0, .inl rfl, hinC⟩
      · obtain ⟨k, hd, hhd, _, hch⟩ := hother e he hinC
        exact ⟨k, hd, hhd, .inr ⟨e, he, rfl⟩, hch⟩
    | some id =>
      rw [snapshot.encode.new_hint_entries_loop0_loop0.eq_2] at h
      obtain ⟨s, hs, h1⟩ := bind_eq_ok h
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs; cases Result.ok_injective hs
      obtain ⟨iu, hiu, h1⟩ := bind_eq_ok h1
      simp only [lift] at hiu; cases Result.ok_injective hiu
      obtain ⟨node, hnode, h2⟩ := bind_eq_ok h1
      obtain ⟨okKey, hkey, h3⟩ := bind_eq_ok h2
      obtain ⟨key, hexp, h4⟩ := bind_eq_ok h3
      have hokSome : okKey = some key := option_expect_some hexp
      rw [hokSome] at hkey
      obtain ⟨acc1, hpush, h6⟩ := bind_eq_ok h4
      have hpushVal : acc1.val = acc.val ++ [(key, id)] := vec_push_val hpush
      obtain ⟨s1, hs1, h7⟩ := bind_eq_ok h6
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1; cases Result.ok_injective hs1
      obtain ⟨prevO, hprev, h8⟩ := bind_eq_ok h7
      obtain ⟨next1, hcop, h9⟩ := bind_eq_ok h8
      have hnext1Eq : next1 = prevO := by
        unfold core.option.OptionShared0T.copied at hcop
        cases prevO <;> cases Result.ok_injective hcop <;> rfl
      rw [hnext1Eq] at h9
      obtain ⟨hidIn, hidChain⟩ := hin id rfl
      have hnotMemVal : id.val ∉ acc.val.map (·.2.val) := by
        intro hm
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
        exact hnotIn e he id rfl (UScalar.eq_of_val_eq heq)
      have hnodup1 : (acc1.val.map (·.2.val)).Nodup := by
        rw [hpushVal, List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _, fun a ha b hb hEq => by
          simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact hnotMemVal ha⟩
      have hres := ih prevO acc1 out
        (fun p hp => by subst hp; have := hok.hintChains.prevDown id p hprev; have := hlt id rfl; omega)
        (fun p hp => by
          subst hp
          have hdown := hok.hintChains.prevDown id p hprev
          exact ⟨by omega, .step hidChain hprev⟩)
        (fun e he => by
          rw [hpushVal, List.mem_append] at he
          rcases he with he | he
          · exact hacc e he
          · simp only [List.mem_singleton] at he; subst he; exact ⟨hidIn, node, key, hnode, hkey⟩)
        (fun e he p hp hEq => by
          subst hp
          have hdown := hok.hintChains.prevDown id p hprev
          rw [hpushVal, List.mem_append] at he
          rcases he with he | he
          · by_cases hch : InChain input.t.scope head0 e.2
            · have hltE := hltPrev e he hch id rfl
              have hEqV := congrArg UScalar.val hEq
              omega
            · obtain ⟨k', hd', hhd', hne, hch'⟩ := hother e he hch
              have := inChain_unique_head hok.hintChains hhd' hhead0 (hEq ▸ hch') (.step hidChain hprev)
              exact hne this
          · simp only [List.mem_singleton] at he; subst he; simp only at hEq; subst hEq; omega)
        (fun e he hch p hp => by
          subst hp
          have hdown := hok.hintChains.prevDown id p hprev
          rw [hpushVal, List.mem_append] at he
          rcases he with he | he
          · have := hltPrev e he hch id rfl; omega
          · simp only [List.mem_singleton] at he; subst he; exact hdown)
        (fun e he hnotCh => by
          rw [hpushVal, List.mem_append] at he
          rcases he with he | he
          · exact hother e he hnotCh
          · simp only [List.mem_singleton] at he; subst he; exact absurd hidChain hnotCh)
        hnodup1 h9
      refine ⟨hres.1, fun e he => ?_, hres.2.2⟩
      obtain ⟨k, hd, hhd, hdisj, hch⟩ := hres.2.1 e he
      rcases hdisj with hhdEq | ⟨e0, he0, he0Eq⟩
      · rw [hhdEq] at hhd hch; exact ⟨k, head0, hhd, .inl rfl, hch⟩
      · rw [hpushVal, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact ⟨k, hd, hhd, .inr ⟨e0, he0, he0Eq⟩, hch⟩
        · simp only [List.mem_singleton] at he0; subst he0
          have hchId : InChain input.t.scope hd id := by simpa [← he0Eq] using hch
          have hEqHd := inChain_unique_head hok.hintChains hhd hhead0 hchId hidChain
          rw [hEqHd] at hch
          exact ⟨k0, head0, hhead0, .inl rfl, hch⟩

private theorem new_hint_entries_loop0_spec (input : parse.Input) (hok : WriterStoreOK input)
    (nodeCount nameCount : U32) :
    ∀ (m : Nat) (iter : verified_interner.LocalEntries U32 U32)
      (acc out : alloc.vec.Vec (U32 × U32)),
      (Layered.Terms.hintEntries iter).length = m →
      ((Layered.Terms.hintEntries iter).map Prod.fst).Nodup →
      (∀ p ∈ (Layered.Terms.hintEntries iter), hintGet input.t.scope.hints.heads p.1 = Result.ok (some p.2)) →
      (∀ e ∈ acc.val, NewHintIdOK input nodeCount nameCount e.2) →
      (∀ e ∈ acc.val, ∃ k h, hintGet input.t.scope.hints.heads k = Result.ok (some h) ∧
        k ∉ (Layered.Terms.hintEntries iter).map Prod.fst ∧ InChain input.t.scope h e.2) →
      (acc.val.map (·.2.val)).Nodup →
      snapshot.encode.new_hint_entries_loop0 iter input nodeCount nameCount acc = Result.ok out →
      (∀ e ∈ out.val, NewHintIdOK input nodeCount nameCount e.2) ∧
      (out.val.map (·.2.val)).Nodup := by
  intro m
  induction m with
  | zero =>
    intro iter acc out hlen _ _ hacc _ hnodup h
    rw [snapshot.encode.new_hint_entries_loop0.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    have hval := Layered.Terms.hintEntries_next hnext
    cases o with
    | none =>
      cases Result.ok_injective h
      exact ⟨hacc, hnodup⟩
    | some p => simp [hval] at hlen
  | succ m ih =>
    intro iter acc out hlen hnodupK hheads hacc haccCh hnodup h
    rw [snapshot.encode.new_hint_entries_loop0.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    have hval := Layered.Terms.hintEntries_next hnext
    cases o with
    | none => simp [hval] at hlen
    | some p =>
      rw [hval] at hnodupK
      obtain ⟨hpNotTl, htlNodup⟩ := List.nodup_cons.mp hnodupK
      obtain ⟨acc1, hinner, h⟩ := bind_eq_ok h
      have hpHead := hheads p (by rw [hval]; simp)
      have hheadIn := hok.hintChains.headsIn p.1 p.2 hpHead
      have haccNotIn : ∀ e ∈ acc.val, ¬ InChain input.t.scope p.2 e.2 := by
        intro e he hch
        obtain ⟨k, hd, hhd, hkNot, hch'⟩ := haccCh e he
        have hhdEq := inChain_unique_head hok.hintChains hhd hpHead hch' hch
        subst hhdEq
        have hkEq := hok.hintChains.headsInj k p.1 p.2 hhd hpHead
        subst hkEq
        exact hkNot (by rw [hval]; simp)
      obtain ⟨hacc1OK, hacc1Ch, hacc1Nodup⟩ := new_hint_entries_loop0_loop0_spec input hok
        nodeCount nameCount p.1 p.2 hpHead
        (p.2.val + 1) (some p.2) acc acc1
        (fun id hid => by cases Option.some.inj hid; omega)
        (fun id hid => by cases Option.some.inj hid; exact ⟨hheadIn, .refl _⟩)
        hacc
        (fun e he id hid hEq => by cases Option.some.inj hid; exact haccNotIn e he (hEq.symm ▸ .refl _))
        (fun e he hch _ _ => absurd hch (haccNotIn e he))
        (fun e he _ => by
          obtain ⟨k, hd, hhd, hkNot, hch'⟩ := haccCh e he
          refine ⟨k, hd, hhd, fun hEq => ?_, hch'⟩
          subst hEq
          have hkEq := hok.hintChains.headsInj k p.1 p.2 hhd hpHead
          subst hkEq; exact hkNot (by rw [hval]; simp))
        hnodup hinner
      refine ih iter1 acc1 out (by rw [hval] at hlen; simpa using hlen)
        htlNodup
        (fun q hq => hheads q (by rw [hval]; exact List.mem_cons_of_mem _ hq))
        hacc1OK (fun e he => ?_) hacc1Nodup h
      obtain ⟨k, hd, hhd, hdisj, hch⟩ := hacc1Ch e he
      rcases hdisj with rfl | ⟨e0, he0, he0Eq⟩
      · exact ⟨p.1, p.2, hpHead, hpNotTl, hch⟩
      · obtain ⟨k', hd', hhd', hkNot, hch'⟩ := haccCh e0 he0
        exact ⟨k', hd', hhd', fun hm => hkNot (by rw [hval]; exact List.mem_cons_of_mem _ hm),
          he0Eq ▸ hch'⟩

private theorem nodup_nat_length_le {l : List Nat} {N : Nat}
    (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < N) : l.length ≤ N := by
  have hsub : ∀ x ∈ l, x ∈ List.range N := fun x hx => List.mem_range.mpr (hlt x hx)
  have h1 : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro b hndA hsubA
      obtain ⟨hxNot, hxsNd⟩ := List.nodup_cons.mp hndA
      have hxIn : x ∈ b := hsubA x (List.mem_cons_self ..)
      have hlenE : (b.erase x).length + 1 = b.length := by
        rw [List.length_erase_of_mem hxIn]
        have : 0 < b.length := List.length_pos_of_mem hxIn
        omega
      have hsubE : ∀ y ∈ xs, y ∈ b.erase x := fun y hy => by
        have hne : y ≠ x := fun hEq => hxNot (hEq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsubA y (List.mem_cons_of_mem _ hy))
      have := ih (b.erase x) hxsNd hsubE
      simp only [List.length_cons]; omega
  simpa [List.length_range] using h1 l (List.range N) hnd hsub

private theorem write_hint_bucket_loop0_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) (P : U32 → Prop)
    (new : Slice (U32 × U32)) (input : parse.Input)
    (hnewLen : new.val.length ≤ U32.max)
    (hnewP : ∀ e ∈ new.val, P e.2) :
    ∀ (m : Nat) (out out' : flat.writer.Writer W) (written written' : U32)
      (iter : core.slice.iter.Iter (U32 × U32)),
      iter.slice = new → iter.i ≤ new.val.length → new.val.length - iter.i = m →
      snapshot.encode.write_hint_bucket_loop0 wi si new out input written iter =
        Result.ok (.Ok written', out') →
      written.val ≤ written'.val ∧ written'.val - written.val = new.val.length ∧
      ∀ d0 c0, WriterAt abs out d0 c0 →
        ∃ d1 c1, ∃ ws : List U32,
          WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
          (∀ j, j ≠ HINTS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
          secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 ws ∧
          ws.length = 2 * m ∧
          ∀ j (hj : 2 * j + 1 < ws.length), P (ws[2 * j + 1]'hj) := by
  intro m
  induction m with
  | zero =>
    intro out out' written written' iter hsl hle hm h
    rw [snapshot.encode.write_hint_bucket_loop0.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.slice.iter.IteratorSliceIter.next at hnext
    have hge : ¬ iter.i < iter.slice.len.val := by change ¬ iter.i < iter.slice.val.length; rw [hsl]; omega
    rw [dite_eq_right hge] at hnext
    cases Result.ok_injective hnext
    obtain ⟨s, hs0, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hs0⟩ := bind_eq_ok hs0
    simp only [lift] at hi1; cases Result.ok_injective hi1
    obtain ⟨o1, ho1, hs0⟩ := bind_eq_ok hs0
    simp only [lift] at ho1; cases Result.ok_injective ho1
    obtain ⟨i2, hi2, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases core.result.Result.Ok.inj hOk
    obtain ⟨hwEq, _⟩ := u32_checked_add_some (option_expect_some hi2)
    have hcast : (UScalar.cast UScalarTy.U32 (Slice.len new)).val = new.val.length :=
      u32_cast_usize_val_h (by simpa [Slice.len] using hnewLen)
    rw [hcast] at hwEq
    refine ⟨by omega, by omega, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], rfl, fun j hj => by simp at hj⟩⟩
  | succ m ih =>
    intro out out' written written' iter hsl hle hm h
    rw [snapshot.encode.write_hint_bucket_loop0.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.slice.iter.IteratorSliceIter.next at hnext
    have hlt : iter.i < iter.slice.len.val := by change iter.i < iter.slice.val.length; rw [hsl]; omega
    rw [dite_eq_left hlt] at hnext
    cases Result.ok_injective hnext
    obtain ⟨s, hs0, h⟩ := bind_eq_ok h
    set e := iter.slice[iter.i]'hlt
    obtain ⟨s1, hs1, hs0⟩ := bind_eq_ok hs0
    simp only [lift] at hs1; cases Result.ok_injective hs1
    obtain ⟨⟨rW, out1⟩, hWrite, hs0⟩ := bind_eq_ok hs0
    cases rW with
    | Err _ =>
      cases Result.ok_injective hs0
      obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
    | Ok _ =>
      cases Result.ok_injective hs0
      obtain ⟨hwLe, hwDiff, hrest⟩ := ih out1 out' written written'
        { slice := iter.slice, i := iter.i + 1 } hsl (by dsimp only; omega) (by dsimp only; omega) h
      refine ⟨hwLe, hwDiff, fun d0 c0 hx0 => ?_⟩
      obtain ⟨dmid, cmid, hxmid, hd0m, -, hvMid⟩ := u32s_view hs hx0 hWrite
      obtain ⟨d1, c1, wsR, hx1, hdm1, hother1, hsec1, hlenR, hPR⟩ := hrest dmid cmid hxmid
      refine ⟨d1, c1, [e.1, e.2] ++ wsR, hx1, Nat.le_trans hd0m hdm1,
        fun j hj => ?_, ?_, by simp [hlenR]; omega, fun j hj => ?_⟩
      · rw [hother1 j hj, hvMid j, show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right hj]
      · rw [hsec1, hvMid (HINTS - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_left rfl,
          leBytes32_append, List.append_assoc]
        rfl
      · cases j with
        | zero =>
          have heMem : e ∈ new.val := by
            have hlt' : iter.i < iter.slice.val.length := hlt
            have : e = iter.slice.val[iter.i]'hlt' := rfl
            rw [this, ← hsl]; exact List.getElem_mem hlt'
          exact hnewP e heMem
        | succ j' =>
          have hj' : 2 * j' + 1 < wsR.length := by simp at hj; omega
          simpa [Nat.mul_succ, Nat.add_assoc] using hPR j' hj'

private theorem prependHintPair {W : Type} {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {P : U32 → Prop}
    {out mid dest : flat.writer.Writer W} {d0 : List (List U8)} {c0 : List U8}
    {first second : U32} {count : Nat}
    (initial : WriterAt abs out d0 c0)
    (write : flat.writer.Writer.u32s wi si out flat.HINTS (Array.to_slice (Array.make 2#usize (first :: second :: List.nil))) =
      Result.ok (.Ok (), mid))
    (headProp : P second)
    (tail : ∀ ds cs, WriterAt abs mid ds cs →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs dest d1 c1 ∧ ds.length ≤ d1.length ∧
        (∀ j, j ≠ HINTS - 1 → secView d1 c1 j = secView ds cs j) ∧
        secView d1 c1 (HINTS - 1) = secView ds cs (HINTS - 1) ++ leBytes32 ws ∧
        ws.length = 2 * count ∧
        ∀ j (hj : 2 * j + 1 < ws.length), P (ws[2 * j + 1]'hj)) :
    ∃ d1 c1, ∃ ws : List U32,
      WriterAt abs dest d1 c1 ∧ d0.length ≤ d1.length ∧
      (∀ j, j ≠ HINTS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
      secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 ws ∧
      ws.length = 2 * (count + 1) ∧
      ∀ j (hj : 2 * j + 1 < ws.length), P (ws[2 * j + 1]'hj) := by
  obtain ⟨ds, cs, state, h0s, -, view⟩ := u32s_view hs initial write
  obtain ⟨d1, c1, rest, final, hs1, other, sectionBytes, restLen, restProp⟩ := tail ds cs state
  refine ⟨d1, c1, [first, second] ++ rest, final, Nat.le_trans h0s hs1,
    fun j hj => ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, restLen]; omega,
    fun j hj => ?_⟩
  · rw [other j hj, view j, sec_HINTS_val, ite_eq_right hj]
  · rw [sectionBytes, view (HINTS - 1), sec_HINTS_val, ite_eq_left rfl,
      leBytes32_append, List.append_assoc]
    rfl
  · cases j with
    | zero => exact headProp
    | succ earlier =>
      have within : 2 * earlier + 1 < rest.length := by simp at hj; omega
      simpa [Nat.mul_succ, Nat.add_assoc] using restProp earlier within

private theorem write_hint_bucket_loop1_loop0_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) (P : U32 → Prop)
    (new : Slice (U32 × U32)) (input : parse.Input) (old_pairs oi : Usize)
    (hnewP : ∀ e ∈ new.val, P e.2) :
    ∀ (m : Nat) (out out' : flat.writer.Writer W) (written written' : U32) (nj : Usize),
      nj.val ≤ new.val.length → new.val.length - nj.val = m →
      snapshot.encode.write_hint_bucket_loop1_loop0 wi si new out input written old_pairs oi nj =
        Result.ok (Sum.inr (out', written')) →
      written.val ≤ written'.val ∧ written'.val - written.val = m ∧
      ∀ d0 c0, WriterAt abs out d0 c0 →
        ∃ d1 c1, ∃ ws : List U32,
          WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
          (∀ j, j ≠ HINTS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
          secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 ws ∧
          ws.length = 2 * m ∧
          ∀ j (hj : 2 * j + 1 < ws.length), P (ws[2 * j + 1]'hj) := by
  intro m
  induction m with
  | zero =>
    intro out out' written written' nj hle hm h
    rw [snapshot.encode.write_hint_bucket_loop1_loop0.eq_1] at h
    have hge : ¬ nj < Slice.len new := by change ¬ nj.val < new.val.length; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
    exact ⟨Nat.le_refl _, by omega, fun d0 c0 hx0 =>
      ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], rfl, fun j hj => by simp at hj⟩⟩
  | succ m ih =>
    intro out out' written written' nj hle hm h
    rw [snapshot.encode.write_hint_bucket_loop1_loop0.eq_1] at h
    have hlt : nj < Slice.len new := by change nj.val < new.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    obtain ⟨hidx, ht2Eq⟩ := slice_index_pair_h ht2
    obtain ⟨s, hs0, h⟩ := bind_eq_ok h
    simp only [lift] at hs0; cases Result.ok_injective hs0
    obtain ⟨⟨rW, out1⟩, hWrite, h⟩ := bind_eq_ok h
    cases rW with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨nj1, hnj1, h⟩ := bind_eq_ok h
      simp only [lift] at hnj1; cases Result.ok_injective hnj1
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      simp only [lift] at ho; cases Result.ok_injective ho
      obtain ⟨written1, hw1, h⟩ := bind_eq_ok h
      obtain ⟨hw1Val, _⟩ := u32_checked_add_some (option_expect_some hw1)
      have h1v : (1#u32 : U32).val = 1 := U32.ofNatCore_val_eq _
      have hnj1Val : (Usize.wrapping_add nj 1#usize).val = nj.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
        have hbd : nj.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := new.property; have := usize_max_lt_pow_h; omega
        rw [h1u, Nat.mod_eq_of_lt hbd]
      obtain ⟨hwLe, hwDiff, hrest⟩ := ih out1 out' written1 written' (Usize.wrapping_add nj 1#usize)
        (by omega) (by omega) h
      refine ⟨by omega, by omega, fun d0 c0 hx0 => ?_⟩
      obtain ⟨dmid, cmid, hxmid, hd0m, -, hvMid⟩ := u32s_view hs hx0 hWrite
      obtain ⟨d1, c1, wsR, hx1, hdm1, hother1, hsec1, hlenR, hPR⟩ := hrest dmid cmid hxmid
      refine ⟨d1, c1, [t1.1, t2.2] ++ wsR, hx1, Nat.le_trans hd0m hdm1,
        fun j hj => ?_, ?_, by simp [hlenR]; omega, fun j hj => ?_⟩
      · rw [hother1 j hj, hvMid j, show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right hj]
      · rw [hsec1, hvMid (HINTS - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_left rfl,
          leBytes32_append, List.append_assoc]
        rfl
      · cases j with
        | zero => exact ht2Eq ▸ hnewP _ (List.getElem_mem hidx)
        | succ j' =>
          have hj' : 2 * j' + 1 < wsR.length := by simp at hj; omega
          simpa [Nat.mul_succ, Nat.add_assoc] using hPR j' hj'

private theorem write_hint_bucket_loop1_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) (P : U32 → Prop)
    (old_bucket : Slice U32) (new : Slice (U32 × U32)) (input : parse.Input) (old_pairs : Usize)
    (holdLen : old_bucket.val.length = 2 * old_pairs.val)
    (holdPairsU32 : old_pairs.val ≤ U32.max)
    (holdP : ∀ j (hj : 2 * j + 1 < old_bucket.val.length), P (old_bucket.val[2 * j + 1]'hj))
    (hnewP : ∀ e ∈ new.val, P e.2) :
    ∀ (m : Nat) (out out' : flat.writer.Writer W) (written written' : U32) (oi nj : Usize),
      oi.val ≤ old_pairs.val → nj.val ≤ new.val.length →
      (old_pairs.val - oi.val) + (new.val.length - nj.val) = m →
      snapshot.encode.write_hint_bucket_loop1 wi si old_bucket new out input written old_pairs oi nj =
        Result.ok (Sum.inr (written', out')) →
      written.val ≤ written'.val ∧ written'.val - written.val = m ∧
      ∀ d0 c0, WriterAt abs out d0 c0 →
        ∃ d1 c1, ∃ ws : List U32,
          WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
          (∀ j, j ≠ HINTS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
          secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 ws ∧
          ws.length = 2 * m ∧
          ∀ j (hj : 2 * j + 1 < ws.length), P (ws[2 * j + 1]'hj) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro out out' written written' oi nj hoi hnj hm h
  rw [snapshot.encode.write_hint_bucket_loop1.eq_1] at h
  obtain ⟨s, hs0, h1⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  cases s with
  | inl _ =>
    obtain ⟨s2, hs2, hs1'⟩ := bind_eq_ok hs1
    cases s2 with
    | inr errP =>
      cases Result.ok_injective hs1'; cases Result.ok_injective h2
    | inl midP =>
      obtain ⟨outMid, wrMid⟩ := midP
      obtain ⟨s3, hs3, hs1''⟩ := bind_eq_ok hs1'
      cases s3 with
      | inl errP => cases Result.ok_injective hs1''; cases Result.ok_injective h2
      | inr finP =>
        obtain ⟨out2, wr2⟩ := finP
        cases Result.ok_injective hs1''
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h2))
        obtain ⟨hwLe2, hwDiff2, htail2⟩ := write_hint_bucket_loop1_loop0_spec wi si abs hs P new
          input old_pairs oi hnewP (new.val.length - nj.val) outMid out2 wrMid wr2 nj hnj rfl hs3
        by_cases hoiLt : oi < old_pairs
        · simp only [hoiLt, ↓reduceIte] at hs2
          obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
          simp only [lift] at hi; cases Result.ok_injective hi
          obtain ⟨s3r, hs3r, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨rW, out1⟩, hWrite, hs2⟩ := bind_eq_ok hs2
          cases rW with
          | Err _ => cases Result.ok_injective hs2
          | Ok _ =>
            obtain ⟨i1, hi1, hs2⟩ := bind_eq_ok hs2
            simp only [lift] at hi1; cases Result.ok_injective hi1
            obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
            simp only [lift] at hi2; cases Result.ok_injective hi2
            obtain ⟨o, ho, hs2⟩ := bind_eq_ok hs2
            simp only [lift] at ho; cases Result.ok_injective ho
            obtain ⟨wr1, hwr1, hs2⟩ := bind_eq_ok hs2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2))
            have hmul : (Usize.wrapping_mul oi 2#usize).val = 2 * oi.val := by
              rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
              have h2u : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
              have hbd : 2 * oi.val < 2 ^ UScalarTy.Usize.numBits := by
                have := old_bucket.property; have := usize_max_lt_pow_h; omega
              rw [h2u, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
            obtain ⟨_, hs3rVal⟩ := slice_index_rangeFrom_u32_h hs3r
            rw [hmul] at hs3rVal
            have hsub : (Usize.wrapping_sub old_pairs oi).val = old_pairs.val - oi.val := by
              rw [Usize.wrapping_sub_val_eq]
              have h2 : old_pairs.val - oi.val < 2 ^ UScalarTy.Usize.numBits := by
                have := old_pairs.hBounds; omega
              have hoiLt' : oi.val < old_pairs.val := hoiLt
              have hlePow : oi.val ≤ 2 ^ UScalarTy.Usize.numBits := by
                have := old_pairs.hBounds; omega
              rw [UScalar.size_def, show old_pairs.val + (2 ^ UScalarTy.Usize.numBits - oi.val) =
                2 ^ UScalarTy.Usize.numBits + (old_pairs.val - oi.val) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt h2]
            have hcast : (UScalar.cast UScalarTy.U32 (Usize.wrapping_sub old_pairs oi)).val =
                old_pairs.val - oi.val := by
              rw [u32_cast_usize_val_h (by omega), hsub]
            obtain ⟨hw1Val, _⟩ := u32_checked_add_some (option_expect_some hwr1)
            rw [hcast] at hw1Val
            refine ⟨by omega, by omega, fun d0 c0 hx0 => ?_⟩
            obtain ⟨dmid, cmid, hxmid, hd0m, -, hvMid⟩ := u32s_view hs hx0 hWrite
            obtain ⟨d1, c1, ws2, hx1, hdm1, hother1, hsec1, hlen2, hP2⟩ := htail2 dmid cmid hxmid
            have hs3Len : s3r.val.length = 2 * (old_pairs.val - oi.val) := by
              rw [hs3rVal, List.length_drop, holdLen]; omega
            refine ⟨d1, c1, s3r.val ++ ws2, hx1, Nat.le_trans hd0m hdm1,
              fun j hj => ?_, ?_, by rw [List.length_append, hs3Len, hlen2]; omega, fun j hj => ?_⟩
            · rw [hother1 j hj, hvMid j, show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right hj]
            · rw [hsec1, hvMid (HINTS - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_left rfl,
                leBytes32_append, List.append_assoc]
            · by_cases h1 : 2 * j + 1 < s3r.val.length
              · rw [List.getElem_append_left h1]
                simp only [hs3rVal, List.getElem_drop]
                have hidx : 2 * (oi.val + j) + 1 < old_bucket.val.length := by omega
                have := holdP (oi.val + j) hidx
                simpa [Nat.mul_add, Nat.add_assoc] using this
              · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
                have hj2 : 2 * (j - (old_pairs.val - oi.val)) + 1 < ws2.length := by
                  rw [List.length_append] at hj; omega
                have := hP2 (j - (old_pairs.val - oi.val)) hj2
                have hidxEq : 2 * j + 1 - s3r.val.length = 2 * (j - (old_pairs.val - oi.val)) + 1 := by omega
                simpa [hidxEq] using this
        · simp only [hoiLt, ↓reduceIte] at hs2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2))
          have hoiEq : oi.val = old_pairs.val := by
            have : old_pairs.val ≤ oi.val := Nat.le_of_not_lt hoiLt; omega
          refine ⟨hwLe2, by omega, fun d0 c0 hx0 => ?_⟩
          obtain ⟨d1, c1, ws2, hx1, hdm1, hother1, hsec1, hlen2, hP2⟩ := htail2 d0 c0 hx0
          exact ⟨d1, c1, ws2, hx1, hdm1, hother1, hsec1, by omega, hP2⟩
  | inr sr =>
    cases sr with
    | inr errP => cases Result.ok_injective hs1; cases Result.ok_injective h2
    | inl stepT =>
      cases Result.ok_injective hs1
      obtain ⟨out1, inp1, wr1, op1, oi1, nj1⟩ := stepT
      have hoiLt : oi < old_pairs := by
        by_cases hlt : oi < old_pairs
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      simp only [hoiLt, ↓reduceIte] at hs0
      have hnjLt : nj < Slice.len new := by
        by_cases hlt : nj < Slice.len new
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      simp only [hnjLt, ↓reduceIte] at hs0
      have hoiLt' : oi.val < old_pairs.val := hoiLt
      have hnjLt' : nj.val < new.val.length := hnjLt
      obtain ⟨i1, hi1, hs0⟩ := bind_eq_ok hs0
      simp only [lift] at hi1; cases Result.ok_injective hi1
      obtain ⟨old_low, holdLow, hs0⟩ := bind_eq_ok hs0
      obtain ⟨i2, hi2, hs0⟩ := bind_eq_ok hs0
      simp only [lift] at hi2; cases Result.ok_injective hi2
      obtain ⟨i3, hi3, hs0⟩ := bind_eq_ok hs0
      simp only [lift] at hi3; cases Result.ok_injective hi3
      obtain ⟨old_id, holdId, hs0⟩ := bind_eq_ok hs0
      obtain ⟨t1, ht1, hs0⟩ := bind_eq_ok hs0
      obtain ⟨t2, ht2, hs0⟩ := bind_eq_ok hs0
      obtain ⟨ord, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨take_old, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1b, hs1b, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s2b, hs2b, hs0⟩ := bind_eq_ok hs0
      cases s2b with
      | inl _ => cases Result.ok_injective hs0
      | inr stepT' =>
        cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective hs0))
        cases s1b with
        | inr _ => cases Result.ok_injective hs2b
        | inl midT =>
          obtain ⟨outM, oiM, njM⟩ := midT
          obtain ⟨o1, ho1, hs2b⟩ := bind_eq_ok hs2b
          simp only [lift] at ho1; cases Result.ok_injective ho1
          obtain ⟨wrM, hwrM, hs2b⟩ := bind_eq_ok hs2b
          obtain ⟨houtEq, hinpEq, hwrEq, hopEq, hoiEq, hnjEq⟩ :
              outM = out1 ∧ input = inp1 ∧ wrM = wr1 ∧ old_pairs = op1 ∧ oiM = oi1 ∧ njM = nj1 := by
            simpa only [Result.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] using hs2b
          rw [← houtEq, ← hinpEq, ← hwrEq, ← hopEq, ← hoiEq, ← hnjEq] at h2
          obtain ⟨hwrMVal, _⟩ := u32_checked_add_some (option_expect_some hwrM)
          have h1u32 : (1#u32 : U32).val = 1 := U32.ofNatCore_val_eq _
          cases take_old with
          | true =>
            simp only [↓reduceIte] at hs1b
            obtain ⟨s2, hs2, hs1b⟩ := bind_eq_ok hs1b
            simp only [lift] at hs2; cases Result.ok_injective hs2
            obtain ⟨⟨rW, outW⟩, hWrite, hs1b⟩ := bind_eq_ok hs1b
            cases rW with
            | Err _ => cases Result.ok_injective hs1b
            | Ok _ =>
              obtain ⟨oi1', hoi1', hs1b⟩ := bind_eq_ok hs1b
              simp only [lift] at hoi1'; cases Result.ok_injective hoi1'
              obtain ⟨rfl, rfl, rfl⟩ : outW = outM ∧ Usize.wrapping_add oi 1#usize = oiM ∧ nj = njM := by
                simpa only [Result.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] using hs1b
              have hoi1Val : (Usize.wrapping_add oi 1#usize).val = oi.val + 1 := by
                rw [Usize.wrapping_add_val_eq, UScalar.size_def]
                have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
                have hbd : oi.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                  have := old_pairs.hBounds; omega
                rw [h1u, Nat.mod_eq_of_lt hbd]
              have hmul : (Usize.wrapping_mul oi 2#usize).val = 2 * oi.val := by
                rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
                have h2u : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
                have hbd : 2 * oi.val < 2 ^ UScalarTy.Usize.numBits := by
                  have := old_bucket.property; have := usize_max_lt_pow_h; omega
                rw [h2u, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
              have hadd1 : (Usize.wrapping_add (Usize.wrapping_mul oi 2#usize) 1#usize).val = 2 * oi.val + 1 := by
                rw [Usize.wrapping_add_val_eq, UScalar.size_def, hmul]
                have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
                have hbd : 2 * oi.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                  have := old_bucket.property; have := usize_max_lt_pow_h; omega
                rw [h1u, Nat.mod_eq_of_lt hbd]
              have holdIdP : P old_id := by
                obtain ⟨hidx, hEq⟩ := slice_index_u32_h holdId
                rw [hEq]
                have hlt1 : 2 * oi.val + 1 < old_bucket.val.length := by omega
                simpa [hadd1] using holdP oi.val hlt1
              obtain ⟨hwLe, hwDiff, hrest⟩ := ih ((old_pairs.val - (Usize.wrapping_add oi 1#usize).val) +
                (new.val.length - nj.val)) (by omega) outW out' wrM written'
                (Usize.wrapping_add oi 1#usize) nj (by omega) hnj rfl h2
              refine ⟨by omega, by omega, fun d0 c0 hx0 => ?_⟩
              have remaining : (old_pairs.val - (oi.wrapping_add 1#usize).val) +
                  (new.val.length - nj.val) + 1 = m := by omega
              rw [← remaining]
              exact prependHintPair hs hx0 hWrite holdIdP hrest
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1b
            obtain ⟨s2, hs2, hs1b⟩ := bind_eq_ok hs1b
            simp only [lift] at hs2; cases Result.ok_injective hs2
            obtain ⟨⟨rW, outW⟩, hWrite, hs1b⟩ := bind_eq_ok hs1b
            cases rW with
            | Err _ => cases Result.ok_injective hs1b
            | Ok _ =>
              obtain ⟨nj1', hnj1', hs1b⟩ := bind_eq_ok hs1b
              simp only [lift] at hnj1'; cases Result.ok_injective hnj1'
              obtain ⟨rfl, rfl, rfl⟩ : outW = outM ∧ oi = oiM ∧ Usize.wrapping_add nj 1#usize = njM := by
                simpa only [Result.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] using hs1b
              have hnj1Val : (Usize.wrapping_add nj 1#usize).val = nj.val + 1 := by
                rw [Usize.wrapping_add_val_eq, UScalar.size_def]
                have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
                have hbd : nj.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                  have := new.property; have := usize_max_lt_pow_h; omega
                rw [h1u, Nat.mod_eq_of_lt hbd]
              have hnewIdP : P t2.2 := by
                obtain ⟨hidx, hEq⟩ := slice_index_pair_h ht2
                exact hEq ▸ hnewP _ (List.getElem_mem hidx)
              obtain ⟨hwLe, hwDiff, hrest⟩ := ih ((old_pairs.val - oi.val) +
                (new.val.length - (Usize.wrapping_add nj 1#usize).val)) (by omega) outW out' wrM written'
                oi (Usize.wrapping_add nj 1#usize) hoi (by omega) rfl h2
              refine ⟨by omega, by omega, fun d0 c0 hx0 => ?_⟩
              have remaining : (old_pairs.val - oi.val) +
                  (new.val.length - (nj.wrapping_add 1#usize).val) + 1 = m := by omega
              rw [← remaining]
              exact prependHintPair hs hx0 hWrite hnewIdP hrest

private theorem write_hint_bucket_loop1_loop0_inl_ne_ok {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (new : Slice (U32 × U32)) (input : parse.Input) (old_pairs oi : Usize) :
    ∀ (m : Nat) (out outE : flat.writer.Writer W) (written : U32) (nj : Usize) (v : U32),
      nj.val ≤ new.val.length → new.val.length - nj.val = m →
      snapshot.encode.write_hint_bucket_loop1_loop0 wi si new out input written old_pairs oi nj ≠
        Result.ok (Sum.inl (.Ok v, outE)) := by
  intro m
  induction m with
  | zero =>
    intro out outE written nj v hle hm h
    rw [snapshot.encode.write_hint_bucket_loop1_loop0.eq_1] at h
    have hge : ¬ nj < Slice.len new := by change ¬ nj.val < new.val.length; omega
    simp only [hge, ↓reduceIte] at h
    cases Result.ok_injective h
  | succ m ih =>
    intro out outE written nj v hle hm h
    rw [snapshot.encode.write_hint_bucket_loop1_loop0.eq_1] at h
    have hlt : nj < Slice.len new := by change nj.val < new.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨rW, out1⟩, _, h⟩ := bind_eq_ok h
    cases rW with
    | Err _ =>
      obtain ⟨hOk, _⟩ := Prod.mk.inj (Sum.inl.inj (Result.ok_injective h))
      cases hOk
    | Ok _ =>
      obtain ⟨nj1, hnj1, h⟩ := bind_eq_ok h
      simp only [lift] at hnj1; cases Result.ok_injective hnj1
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨written1, _, h⟩ := bind_eq_ok h
      have hnj1Val : (Usize.wrapping_add nj 1#usize).val = nj.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
        have hbd : nj.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := new.property; have := usize_max_lt_pow_h; omega
        rw [h1u, Nat.mod_eq_of_lt hbd]
      exact ih out1 outE written1 (Usize.wrapping_add nj 1#usize) v (by omega) (by omega) h

private theorem write_hint_bucket_loop1_inl_ne_ok {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (old_bucket : Slice U32) (new : Slice (U32 × U32)) (input : parse.Input) (old_pairs : Usize) :
    ∀ (m : Nat) (out outE : flat.writer.Writer W) (written : U32) (oi nj : Usize) (v : U32),
      oi.val ≤ old_pairs.val → nj.val ≤ new.val.length →
      (old_pairs.val - oi.val) + (new.val.length - nj.val) = m →
      snapshot.encode.write_hint_bucket_loop1 wi si old_bucket new out input written old_pairs oi nj ≠
        Result.ok (Sum.inl (.Ok v, outE)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro out outE written oi nj v hoi hnj hm h
  rw [snapshot.encode.write_hint_bucket_loop1.eq_1] at h
  obtain ⟨s, hs0, h1⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  cases s with
  | inl _ =>
    obtain ⟨s2, hs2, hs1'⟩ := bind_eq_ok hs1
    cases s2 with
    | inr errP =>
      cases Result.ok_injective hs1'
      have herrEq := Sum.inl.inj (Result.ok_injective h2)
      subst herrEq
      by_cases hoiLt : oi < old_pairs
      · simp only [hoiLt, ↓reduceIte] at hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨rW, _⟩, _, hs2⟩ := bind_eq_ok hs2
        cases rW with
        | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2)); cases hOk
        | Ok _ =>
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
      · simp only [hoiLt, ↓reduceIte] at hs2
        cases Result.ok_injective hs2
    | inl midP =>
      obtain ⟨outMid, wrMid⟩ := midP
      obtain ⟨s3, hs3, hs1''⟩ := bind_eq_ok hs1'
      cases s3 with
      | inl errP =>
        cases Result.ok_injective hs1''
        have herrEq := Sum.inl.inj (Result.ok_injective h2)
        subst herrEq
        exact write_hint_bucket_loop1_loop0_inl_ne_ok wi si new input old_pairs oi
          (new.val.length - nj.val) outMid outE wrMid nj v hnj rfl hs3
      | inr _ => cases Result.ok_injective hs1''; cases Result.ok_injective h2
  | inr sr =>
    cases sr with
    | inr errP =>
      cases Result.ok_injective hs1
      have herrEq := Sum.inl.inj (Result.ok_injective h2)
      subst herrEq
      have hoiLt : oi < old_pairs := by
        by_cases hlt : oi < old_pairs
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      simp only [hoiLt, ↓reduceIte] at hs0
      have hnjLt : nj < Slice.len new := by
        by_cases hlt : nj < Slice.len new
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      simp only [hnjLt, ↓reduceIte] at hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨take_old, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1b, hs1b, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s2b, hs2b, hs0⟩ := bind_eq_ok hs0
      cases s2b with
      | inr _ => cases Result.ok_injective hs0
      | inl errP' =>
        have hEq := Sum.inr.inj (Sum.inr.inj (Result.ok_injective hs0))
        subst hEq
        cases s1b with
        | inl _ =>
          obtain ⟨_, _, hs2b⟩ := bind_eq_ok hs2b
          obtain ⟨_, _, hs2b⟩ := bind_eq_ok hs2b
          cases Result.ok_injective hs2b
        | inr errP'' =>
          have hEq2 := Sum.inl.inj (Result.ok_injective hs2b)
          subst hEq2
          cases take_old with
          | true =>
            simp only [↓reduceIte] at hs1b
            obtain ⟨_, _, hs1b⟩ := bind_eq_ok hs1b
            obtain ⟨⟨rW, _⟩, _, hs1b⟩ := bind_eq_ok hs1b
            cases rW with
            | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1b)); cases hOk
            | Ok _ => obtain ⟨_, _, hs1b⟩ := bind_eq_ok hs1b; cases Result.ok_injective hs1b
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1b
            obtain ⟨_, _, hs1b⟩ := bind_eq_ok hs1b
            obtain ⟨⟨rW, _⟩, _, hs1b⟩ := bind_eq_ok hs1b
            cases rW with
            | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1b)); cases hOk
            | Ok _ => obtain ⟨_, _, hs1b⟩ := bind_eq_ok hs1b; cases Result.ok_injective hs1b
    | inl stepT =>
      cases Result.ok_injective hs1
      obtain ⟨out1, inp1, wr1, op1, oi1, nj1⟩ := stepT
      have hoiLt : oi < old_pairs := by
        by_cases hlt : oi < old_pairs
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      simp only [hoiLt, ↓reduceIte] at hs0
      have hnjLt : nj < Slice.len new := by
        by_cases hlt : nj < Slice.len new
        · exact hlt
        · simp only [hlt, ↓reduceIte] at hs0; cases Result.ok_injective hs0
      simp only [hnjLt, ↓reduceIte] at hs0
      have hoiLt' : oi.val < old_pairs.val := hoiLt
      have hnjLt' : nj.val < new.val.length := hnjLt
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨_, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨take_old, _, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s1b, hs1b, hs0⟩ := bind_eq_ok hs0
      obtain ⟨s2b, hs2b, hs0⟩ := bind_eq_ok hs0
      cases s2b with
      | inl _ => cases Result.ok_injective hs0
      | inr stepT' =>
        cases Sum.inl.inj (Sum.inr.inj (Result.ok_injective hs0))
        cases s1b with
        | inr _ => cases Result.ok_injective hs2b
        | inl midT =>
          obtain ⟨outM, oiM, njM⟩ := midT
          obtain ⟨_, _, hs2b⟩ := bind_eq_ok hs2b
          obtain ⟨wrM, _, hs2b⟩ := bind_eq_ok hs2b
          obtain ⟨houtEq, hinpEq, hwrEq, hopEq, hoiEq, hnjEq⟩ :
              outM = out1 ∧ input = inp1 ∧ wrM = wr1 ∧ old_pairs = op1 ∧ oiM = oi1 ∧ njM = nj1 := by
            simpa only [Result.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] using hs2b
          rw [← houtEq, ← hinpEq, ← hwrEq, ← hopEq, ← hoiEq, ← hnjEq] at h2
          cases take_old with
          | true =>
            simp only [↓reduceIte] at hs1b
            obtain ⟨_, _, hs1b⟩ := bind_eq_ok hs1b
            obtain ⟨⟨rW, outW⟩, _, hs1b⟩ := bind_eq_ok hs1b
            cases rW with
            | Err _ => cases Result.ok_injective hs1b
            | Ok _ =>
              obtain ⟨oi1', hoi1', hs1b⟩ := bind_eq_ok hs1b
              simp only [lift] at hoi1'; cases Result.ok_injective hoi1'
              obtain ⟨rfl, rfl, rfl⟩ : outW = outM ∧ Usize.wrapping_add oi 1#usize = oiM ∧ nj = njM := by
                simpa only [Result.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] using hs1b
              have hoi1Val : (Usize.wrapping_add oi 1#usize).val = oi.val + 1 := by
                rw [Usize.wrapping_add_val_eq, UScalar.size_def]
                have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
                have hbd : oi.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                  have := old_pairs.hBounds; omega
                rw [h1u, Nat.mod_eq_of_lt hbd]
              exact ih ((old_pairs.val - (Usize.wrapping_add oi 1#usize).val) + (new.val.length - nj.val))
                (by omega) outW outE wrM (Usize.wrapping_add oi 1#usize) nj v (by omega) hnj rfl h2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1b
            obtain ⟨_, _, hs1b⟩ := bind_eq_ok hs1b
            obtain ⟨⟨rW, outW⟩, _, hs1b⟩ := bind_eq_ok hs1b
            cases rW with
            | Err _ => cases Result.ok_injective hs1b
            | Ok _ =>
              obtain ⟨nj1', hnj1', hs1b⟩ := bind_eq_ok hs1b
              simp only [lift] at hnj1'; cases Result.ok_injective hnj1'
              obtain ⟨rfl, rfl, rfl⟩ : outW = outM ∧ oi = oiM ∧ Usize.wrapping_add nj 1#usize = njM := by
                simpa only [Result.ok.injEq, Sum.inl.injEq, Prod.mk.injEq] using hs1b
              have hnj1Val : (Usize.wrapping_add nj 1#usize).val = nj.val + 1 := by
                rw [Usize.wrapping_add_val_eq, UScalar.size_def]
                have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
                have hbd : nj.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                  have := new.property; have := usize_max_lt_pow_h; omega
                rw [h1u, Nat.mod_eq_of_lt hbd]
              exact ih ((old_pairs.val - oi.val) + (new.val.length - (Usize.wrapping_add nj 1#usize).val))
                (by omega) outW outE wrM oi (Usize.wrapping_add nj 1#usize) v hoi (by omega) rfl h2

private theorem write_hint_bucket_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) (P : U32 → Prop)
    (out out' : flat.writer.Writer W) (input : parse.Input)
    (old_bucket : Slice U32) (new : Slice (U32 × U32)) (written written' : U32)
    (holdEven : old_bucket.val.length % 2 = 0)
    (holdPairsU32 : old_bucket.val.length / 2 ≤ U32.max)
    (hnewLen : new.val.length ≤ U32.max)
    (holdP : ∀ j (hj : 2 * j + 1 < old_bucket.val.length), P (old_bucket.val[2 * j + 1]'hj))
    (hnewP : ∀ e ∈ new.val, P e.2)
    (h : snapshot.encode.write_hint_bucket wi si out input old_bucket new written =
      Result.ok (.Ok written', out')) :
    written.val ≤ written'.val ∧
    ∀ d0 c0, WriterAt abs out d0 c0 →
      ∃ d1 c1, ∃ ws : List U32,
        WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
        (∀ j, j ≠ HINTS - 1 → secView d1 c1 j = secView d0 c0 j) ∧
        secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 ws ∧
        ws.length = 2 * (written'.val - written.val) ∧
        ∀ j (hj : 2 * j + 1 < ws.length), P (ws[2 * j + 1]'hj) := by
  unfold snapshot.encode.write_hint_bucket at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hbEq : b = decide (new.val.length = 0) := by
    unfold core.slice.Slice.is_empty at hb; cases Result.ok_injective hb; rfl
  subst hbEq
  by_cases hnewEmpty : new.val.length = 0
  · simp only [hnewEmpty, decide_true, ↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have hb1Eq : b1 = decide (old_bucket.val.length = 0) := by
      unfold core.slice.Slice.is_empty at hb1; cases Result.ok_injective hb1; rfl
    subst hb1Eq
    by_cases holdEmpty : old_bucket.val.length = 0
    · simp only [holdEmpty, decide_true, ↓reduceIte] at h
      obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hOk
      exact ⟨Nat.le_refl _, fun d0 c0 hx0 =>
        ⟨d0, c0, [], hx0, Nat.le_refl _, fun _ _ => rfl, by simp [leBytes32], by simp, fun j hj => by simp at hj⟩⟩
    · simp only [holdEmpty, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨rW, out1⟩, hWrite, h⟩ := bind_eq_ok h
      cases rW with
      | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
      | Ok _ =>
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        simp only [lift] at hi2; cases Result.ok_injective hi2
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        simp only [lift] at ho; cases Result.ok_injective ho
        obtain ⟨wr1, hwr1, h⟩ := bind_eq_ok h
        obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases core.result.Result.Ok.inj hOk
        have hi1Val : i1.val = old_bucket.val.length / 2 := by
          have h2u : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
          have hsp := Usize.div_spec (x := Slice.len old_bucket) (y := 2#usize) (by omega)
          rw [hi1] at hsp; simpa [WP.spec_ok, Slice.len, h2u] using hsp
        have hi2Val : (UScalar.cast UScalarTy.U32 i1).val = old_bucket.val.length / 2 := by
          rw [u32_cast_usize_val_h (by omega), hi1Val]
        obtain ⟨hwVal, _⟩ := u32_checked_add_some (option_expect_some hwr1)
        rw [hi2Val] at hwVal
        refine ⟨by omega, fun d0 c0 hx0 => ?_⟩
        obtain ⟨d1, c1, hx1, hd01, -, hv1⟩ := u32s_view hs hx0 hWrite
        refine ⟨d1, c1, old_bucket.val, hx1, hd01, fun j hj => ?_, ?_, by omega, holdP⟩
        · rw [hv1 j, show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_right hj]
        · rw [hv1 (HINTS - 1), show flat.HINTS.val = HINTS from sec_HINTS_val, ite_eq_left rfl]
  · simp only [hnewEmpty, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have hb1Eq : b1 = decide (old_bucket.val.length = 0) := by
      unfold core.slice.Slice.is_empty at hb1; cases Result.ok_injective hb1; rfl
    subst hb1Eq
    by_cases holdEmpty : old_bucket.val.length = 0
    · simp only [holdEmpty, decide_true, ↓reduceIte] at h
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      have hiterEq : iter = { slice := new, i := 0 } := by
        unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
        cases Result.ok_injective hiter; rfl
      subst hiterEq
      obtain ⟨hwLe, hwDiff, hbody⟩ := write_hint_bucket_loop0_spec wi si abs hs P new input
        hnewLen hnewP new.val.length out out' written written' { slice := new, i := 0 }
        rfl (Nat.zero_le _) (by simp) h
      refine ⟨hwLe, fun d0 c0 hx0 => ?_⟩
      obtain ⟨d1, c1, ws, hx1, hd01, hother, hsec, hlen, hP⟩ := hbody d0 c0 hx0
      exact ⟨d1, c1, ws, hx1, hd01, hother, hsec, by omega, hP⟩
    · simp only [holdEmpty, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨old_pairs, hop, h⟩ := bind_eq_ok h
      have hopVal : old_pairs.val = old_bucket.val.length / 2 := by
        have h2u : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
        have hsp := Usize.div_spec (x := Slice.len old_bucket) (y := 2#usize) (by omega)
        rw [hop] at hsp; simpa [WP.spec_ok, Slice.len, h2u] using hsp
      obtain ⟨s, hs1, h⟩ := bind_eq_ok h
      cases s with
      | inl errP =>
        obtain ⟨rE, outE⟩ := errP
        obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h)
        subst hOk
        exact (write_hint_bucket_loop1_inl_ne_ok wi si old_bucket new input old_pairs
          (old_pairs.val + new.val.length) out outE written 0#usize 0#usize written'
          (by scalar_tac) (by scalar_tac) (by scalar_tac) hs1).elim
      | inr okP =>
        obtain ⟨i1, out1⟩ := okP
        obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases core.result.Result.Ok.inj hOk
        obtain ⟨hwLe, hwDiff, hbody⟩ := write_hint_bucket_loop1_spec wi si abs hs P old_bucket new input
          old_pairs (by omega) (by omega) holdP hnewP (old_pairs.val + new.val.length) out out1 written written'
          0#usize 0#usize (by scalar_tac) (by scalar_tac) (by scalar_tac) hs1
        refine ⟨hwLe, fun d0 c0 hx0 => ?_⟩
        obtain ⟨d1, c1, ws, hx1, hd01, hother, hsec, hlen, hP⟩ := hbody d0 c0 hx0
        exact ⟨d1, c1, ws, hx1, hd01, hother, hsec, by omega, hP⟩

private theorem stream_hint_table_ext_loop_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) :
    ∀ (m : Nat) (back : snapshot.encode.write_hints_extending.closure_1 W → Usize)
      (out out' : flat.writer.Writer W) (bl : snapshot.encode.write_hints_extending.closure_1 W)
      (buf : alloc.vec.Vec U32) (offset finalOff : U32)
      (iter : core.ops.range.Range U32) (backVal : Usize),
      iter.start.val ≤ iter.end.val → iter.end.val - iter.start.val = m →
      snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop wi si wi si back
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
    rw [snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.eq_1] at h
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
    rw [snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.eq_1] at h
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
        | Err _ =>
          cases Sum.inr.inj (Result.ok_injective hs0)
          cases hOk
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

private theorem lawfulRustOrd_u32_h :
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

private theorem lawfulRustOrd_u64_h :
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

private theorem fill_hint_word_loop_spec (word : U32) :
    ∀ (m : Nat) (s out : Slice (U32 × U32)) (i : Usize),
      s.val.length - i.val = m →
      (∀ j (hj : j < s.val.length), j < i.val → (s.val[j]'hj).1 = word) →
      snapshot.encode.fill_hint_word_loop s word i = Result.ok out →
      out.val = (s.val.map Prod.snd).map (fun id => (word, id)) := by
  intro m
  induction m with
  | zero =>
    intro s out i hm hp h
    rw [snapshot.encode.fill_hint_word_loop.eq_1] at h
    have hge : ¬ i < Slice.len s := by change ¬ i.val < s.val.length; omega
    simp only [hge, ↓reduceIte] at h
    cases Result.ok_injective h
    exact (hint_uniform fun j hj => hp j hj (by omega)).symm
  | succ m ih =>
    intro s out i hm hp h
    rw [snapshot.encode.fill_hint_word_loop.eq_1] at h
    have hlt : i < Slice.len s := by change i.val < s.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨p, back⟩, hget, h⟩ := bind_eq_ok h
    obtain ⟨next, hnext, h⟩ := bind_eq_ok h
    simp only [lift] at hnext
    cases Result.ok_injective hnext
    have hn := hint_succ hlt
    have hids := hint_set_id hget word
    have hl := congrArg List.length hids
    simp only [List.length_map] at hl
    rw [← hids]
    exact ih _ _ _ (by rw [hl, hn]; omega) (by rw [hn]; exact hint_set_word hget word hp) h

private theorem fill_hint_word_spec {s out : Slice (U32 × U32)} {word : U32}
    (h : snapshot.encode.fill_hint_word s word = Result.ok out) :
    out.val = (s.val.map Prod.snd).map (fun id => (word, id)) :=
  fill_hint_word_loop_spec word _ s out 0#usize rfl (fun _ _ hlt => (Nat.not_lt_zero _ hlt).elim) h

private theorem hint_group_perm {s group sorted filled : Slice (U32 × U32)}
    {back : Slice (U32 × U32) → Slice (U32 × U32)} {lo hi : Usize} {low id : U32}
    (hfirst : Slice.index_usize s lo = Result.ok (low, id))
    (hscan : ∀ j (hj : j < s.val.length), lo.val + 1 ≤ j → j < hi.val → (s.val[j]'hj).1 = low)
    (hborrow : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice (U32 × U32)) s
      { start := lo, «end» := hi } = Result.ok (group, back))
    (hids : (sorted.val.map Prod.snd).Perm (group.val.map Prod.snd))
    (hfill : filled.val = (sorted.val.map Prod.snd).map (fun id => (low, id))) :
    (back filled).val.Perm s.val := by
  obtain ⟨hle, _, hval, hback⟩ := hint_range hborrow
  have hlen : filled.val.length = group.val.length := by simpa [hfill] using hids.length_eq
  rw [hback filled hlen, hfill]
  apply hint_range_perm hle hval _ hids
  intro j hj hj1 hj2
  by_cases heq : j = lo.val
  · subst j
    obtain ⟨_, hx⟩ := slice_index_pair_h hfirst
    exact congrArg Prod.fst hx.symm
  · exact hscan j hj (by omega) hj2

private theorem hint_bucket_valid {v : alloc.vec.Vec (U32 × U32)}
    {s sorted : Slice (U32 × U32)} {lo hi : Nat} {P : U32 → Prop}
    (hnewLen : v.val.length ≤ U32.max) (hnewP : ∀ e ∈ v.val, P e.2)
    (hval : s.val = (v.val.drop lo).take (hi - lo))
    (hids : (sorted.val.map Prod.snd).Perm (s.val.map Prod.snd)) :
    sorted.val.length ≤ U32.max ∧ ∀ e ∈ sorted.val, P e.2 := by
  have hlen : sorted.val.length = s.val.length := by simpa using hids.length_eq
  constructor
  · rw [hlen, hval, List.length_take, List.length_drop]; omega
  · intro e he
    obtain ⟨f, hf, heq⟩ := List.mem_map.mp (hids.subset (List.mem_map_of_mem he))
    rw [hval] at hf
    rw [← heq]
    exact hnewP f (List.mem_of_mem_drop (List.mem_of_mem_take hf))

private theorem hint_scan_spec {input : parse.Input} {s : Slice (U32 × U32)}
    {prev start : Usize} {low low1 id : U32} :
    ∀ (m : Nat) (i stop : Usize),
      s.val.length - i.val = m →
      snapshot.encode.order_hint_bucket_loop1_loop0 input s prev start low i low1 id = Result.ok stop →
      i.val ≤ stop.val ∧ ∀ j (hj : j < s.val.length), i.val ≤ j → j < stop.val → (s.val[j]'hj).1 = low := by
  intro m
  induction m with
  | zero =>
    intro i stop hm h
    rw [snapshot.encode.order_hint_bucket_loop1_loop0.eq_1] at h
    have hge : ¬ i < Slice.len s := by change ¬ i.val < s.val.length; omega
    simp only [hge, ↓reduceIte, Std.bind_ok] at h
    cases Result.ok_injective h
    exact ⟨le_rfl, fun _ _ _ _ => by omega⟩
  | succ m ih =>
    intro i stop hm h
    rw [snapshot.encode.order_hint_bucket_loop1_loop0.eq_1] at h
    have hlt : i < Slice.len s := by change i.val < s.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, hstep, h⟩ := bind_eq_ok h
    obtain ⟨⟨a, y⟩, hget, hstep⟩ := bind_eq_ok hstep
    change (if a = low then _ else _) = _ at hstep
    by_cases heq : a = low
    · rw [ite_eq_left heq] at hstep
      obtain ⟨_, hnext, hstep⟩ := bind_eq_ok hstep
      simp only [lift] at hnext
      cases Result.ok_injective hnext
      cases Result.ok_injective hstep
      have hn := hint_succ hlt
      obtain ⟨hlo, hc⟩ := ih (Usize.wrapping_add i 1#usize) stop (by omega) h
      refine ⟨by omega, ?_⟩
      intro j hj hj1 hj2
      by_cases hjEq : j = i.val
      · subst j
        obtain ⟨_, hx⟩ := slice_index_pair_h hget
        exact (congrArg Prod.fst hx.symm).trans heq
      · exact hc j hj (by omega) hj2
    · rw [ite_eq_right heq] at hstep
      cases Result.ok_injective hstep
      cases Result.ok_injective h
      exact ⟨le_rfl, fun _ _ _ _ => by omega⟩

private theorem hint_low_ids {input : parse.Input} {s out : Slice (U32 × U32)} {i stop : Usize}
    (h : snapshot.encode.order_hint_bucket_loop0 input s i = Result.ok (out, stop)) :
    out.val.map Prod.snd = s.val.map Prod.snd := by
  generalize hm : s.val.length - i.val = m
  induction m generalizing s i with
  | zero =>
    rw [snapshot.encode.order_hint_bucket_loop0.eq_1] at h
    have hge : ¬ i < Slice.len s := by change ¬ i.val < s.val.length; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | succ m ih =>
    rw [snapshot.encode.order_hint_bucket_loop0.eq_1] at h
    have hlt : i < Slice.len s := by change i.val < s.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨p, back⟩, hget, h⟩ := bind_eq_ok h
    obtain ⟨word, _, h⟩ := bind_eq_ok h
    obtain ⟨_, hnext, h⟩ := bind_eq_ok h
    simp only [lift] at hnext
    cases Result.ok_injective hnext
    have hids := hint_set_id hget word
    have hl := congrArg List.length hids
    simp only [List.length_map] at hl
    exact (ih h (by rw [hl, hint_succ hlt]; omega)).trans hids

private theorem hint_high_ids {input : parse.Input} {s out : Slice (U32 × U32)} {i : Usize}
    (h : snapshot.encode.order_hint_bucket_loop1_loop1 input s i = Result.ok out) :
    out.val.map Prod.snd = s.val.map Prod.snd := by
  generalize hm : s.val.length - i.val = m
  induction m generalizing s i with
  | zero =>
    rw [snapshot.encode.order_hint_bucket_loop1_loop1.eq_1] at h
    have hge : ¬ i < Slice.len s := by change ¬ i.val < s.val.length; omega
    simp only [hge, ↓reduceIte] at h
    cases Result.ok_injective h
    rfl
  | succ m ih =>
    rw [snapshot.encode.order_hint_bucket_loop1_loop1.eq_1] at h
    have hlt : i < Slice.len s := by change i.val < s.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨p, back⟩, hget, h⟩ := bind_eq_ok h
    obtain ⟨word, _, h⟩ := bind_eq_ok h
    obtain ⟨_, hnext, h⟩ := bind_eq_ok h
    simp only [lift] at hnext
    cases Result.ok_injective hnext
    have hids := hint_set_id hget word
    have hl := congrArg List.length hids
    simp only [List.length_map] at hl
    exact (ih h (by rw [hl, hint_succ hlt]; omega)).trans hids

private theorem hint_groups_perm (hsort : Leap.Statement.SortUnstableByKeyLaw)
    {input : parse.Input} {s out : Slice (U32 × U32)} {i : Usize}
    {prev : Usize} (h : snapshot.encode.order_hint_bucket_loop1 input s prev i = Result.ok out) : out.val.Perm s.val := by
  generalize hm : s.val.length - i.val = m
  induction m using Nat.strong_induction_on generalizing s i with
  | ind m ih =>
    rw [snapshot.encode.order_hint_bucket_loop1.eq_1] at h
    split at h
    · rename_i hlt
      obtain ⟨⟨low, id⟩, hfirst, h⟩ := bind_eq_ok h
      obtain ⟨_, hn, h⟩ := bind_eq_ok h
      simp only [lift] at hn
      cases Result.ok_injective hn
      obtain ⟨stop, hscan, h⟩ := bind_eq_ok h
      obtain ⟨hlo, hc⟩ := hint_scan_spec _ _ _ rfl hscan
      rw [hint_succ hlt] at hlo hc
      obtain ⟨next, _, h⟩ := bind_eq_ok h
      have hlt' : s.val.length - stop.val < m := by
        change i.val < s.val.length at hlt
        omega
      split at h
      · obtain ⟨⟨group, back⟩, hborrow, h⟩ := bind_eq_ok h
        obtain ⟨high, hhigh, h⟩ := bind_eq_ok h
        obtain ⟨sorted, hsorted, h⟩ := bind_eq_ok h
        obtain ⟨filled, hfill, h⟩ := bind_eq_ok h
        have hkey : ∀ x : U32 × U32,
            (snapshot.encode.order_hint_bucket.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairU32U32U64).call_mut () x =
              Result.ok (UScalar.wrapping_shl_IScalar (core.convert.num.FromU64U32.from x.1) 32#i32 |||
                core.convert.num.FromU64U32.from (~~~ x.2), ()) := fun ⟨_, _⟩ => by
            simp [snapshot.encode.order_hint_bucket.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0PairU32U32U64.call_mut, lift]
        have hp := (hsort _ _ _ _ () high sorted lawfulRustOrd_u64_h hkey hsorted).1
        have hids := hp.map Prod.snd
        rw [hint_high_ids hhigh] at hids
        have hperm := hint_group_perm hfirst hc hborrow hids (fill_hint_word_spec hfill)
        exact (ih _ hlt' h (by rw [hperm.length_eq])).trans hperm
      · exact ih _ hlt' h rfl
    · cases Result.ok_injective h
      exact List.Perm.refl _

private theorem order_hint_bucket_ids (hsort : Leap.Statement.SortUnstableByKeyLaw)
    {input : parse.Input} {s out : Slice (U32 × U32)}
    (h : snapshot.encode.order_hint_bucket input s = Result.ok out) :
    (out.val.map Prod.snd).Perm (s.val.map Prod.snd) := by
  unfold snapshot.encode.order_hint_bucket at h
  obtain ⟨⟨low, _⟩, hlow, h⟩ := bind_eq_ok h
  obtain ⟨sorted, hsorted, h⟩ := bind_eq_ok h
  have hkey : ∀ x : U32 × U32,
      (snapshot.encode.order_hint_bucket.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32U32U32).call_mut () x =
        Result.ok (x.1, ()) := fun ⟨_, _⟩ => rfl
  have hp := (hsort _ _ _ _ () low sorted lawfulRustOrd_u32_h hkey hsorted).1
  rw [← hint_low_ids hlow]
  exact ((hint_groups_perm hsort h).trans hp).map Prod.snd

private theorem write_hints_ext_loop0_loop0_spec {W : Type}
    (out : flat.writer.Writer W) (input : parse.Input) (img : flat.Image)
    (nodeCount nameCount totalKeys oldNodes oldNames : U32)
    (oldDir oldHints : Slice U32) (newEntries : alloc.vec.Vec (U32 × U32))
    (writtenHints : U32) (ni : Usize) (nk : U32) (iter : core.ops.range.Range U32)
    (nk1 : U32) (oldBucket : Slice U32) (i1 i2 i3 i4 : Usize) :
    ∀ (m : Nat) (ni1 niEnd : Usize),
      ni1.val ≤ newEntries.val.length → newEntries.val.length - ni1.val = m →
      snapshot.encode.write_hints_extending_loop0_loop0 out input img nodeCount nameCount totalKeys
        oldNodes oldNames oldDir oldHints newEntries writtenHints ni nk iter nk1 oldBucket ni1 i1 i2 i3 i4 =
        Result.ok niEnd →
      ni1.val ≤ niEnd.val ∧ niEnd.val ≤ newEntries.val.length ∧
        ∀ j (hj : j < newEntries.val.length), ni1.val ≤ j → j < niEnd.val →
          (newEntries.val[j]'hj).1 = nk1 := by
  intro m
  induction m with
  | zero =>
    intro ni1 niEnd hle hm h
    rw [snapshot.encode.write_hints_extending_loop0_loop0.eq_1] at h
    have hge : ¬ ni1 < alloc.vec.Vec.len newEntries := by change ¬ ni1.val < newEntries.val.length; omega
    simp only [hge, ↓reduceIte, Std.bind_ok] at h
    cases Result.ok_injective h
    exact ⟨Nat.le_refl _, hle, fun _ _ _ _ => by omega⟩
  | succ m ih =>
    intro ni1 niEnd hle hm h
    rw [snapshot.encode.write_hints_extending_loop0_loop0.eq_1] at h
    have hlt : ni1 < alloc.vec.Vec.len newEntries := by change ni1.val < newEntries.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨s, hs0, h⟩ := bind_eq_ok h
    obtain ⟨⟨i6, y⟩, hget, hs0⟩ := bind_eq_ok hs0
    change (if i6 = nk1 then _ else _) = _ at hs0
    by_cases hEq : i6 = nk1
    · rw [ite_eq_left hEq] at hs0
      obtain ⟨niNext, hniNext, hs0⟩ := bind_eq_ok hs0
      simp only [lift] at hniNext; cases Result.ok_injective hniNext
      cases Result.ok_injective hs0
      have hniNextVal : (Usize.wrapping_add ni1 1#usize).val = ni1.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
        have hbd : ni1.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := newEntries.property; have := usize_max_lt_pow_h; omega
        rw [h1u, Nat.mod_eq_of_lt hbd]
      obtain ⟨h1, h2, hc⟩ := ih (Usize.wrapping_add ni1 1#usize) niEnd (by omega) (by omega) h
      refine ⟨by omega, h2, ?_⟩
      intro j hj hlo hhi
      by_cases hjEq : j = ni1.val
      · subst j
        obtain ⟨_, hx⟩ := slice_index_pair_h (s := newEntries.slice) hget
        exact (congrArg Prod.fst hx.symm).trans hEq
      · exact hc j hj (by omega) hhi
    · rw [ite_eq_right hEq] at hs0
      cases Result.ok_injective hs0
      cases Result.ok_injective h
      exact ⟨Nat.le_refl _, hle, fun _ _ _ _ => by omega⟩

private theorem write_hints_ext_loop0_spec {W : Type}
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (hs : SinkFollows wi si abs) (P : U32 → Prop) (hsort : Leap.Statement.SortUnstableByKeyLaw)
    (input : parse.Input) (img : flat.Image)
    (nodeCount nameCount totalKeys oldNodes oldNames : U32)
    (oldDir oldHints : Slice U32) (newEntries : alloc.vec.Vec (U32 × U32))
    (i1 i2 i3 i4 : Usize)
    (holdDirMono : ∀ k (hk : k + 1 < oldDir.val.length),
      (oldDir.val[k]'(by omega)).val ≤ (oldDir.val[k + 1]'hk).val ∧
      2 * (oldDir.val[k + 1]'hk).val ≤ oldHints.val.length)
    (holdHintsP : ∀ j (hj : 2 * j + 1 < oldHints.val.length), P (oldHints.val[2 * j + 1]'hj))
    (hnewLen : newEntries.val.length ≤ U32.max)
    (hnewP : ∀ e ∈ newEntries.val, P e.2) :
    ∀ (m : Nat) (iter : core.ops.range.Range U32) (out out' : flat.writer.Writer W)
      (written : U32) (ni : Usize),
      iter.start.val ≤ iter.end.val → iter.end.val - iter.start.val = m →
      ni.val ≤ newEntries.val.length →
      snapshot.encode.write_hints_extending_loop0 wi si iter out input img nodeCount nameCount totalKeys
        oldNodes oldNames oldDir oldHints newEntries written ni i1 i2 i3 i4 = Result.ok (.Ok (), out') →
      ∀ d0 c0, WriterAt abs out d0 c0 →
        ∃ d1 c1, ∃ hintWs tableWs : List U32,
          WriterAt abs out' d1 c1 ∧ d0.length ≤ d1.length ∧
          (∀ j, j ≠ HINTS - 1 → j ≠ HINT_TABLE - 1 → secView d1 c1 j = secView d0 c0 j) ∧
          secView d1 c1 (HINTS - 1) = secView d0 c0 (HINTS - 1) ++ leBytes32 hintWs ∧
          secView d1 c1 (HINT_TABLE - 1) = secView d0 c0 (HINT_TABLE - 1) ++ leBytes32 tableWs ∧
          hintWs.length % 2 = 0 ∧
          tableWs.length = totalKeys.val + 1 ∧
          (∀ (h0 : 0 < tableWs.length), tableWs[0]'h0 = 0#u32) ∧
          (∀ (ht : totalKeys.val < tableWs.length), (tableWs[totalKeys.val]'ht).val = written.val + hintWs.length / 2) ∧
          (∀ k (hk : k + 1 < tableWs.length), (tableWs[k]'(by omega)).val ≤ (tableWs[k + 1]'hk).val) ∧
          ∀ j (hj : 2 * j + 1 < hintWs.length), P (hintWs[2 * j + 1]'hj) := by
  intro m
  induction m generalizing newEntries with
  | zero =>
    intro iter out out' written ni hle hm hni h
    rw [snapshot.encode.write_hints_extending_loop0.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, _⟩ := (range_next_u32 hnext).2 (by omega)
    subst ho
    by_cases hniEq : ni = alloc.vec.Vec.len newEntries
    · simp only [hniEq, ↓reduceIte] at h
      obtain ⟨⟨rT, out1, c⟩, hstream, h⟩ := bind_eq_ok h
      cases rT with
      | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
      | Ok val =>
        rcases c with ⟨_, _, _, _, _, dir_ni, _⟩
        change (if dir_ni = alloc.vec.Vec.len newEntries then
          if val = written then Result.ok (core.result.Result.Ok (), out1)
          else (do let _ ← core.fmt.Arguments.from_str (toStr "hint directory total mismatch"); fail Error.panic)
        else (do let _ ← core.fmt.Arguments.from_str (toStr "a hinted node's key beyond the index"); fail Error.panic)) =
          Result.ok (core.result.Result.Ok (), out') at h
        by_cases hdirNi : dir_ni = alloc.vec.Vec.len newEntries
        · simp only [hdirNi, ↓reduceIte] at h
          by_cases hvalEq : val = written
          · simp only [hvalEq, ↓reduceIte] at h
            obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective h)
            unfold snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1 at hstream
            obtain ⟨⟨rT', out1', backVal⟩, hloop, hstream⟩ := bind_eq_ok hstream
            obtain ⟨hrT', hp2⟩ := Prod.mk.inj (Result.ok_injective hstream)
            obtain ⟨hout1', _⟩ := Prod.mk.inj hp2
            rw [hrT', hout1', houtEq] at hloop
            have h0val : (0#u32 : U32).val = 0 := U32.ofNatCore_val_eq _
            have hbufNil : (alloc.vec.Vec.with_capacity U32 snapshot.encode.stream_hint_table.CHUNK).val = [] := rfl
            intro d0 c0 hx0
            obtain ⟨d1, c1, tableWs, hx1, hd01, hother, hsecT, hlenT, h0T, hendT, hmonoT⟩ :=
              stream_hint_table_ext_loop_spec wi si abs hs totalKeys.val _ out out' _ _ 0#u32 val
                { start := 0#u32, «end» := totalKeys } backVal (by dsimp only; omega) (by dsimp only; omega) hloop d0 c0 hx0
            rw [hbufNil, List.nil_append] at hsecT
            refine ⟨d1, c1, [], tableWs, hx1, hd01, fun j _ hj2 => hother j hj2,
              by rw [hother (HINTS - 1) (by decide)]; simp [leBytes32], hsecT,
              rfl, hlenT, h0T, fun ht => by rw [hendT ht, hvalEq]; simp, hmonoT, fun j hj => by simp at hj⟩
          · simp only [hvalEq, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h; exact (fail_not_ok h).elim
        · simp only [hdirNi, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h; exact (fail_not_ok h).elim
    · simp only [hniEq, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; exact (fail_not_ok h).elim
  | succ m ih =>
    intro iter out out' written ni hle hm hni h
    rw [snapshot.encode.write_hints_extending_loop0.eq_1] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hst1, hend1⟩ := (range_next_u32 hnext).1 (by omega)
    subst ho
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    obtain ⟨oldBucket, holdB, h⟩ := bind_eq_ok h
    have holdBProps : oldBucket.val.length % 2 = 0 ∧ oldBucket.val.length / 2 ≤ U32.max ∧
        ∀ j (hj : 2 * j + 1 < oldBucket.val.length), P (oldBucket.val[2 * j + 1]'hj) := by
      cases o1 with
      | none =>
        cases Result.ok_injective holdB
        exact ⟨rfl, Nat.zero_le _, fun j hj => by simp at hj⟩
      | some ok1 =>
        obtain ⟨i5, hi5, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hi5; cases Result.ok_injective hi5
        obtain ⟨i6, hi6, holdB⟩ := bind_eq_ok holdB
        obtain ⟨lo, hlo, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hlo; cases Result.ok_injective hlo
        obtain ⟨i7, hi7, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hi7; cases Result.ok_injective hi7
        obtain ⟨i8, hi8, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hi8; cases Result.ok_injective hi8
        obtain ⟨i9, hi9, holdB⟩ := bind_eq_ok holdB
        obtain ⟨hi, hhi, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hhi; cases Result.ok_injective hhi
        obtain ⟨i10, hi10, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hi10; cases Result.ok_injective hi10
        obtain ⟨i11, hi11, holdB⟩ := bind_eq_ok holdB
        simp only [lift] at hi11; cases Result.ok_injective hi11
        obtain ⟨hi5Lt, hi6Eq⟩ := slice_index_u32_h hi6
        obtain ⟨hi8Lt, hi9Eq⟩ := slice_index_u32_h hi9
        have hok1Cast : (UScalar.cast UScalarTy.Usize ok1).val = ok1.val := usize_cast_u32_val_h ok1
        have hi8Val : (Usize.wrapping_add (UScalar.cast UScalarTy.Usize ok1) 1#usize).val = ok1.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hok1Cast]
          have h1u : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
          have hbd : ok1.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have := oldDir.property; have := usize_max_lt_pow_h; omega
          rw [h1u, Nat.mod_eq_of_lt hbd]
        have hok1Succ : ok1.val + 1 < oldDir.val.length := by rwa [hi8Val] at hi8Lt
        obtain ⟨hloLeHi, hhiBound⟩ := holdDirMono ok1.val hok1Succ
        have hi6Val : i6.val = (oldDir.val[ok1.val]'(by omega)).val := by
          rw [hi6Eq]; simp [hok1Cast]
        have hi9Val : i9.val = (oldDir.val[ok1.val + 1]'hok1Succ).val := by
          rw [hi9Eq]; simp [hi8Val]
        have hloVal : (UScalar.cast UScalarTy.Usize i6).val = i6.val := usize_cast_u32_val_h i6
        have hhiVal : (UScalar.cast UScalarTy.Usize i9).val = i9.val := usize_cast_u32_val_h i9
        have hi10Val : (Usize.wrapping_mul (UScalar.cast UScalarTy.Usize i6) 2#usize).val = 2 * i6.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hloVal]
          have h2u : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
          have hbd : 2 * i6.val < 2 ^ UScalarTy.Usize.numBits := by
            have := oldHints.property; have := usize_max_lt_pow_h; omega
          rw [h2u, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
        have hi11Val : (Usize.wrapping_mul (UScalar.cast UScalarTy.Usize i9) 2#usize).val = 2 * i9.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hhiVal]
          have h2u : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
          have hbd : 2 * i9.val < 2 ^ UScalarTy.Usize.numBits := by
            have := oldHints.property; have := usize_max_lt_pow_h; omega
          rw [h2u, Nat.mul_comm, Nat.mod_eq_of_lt hbd]
        obtain ⟨_, _, holdBVal⟩ := slice_index_range_u32_h holdB
        rw [hi10Val, hi11Val] at holdBVal
        have hlenB : oldBucket.val.length = 2 * (i9.val - i6.val) := by
          rw [holdBVal, List.length_take, List.length_drop]; omega
        have limit : i9.val ≤ U32.max := by
          have below := i9.hBounds
          simp only [U32.max, U32.numBits, UScalarTy.numBits] at below ⊢
          omega
        refine ⟨by omega, by omega, fun j hj => ?_⟩
        simp only [holdBVal, List.getElem_take, List.getElem_drop]
        have hidx : 2 * (i6.val + j) + 1 < oldHints.val.length := by omega
        have := holdHintsP (i6.val + j) hidx
        simpa [Nat.mul_add, Nat.add_assoc] using this
    obtain ⟨niEnd, hloop0, h⟩ := bind_eq_ok h
    obtain ⟨hniLeEnd, hniEndLe, hword⟩ := write_hints_ext_loop0_loop0_spec out input img
      nodeCount nameCount totalKeys oldNodes oldNames oldDir oldHints newEntries written ni
      iter.start iter1 iter.start oldBucket i1 i2 i3 i4 (newEntries.val.length - ni.val) ni niEnd
      hni rfl hloop0
    obtain ⟨⟨bucket, back⟩, hborrow, h⟩ := bind_eq_ok h
    obtain ⟨_, _, hval, hback⟩ := hint_vec_range hborrow
    obtain ⟨sorted, hsortBucket, h⟩ := bind_eq_ok h
    have hids := order_hint_bucket_ids hsort hsortBucket
    have hlen : sorted.val.length = bucket.val.length := by simpa using hids.length_eq
    obtain ⟨hsNewLen, hsNewP⟩ := hint_bucket_valid hnewLen hnewP hval hids
    obtain ⟨⟨rB, out1⟩, hbucket, h⟩ := bind_eq_ok h
    cases rB with
    | Err _ => obtain ⟨hOk, _⟩ := Prod.mk.inj (Result.ok_injective h); cases hOk
    | Ok val =>
      obtain ⟨hwLe, hbuckSpec⟩ := write_hint_bucket_spec wi si abs hs P out out1 input oldBucket sorted
        written val holdBProps.1 holdBProps.2.1 hsNewLen holdBProps.2.2 hsNewP hbucket
      obtain ⟨restored, hfill, h⟩ := bind_eq_ok h
      have hrestore := fill_hint_word_spec hfill
      have hperm : (back restored).val.Perm newEntries.val := by
        rw [hback restored (by rw [hrestore, List.length_map, List.length_map, hlen]), hrestore]
        exact hint_range_perm hniLeEnd hval hword hids
      have htotal := hperm.length_eq
      have hP : ∀ e ∈ (back restored).val, P e.2 :=
        fun e he => hnewP e (hperm.subset he)
      have hrest := ih (back restored) (by rw [htotal]; exact hnewLen) hP iter1 out1 out' val niEnd
        (by rw [hend1]; omega) (by rw [hend1]; omega) (by omega) h
      intro d0 c0 hx0
      obtain ⟨dm, cm, wsStep, hxm, hd0m, hotherM, hsecM, hlenStep, hPStep⟩ := hbuckSpec d0 c0 hx0
      obtain ⟨d1, c1, hintR, tableWs, hx1, hdm1, hother1, hsecH1, hsecT1, hevenR, hlenT, h0T, hendT, hmonoT, hPR⟩ :=
        hrest dm cm hxm
      refine ⟨d1, c1, wsStep ++ hintR, tableWs, hx1, Nat.le_trans hd0m hdm1,
        fun j hj1 hj2 => by rw [hother1 j hj1 hj2, hotherM j hj1],
        by rw [hsecH1, hsecM, leBytes32_append, List.append_assoc],
        by rw [hsecT1, hotherM (HINT_TABLE - 1) (by decide)],
        by rw [List.length_append, hlenStep]; omega,
        hlenT, h0T, fun ht => by rw [hendT ht, List.length_append, hlenStep]; omega, hmonoT, fun j hj => ?_⟩
      by_cases h1 : 2 * j + 1 < wsStep.length
      · rw [List.getElem_append_left h1]; exact hPStep j h1
      · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        have hj2 : 2 * (j - (val.val - written.val)) + 1 < hintR.length := by
          rw [List.length_append] at hj; omega
        have hidxEq : 2 * j + 1 - wsStep.length = 2 * (j - (val.val - written.val)) + 1 := by omega
        simpa [hidxEq] using hPR (j - (val.val - written.val)) hj2

private theorem decodeProjection_sizes {f : ImageFormat} {b : ByteArray} {V : ImageProjection}
    (h : decodeProjection f b = some V) :
    ∃ d, loadDirectory f b = .ok d ∧
      V.nodes.size = d.countOf PACKED_NODES ∧ V.keys.size = d.countOf NAMES := by
  obtain ⟨d, pairs, hld, hkeys, -, -, hnodes, -, -⟩ := decodeProjection_fields h
  exact ⟨d, hld, (decodeAll_at hnodes).1, (decodeAll_at hkeys).1⟩

private theorem extendedHintReadback {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hok : WriterStoreOK input) (hb : ExtendingBaseWitness input baseImg)
    {nodeCount nameCount totalKeys : U32} {hintWs tableWs : List U32}
    (hncVal : nodeCount.val = arenaLen input.t.scope.packed)
    (hnmVal : nameCount.val = arenaLen input.env.names)
    (hBaseNodesSize : hb.baseV.nodes.size = hb.baseDir.countOf PACKED_NODES)
    (hBaseKeysSize : hb.baseV.keys.size = hb.baseDir.countOf NAMES)
    (htotVal : totalKeys.val = hintKeys nodeCount.val nameCount.val)
    (hlenT : tableWs.length = totalKeys.val + 1)
    (h0T : ∀ h : 0 < tableWs.length, tableWs[0]'h = 0#u32)
    (hendT : ∀ h : totalKeys.val < tableWs.length,
      (tableWs[totalKeys.val]'h).val = (0#u32 : U32).val + hintWs.length / 2)
    (hmonoT : ∀ j (hj : j + 1 < tableWs.length),
      (tableWs[j]'(by omega)).val ≤ (tableWs[j + 1]'hj).val)
    (hPH : ∀ j (hj : 2 * j + 1 < hintWs.length),
      (∃ n, hb.baseV.nodes[(hintWs[2 * j + 1]'hj).val]? = some n ∧
        (hintKey hb.baseV.nodes.size hb.baseV.keys.size n).isSome) ∨
      NewHintIdOK input nodeCount nameCount (hintWs[2 * j + 1]'hj))
    (b : ByteArray) (dir : Directory) (V : ImageProjection)
    (hcntP : dir.countOf PACKED_NODES = nodeCount.val)
    (hcntN : dir.countOf NAMES = nameCount.val)
    (hcntH : dir.countOf HINTS = hintWs.length / 2)
    (hcntHT : dir.countOf HINT_TABLE = tableWs.length)
    (huH : ∀ j (hj : j < hintWs.length), u32At b dir HINTS j = some (hintWs[j]'hj).val)
    (huHT : ∀ j (hj : j < tableWs.length), u32At b dir HINT_TABLE j = some (tableWs[j]'hj).val)
    (hterms : (termList input.t.scope).map (·.bind nodeView) = V.nodes.toList.map some)
    (hkeysSize : V.keys.size = nameCount.val) :
    BaseHintTableOK b dir V ∧
    ∃ ids, hintIds b dir = some ids ∧
      ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome := by
  have h0val : (0#u32 : U32).val = 0 := U32.ofNatCore_val_eq _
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
      | zero => exact Function.const _ rfl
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
    have hsum : V.nodes.size + V.keys.size < 2 ^ 32 := by
      have bound : totalKeys.val < 2 ^ 32 := totalKeys.hBounds
      unfold hintKeys at htotVal
      omega
    rcases hPH j hj with ⟨n, hnB, hhkB⟩ | ⟨hidLt, p, k, hp, hkey⟩
    · have hidLtB : (hintWs[2 * j + 1]'hj).val < hb.baseV.nodes.size := by
        by_contra hge; rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnB; cases hnB
      have hnEq : hb.baseV.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtB = n := by
        rw [Array.getElem?_eq_getElem hidLtB] at hnB; exact Option.some.inj hnB
      have hpref := hb.prefixNodes (hintWs[2 * j + 1]'hj).val hidLtB
      rw [hnEq] at hpref
      have hidLtV : (hintWs[2 * j + 1]'hj).val < V.nodes.size := by
        have := hb.packedLe; omega
      have htermAt : (termCell input.t.scope (hintWs[2 * j + 1]'hj).val).bind nodeView =
          some (V.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtV) := by
        have hget := congrArg (fun l => l[(hintWs[2 * j + 1]'hj).val]?) hterms
        simp only [List.getElem?_map, termList, List.getElem?_range (show (hintWs[2 * j + 1]'hj).val < arenaLen input.t.scope.packed by omega),
          Option.map_some, List.getElem?_eq_getElem (show (hintWs[2 * j + 1]'hj).val < V.nodes.toList.length by simpa using hidLtV)] at hget
        simpa using hget
      rw [hpref] at htermAt
      have hVeq : V.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtV = n := (Option.some.inj htermAt).symm
      refine ⟨n, by rw [Array.getElem?_eq_getElem hidLtV, hVeq],
        hintKey_mono (by have := hb.packedLe; omega) (by have := hb.namesLe; omega) hsum hhkB⟩
    · have hidLtV : (hintWs[2 * j + 1]'hj).val < V.nodes.size := by omega
      have htermAt : (termCell input.t.scope (hintWs[2 * j + 1]'hj).val).bind nodeView =
          some (V.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtV) := by
        have hget := congrArg (fun l => l[(hintWs[2 * j + 1]'hj).val]?) hterms
        simp only [List.getElem?_map, termList, List.getElem?_range hidLt,
          Option.map_some, List.getElem?_eq_getElem (show (hintWs[2 * j + 1]'hj).val < V.nodes.toList.length by simpa using hidLtV)] at hget
        simpa using hget
      obtain ⟨nd, hnd, hnv2⟩ := Option.bind_eq_some_iff.mp htermAt
      rw [packed_hintKey_eq hok.packedUncached hidLt hp hnd] at hkey
      obtain ⟨nv, hnv, hhk⟩ := hintKey_of_hint_index_key hkey
      cases Option.some.inj (hnv.symm.trans hnv2)
      refine ⟨V.nodes[(hintWs[2 * j + 1]'hj).val]'hidLtV, Array.getElem?_eq_getElem hidLtV, ?_⟩
      rw [hVnodesSize, hkeysSize]; exact hhk
  have hendVal : (tableWs[totalKeys.val]'(by omega)).val = hintWs.length / 2 := by
    have := hendT (by omega); rw [h0val, Nat.zero_add] at this; exact this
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
    | zero => exact Function.const _ (Nat.le_refl _)
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hmonoT (k + 1 + d) hd
      exact Nat.le_trans h1 h2
  have hlast := hleEnd (totalKeys.val - (k + 1)) (by omega)
  have hidxEq : k + 1 + (totalKeys.val - (k + 1)) = totalKeys.val := by omega
  simp only [hidxEq, hendVal] at hlast
  omega

theorem writeHintsExtendingSpec : WriteHintsExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 nodeCount nameCount totalKeys hsort hs hok ⟨hb⟩
    hncVal hnmVal htotVal hcall
  unfold snapshot.encode.write_hints_extending at hcall
  obtain ⟨i0, hi0, hcall1⟩ := bind_eq_ok hcall
  obtain ⟨oldNodes, _, hcall2⟩ := bind_eq_ok hcall1
  obtain ⟨i1, hi1, hcall3⟩ := bind_eq_ok hcall2
  obtain ⟨oldNames, _, hcall4⟩ := bind_eq_ok hcall3
  obtain ⟨oldDir, holdDir, hcall5⟩ := bind_eq_ok hcall4
  obtain ⟨oldHints, holdHints, hcall6⟩ := bind_eq_ok hcall5
  obtain ⟨newEntries, hentries, hcall10⟩ := bind_eq_ok hcall6
  unfold snapshot.encode.new_hint_entries at hentries
  obtain ⟨s, hs0, hentries⟩ := bind_eq_ok hentries
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs0; cases Result.ok_injective hs0
  obtain ⟨v, hv, hloop0⟩ := bind_eq_ok hentries
  obtain ⟨⟨s1, derefBack⟩, hdm, hcall11⟩ := bind_eq_ok hcall10
  have hs1Val : s1.val = newEntries.val ∧ ∀ s', (derefBack s').val = s'.val := by
    unfold alloc.vec.Vec.deref_mut at hdm; cases Result.ok_injective hdm; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨s2, hsortCall, hcall⟩ := bind_eq_ok hcall11
  obtain ⟨hheadsNodup, hheadsMem⟩ := Layered.Terms.interner_local_entries_spec hv
  obtain ⟨hnewOK, hnewNodup⟩ := new_hint_entries_loop0_spec input hok nodeCount nameCount
    (Layered.Terms.hintEntries v).length v (alloc.vec.Vec.new _) newEntries rfl hheadsNodup hheadsMem
    (fun _ h => by cases h) (fun _ h => by cases h) List.nodup_nil hloop0
  have hperm : s2.val.Perm newEntries.val := by
    have hkeyFn : ∀ x : U32 × U32,
        (snapshot.encode.write_hints_extending.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32U32U32 wi si).call_mut () x =
          Result.ok (x.1, ()) := fun ⟨_, _⟩ => rfl
    have hsp := (hsort _ _ _ _ () s1 s2 lawfulRustOrd_u32_h hkeyFn hsortCall).1
    rw [hs1Val.1] at hsp
    exact hsp
  have hnew1OK : ∀ e ∈ (derefBack s2).val, NewHintIdOK input nodeCount nameCount e.2 := by
    rw [hs1Val.2]; intro e he; exact hnewOK e (hperm.subset he)
  have hnew1Len : (derefBack s2).val.length ≤ U32.max := by
    rw [hs1Val.2, hperm.length_eq]
    have hleN := nodup_nat_length_le hnewNodup (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have := (hnewOK e he).1; omega)
    have hncMax : nodeCount.val ≤ U32.max := by have := nodeCount.hBounds; simp [U32.max, U32.numBits] at *; omega
    simp only [List.length_map] at hleN; omega
  obtain ⟨hBaseCnt, hBase0, hBaseEnd, hBaseMono, baseIds, hBaseIds, hBaseIdsOK⟩ := hb.tables.2.2.2
  obtain ⟨dP, hldP, hBaseNodesSize, hBaseKeysSize⟩ := decodeProjection_sizes hb.decoded
  have hdPEq : dP = hb.baseDir := by
    obtain ⟨_, _, _, hldL, _⟩ := hb.loaded; exact loadDirectory_det hldP hldL
  subst hdPEq
  have hreadHT := base_image_reads hb.loaded (sec := flat.HINT_TABLE)
    (by rw [sec_HINT_TABLE_val]; decide) (by rw [sec_HINT_TABLE_val]; decide)
  have hreadH := base_image_reads hb.loaded (sec := flat.HINTS)
    (by rw [sec_HINTS_val]; decide) (by rw [sec_HINTS_val]; decide)
  have holdDirLen : oldDir.val.length = hb.baseDir.countOf HINT_TABLE := by
    obtain ⟨sbHT, hsbHT, -⟩ := hreadHT.1
    obtain ⟨rnHT, hrnHT, hrnVal⟩ := hreadHT.2.1
    have hsec := base_section_of hb.loaded (by rw [sec_HINT_TABLE_val]; decide)
      (by rw [sec_HINT_TABLE_val]; decide) hsbHT hrnHT
    have h4 := base_u32s_length hsbHT holdDir
    have hw : widths.getD (flat.HINT_TABLE.val - 1) 0 = 4 := by rw [sec_HINT_TABLE_val]; decide
    rw [hw, show flat.HINT_TABLE.val = HINT_TABLE from sec_HINT_TABLE_val] at hsec
    omega
  have holdHintsLen : oldHints.val.length = 2 * hb.baseDir.countOf HINTS := by
    obtain ⟨sbH, hsbH, -⟩ := hreadH.1
    obtain ⟨rnH, hrnH, hrnVal⟩ := hreadH.2.1
    have hsec := base_section_of hb.loaded (by rw [sec_HINTS_val]; decide)
      (by rw [sec_HINTS_val]; decide) hsbH hrnH
    have h4 := base_u32s_length hsbH holdHints
    have hw : widths.getD (flat.HINTS.val - 1) 0 = 8 := by rw [sec_HINTS_val]; decide
    rw [hw, show flat.HINTS.val = HINTS from sec_HINTS_val] at hsec
    omega
  have holdDirMono : ∀ k (hk : k + 1 < oldDir.val.length),
      (oldDir.val[k]'(by omega)).val ≤ (oldDir.val[k + 1]'hk).val ∧
      2 * (oldDir.val[k + 1]'hk).val ≤ oldHints.val.length := by
    intro k hk
    obtain ⟨lo, hi, hlo, hhi, hle, hhiLe⟩ := hBaseMono k (by omega)
    have hu1 := hreadHT.2.2.2.1 oldDir holdDir k (by omega)
    have hu2 := hreadHT.2.2.2.1 oldDir holdDir (k + 1) hk
    rw [show flat.HINT_TABLE.val = HINT_TABLE from sec_HINT_TABLE_val] at hu1 hu2
    rw [hu1] at hlo; rw [hu2] at hhi
    have hloEq := Option.some.inj hlo
    have hhiEq := Option.some.inj hhi
    exact ⟨by omega, by omega⟩
  let P : U32 → Prop := fun id =>
    (∃ n, hb.baseV.nodes[id.val]? = some n ∧
      (hintKey hb.baseV.nodes.size hb.baseV.keys.size n).isSome) ∨
    NewHintIdOK input nodeCount nameCount id
  have holdHintsP : ∀ j (hj : 2 * j + 1 < oldHints.val.length), P (oldHints.val[2 * j + 1]'hj) := by
    intro j hj
    left
    unfold hintIds at hBaseIds
    have hf := List.forall₂_iff_get.mp (mapM_some_forall₂ hBaseIds)
    have hjC : j < hb.baseDir.countOf HINTS := by omega
    have hstep := hf.2 j (by simp [hjC]) (by have := hf.1; simp at this; omega)
    simp only [List.get_eq_getElem, List.getElem_range] at hstep
    have hu := hreadH.2.2.2.1 oldHints holdHints (2 * j + 1) hj
    rw [show flat.HINTS.val = HINTS from sec_HINTS_val] at hu
    rw [hu] at hstep
    have hmem : (oldHints.val[2 * j + 1]'hj).val ∈ baseIds := by
      rw [Option.some.inj hstep]; exact List.getElem_mem _
    exact hBaseIdsOK _ hmem
  have hmain := write_hints_ext_loop0_spec wi si abs hs P hsort input (alloc.sync.Arc.deref baseImg)
    nodeCount nameCount totalKeys oldNodes oldNames oldDir oldHints (derefBack s2)
    flat.PACKED_NODES flat.NAMES flat.HINT_TABLE flat.HINTS
    holdDirMono holdHintsP hnew1Len (fun e he => .inr (hnew1OK e he))
    totalKeys.val { start := 0#u32, «end» := totalKeys } x0 x1 0#u32 0#usize
    (Nat.zero_le _) rfl (Nat.zero_le _) hcall
  intro d0 c0 hx0
  obtain ⟨d1, c1, hintWs, tableWs, hx1, hd01, hother, hsecH, hsecT, heven, hlenT, h0T, hendT, hmonoT, hPH⟩ :=
    hmain d0 c0 hx0
  refine ⟨d1, c1, hintWs, tableWs, hx1, hd01, hother, hsecH, hsecT, heven, hlenT,
    fun b dir V hcntP hcntN hcntH hcntHT huH huHT hterms hkeysSize =>
      extendedHintReadback hok hb hncVal hnmVal hBaseNodesSize hBaseKeysSize htotVal hlenT h0T hendT hmonoT hPH
        b dir V hcntP hcntN hcntH hcntHT huH huHT hterms hkeysSize⟩

end hints_extending

end HintsExtendingProof

theorem writeHintsExtendingSpec : WriteHintsExtendingSpec :=
  HintsExtendingProof.writeHintsExtendingSpec


/-! ### 5. Proved `writePackedNodesExtendingSpec` and writer branch assemblies -/

namespace PackedNodesExtProof

open PackedNodesFreshProof

section packed_nodes_ext

/-! ### Extending branch helpers -/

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

private theorem unfolds_eq_rawToTree {s : scope_backend.Storage} {nodes : Array (NodeView Nat)}
    (hpref : ∀ i (hi : i < nodes.size), (termCell s i).bind nodeView = some (nodes[i]'hi)) :
    ∀ {i t}, Unfolds nodes i t → ∀ {e : U32} {raw : RawTerm}, e.val = i →
      RawTermDenotes (termCell s) e raw → t = rawToTree raw := by
  have hat : ∀ {i : Nat} {nv : NodeView Nat} {e : U32},
      nodes[i]? = some nv → e.val = i → (termCell s e.val).bind nodeView = some nv := by
    intro i nv e h he
    obtain ⟨hi, hni⟩ := Array.getElem?_eq_some_iff.mp h
    rw [he, hpref i hi, hni]
  intro i t hu
  induction hu with
  | bound h =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | bound hc =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.bound.injEq] at hnv
      rw [hnv]; rfl
    | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | free h =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | free hc =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.free.injEq] at hnv
      dsimp only [rawToTree]; rw [hnv]
    | bound hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | sort h =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | sort hc =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.sort.injEq] at hnv
      dsimp only [rawToTree]; rw [hnv]
    | bound hc | free hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | const h =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | const hc =>
      rename_i nm us
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.const.injEq] at hnv
      obtain ⟨rfl, rfl⟩ := hnv
      simp only [rawToTree, universeArgs, UniverseArgs.toList]
      cases us <;> rfl
    | bound hc | free hc | sort hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | app h _ _ ihf iha =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | app hc hdf hda =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.app.injEq] at hnv
      obtain ⟨hf, ha⟩ := hnv
      rw [ihf hf hdf, iha ha hda]; rfl
    | bound hc | free hc | sort hc | const hc | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | lam h _ _ ihd ihb =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | lam hc hdt hdb =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.lam.injEq] at hnv
      obtain ⟨ht, hb⟩ := hnv
      rw [ihd ht hdt, ihb hb hdb]; rfl
    | bound hc | free hc | sort hc | const hc | app hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | pi h _ _ ihd ihb =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | pi hc hdt hdb =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.pi.injEq] at hnv
      obtain ⟨ht, hb⟩ := hnv
      rw [ihd ht hdt, ihb hb hdb]; rfl
    | bound hc | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | letE h _ _ _ iht ihv ihb =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | letE hc hdt hdv hdb =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.letE.injEq] at hnv
      obtain ⟨ht, hv, hb⟩ := hnv
      rw [iht ht hdt, ihv hv hdv, ihb hb hdb]; rfl
    | bound hc | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | proj hc _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | proj h _ ihs =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | proj hc hds =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.proj.injEq] at hnv
      obtain ⟨rfl, rfl, hs⟩ := hnv
      rw [ihs hs hds]; rfl
    | bound hc | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | natLit hc | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | natLit h =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | natLit hc =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.natLit.injEq] at hnv
      rw [hnv]; rfl
    | bound hc | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | strLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv
  | strLit h =>
    intro e raw he hden
    have hnv := hat h he
    cases hden with
    | strLit hc =>
      rw [hc] at hnv; simp only [Option.bind_some, nodeView, Option.some.injEq, NodeView.strLit.injEq] at hnv
      rw [hnv]; rfl
    | bound hc | free hc | sort hc | const hc | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | proj hc _ | natLit hc =>
      rw [hc] at hnv; simp [nodeView] at hnv

private theorem base_u32s_len_width8 {all : Slice U8} {d : Directory} {img : alloc.sync.Arc flat.Image}
    (hl : Loaded all d img) {sec : Usize} (h1 : 1 ≤ sec.val) (h20 : sec.val ≤ 20)
    (hw8 : widths.getD (sec.val - 1) 0 = 8) {ws : Slice U32}
    (hws : flat.Image.u32s (alloc.sync.Arc.deref img) sec = Result.ok ws) :
    ws.val.length = 2 * d.countOf sec.val := by
  obtain ⟨mapped, f, hobs, hd, himg⟩ := hl
  have hderef : alloc.sync.Arc.deref img = img := rfl
  rw [hderef] at hws
  have hal : (d.hi sec.val - d.lo sec.val) % 4 = 0 := section_aligned d sec.val (by omega)
  obtain ⟨ws', hws', hlen', _⟩ := spec_eq_ok (u32s_spec mapped all hobs hd himg sec h1 h20 hal)
  have heq : ws' = ws := Result.ok_injective (hws'.symm.trans hws)
  subst heq
  have hdiff : d.hi sec.val - d.lo sec.val = d.countOf sec.val * 8 := by
    simp only [Directory.hi, Directory.lo, Directory.rangeOf, Nat.add_sub_cancel_left, hw8]
  rw [hlen', hdiff]; omega

private theorem list_range_succ_map (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [List.range_succ, ih]
    conv => rhs; rw [List.range_succ, List.map_append]
    simp

private theorem chunks2 (n : Nat) : ∀ (xs : List U32), xs.length = 2 * n →
    (List.toChunksExact 2 (by decide) xs).1 = (List.range n).map fun k => xs.slice (2 * k) (2 * k + 2) := by
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [List.toChunksExact]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs hlen
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.length_cons] at hlen
      have hrestLen : rest.length = 2 * n := by omega
      have hnotLt : ¬ (a :: b :: rest).length < 2 := by simp
      conv => lhs; unfold List.toChunksExact
      rw [dite_eq_right hnotLt]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [ih rest hrestLen, list_range_succ_map]
      simp only [List.map_cons, Nat.mul_zero, Nat.zero_add, List.slice, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, Nat.mul_add]
      rw [Nat.mul_one, show 2 * k + 2 - 2 * k = 2 by omega,
          show 2 * k + 2 + 2 - (2 * k + 2) = 2 by omega,
          Nat.add_comm (2 * k) 2, ← List.drop_drop,
          List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]

private theorem chunks_exact2 (sw : Slice U32) (n : Nat) (hlen : sw.val.length = 2 * n) :
    ∃ cs rem, core.slice.Slice.chunks_exact sw 2#usize = Result.ok { chunks := cs, remainder := rem } ∧
      cs.map (·.val) = (List.range n).map (fun k => sw.val.slice (2 * k) (2 * k + 2)) := by
  unfold core.slice.Slice.chunks_exact
  have h2gt : 0 < (2#usize : Usize).val := by scalar_tac
  rw [dite_eq_left h2gt]
  refine ⟨_, _, rfl, ?_⟩
  have key : ∀ (L : List (List U32)) (f : {x // x ∈ L} → Slice U32), (∀ x, (f x).val = x.1) →
      (L.attach.map f).map (·.val) = L := by
    intro L f hf
    rw [List.map_map]
    conv => rhs; rw [← List.attach_map_subtype_val L]
    congr 1; funext x; exact hf x
  rw [key _ _ (fun x => by obtain ⟨x, hx⟩ := x; exact Slice.from_val _ _)]
  have h2v : (2#usize : Usize).val = 2 := Usize.ofNatCore_val_eq _
  simp only [h2v]
  exact chunks2 n sw.val hlen

private theorem write_packed_nodes_loop0_spec {W : Type}
    (out : flat.writer.Writer W) (input : parse.Input) (img : alloc.sync.Arc flat.Image)
    (fb : alloc.vec.Vec U32) (s : Slice U32) (fi : flat.Image) (i1 i2 i3 : Usize) :
    ∀ (cs : List (Slice U32)) (rem : Slice U32) (fn0 fn1 : alloc.vec.Vec U32) (input1 : parse.Input),
      (∀ c ∈ cs, c.val.length = 2 ∧
        ∃ a b, c.val = [a, b] ∧ scope_backend.Storage.is_canonical_free input.t.scope a b = Result.ok true) →
      snapshot.encode.write_packed_nodes_loop0 { chunks := cs, remainder := rem } out input img fn0 fb s fi i1 i2 i3 =
        Result.ok (input1, fn1) →
      input1 = input ∧ fn1.val = fn0.val ++ cs.flatMap (·.val) := by
  intro cs
  induction cs with
  | nil =>
    intro rem fn0 fn1 input1 _ h
    rw [snapshot.encode.write_packed_nodes_loop0.eq_1] at h
    simp only [core.slice.iter.IteratorChunksExact.next, Std.bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, by simp⟩
  | cons c tl ih =>
    intro rem fn0 fn1 input1 hall h
    rw [snapshot.encode.write_packed_nodes_loop0.eq_1] at h
    simp only [core.slice.iter.IteratorChunksExact.next, Std.bind_ok] at h
    obtain ⟨hclen, a, b, hcVal, hcanon⟩ := hall c (List.mem_cons_self ..)
    obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
    obtain ⟨x1, hx1, h⟩ := bind_eq_ok h
    have h0v : (0#usize : Usize).val = 0 := Usize.ofNatCore_val_eq _
    have h1v : (1#usize : Usize).val = 1 := Usize.ofNatCore_val_eq _
    have hx0Eq : x0 = a := by
      unfold Slice.index_usize at hx0
      rw [Slice.getElem?_Usize_eq] at hx0
      simp only [h0v, hcVal, List.getElem?_cons_zero] at hx0
      exact (Result.ok_injective hx0).symm
    have hx1Eq : x1 = b := by
      unfold Slice.index_usize at hx1
      rw [Slice.getElem?_Usize_eq] at hx1
      simp only [h1v, hcVal, List.getElem?_cons_succ, List.getElem?_cons_zero] at hx1
      exact (Result.ok_injective hx1).symm
    subst hx0Eq; subst hx1Eq
    obtain ⟨bC, hbC, h⟩ := bind_eq_ok h
    rw [hcanon] at hbC; cases Result.ok_injective hbC
    simp only [↓reduceIte] at h
    obtain ⟨fnMid, hExt, h⟩ := bind_eq_ok h
    have hExtVal := vec_extend_from_slice_val (fun _ => rfl) hExt
    obtain ⟨rfl, hfn1⟩ := ih rem fnMid fn1 input1 (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')) h
    exact ⟨rfl, by rw [hfn1, hExtVal, List.flatMap_cons, List.append_assoc]⟩

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {v : β}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hka : (k == a) = true
    · rw [hka] at h
      have hkeq : k = a := beq_iff_eq.mp hka
      have hveq : b = v := Option.some.inj h
      subst hkeq; subst hveq; exact List.mem_cons_self ..
    · rw [Bool.eq_false_iff.mpr hka] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem nat_or_shift_eq_add_p (a b k : Nat) (ha : a < 2 ^ k) :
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

private theorem packedNode_metaWord_flags {p : scope_backend.PackedNode} {rw : Array U32 4#usize}
    (hrw : scope_backend.PackedNode.to_raw_words p = Result.ok rw) :
    (rw.val[3]'(by have h1 : rw.val.length = (4#usize : Usize).val := rw.property; have h4 : (4#usize : Usize).val = 4 := rfl; omega)).val / 256 % 256 = p.flags.val := by
  unfold scope_backend.PackedNode.to_raw_words at hrw
  obtain ⟨k8, hk8, hrw⟩ := bind_eq_ok hrw
  simp only [lift, Std.bind_ok] at hrw
  cases Result.ok_injective hrw
  simp only [Aeneas.Std.Array.make, Aeneas.Std.Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]
  have hklt : k8.val < 256 := by have := k8.hBounds; simpa [UScalarTy.numBits] using this
  have hflt : p.flags.val < 256 := by have := p.flags.hBounds; simpa [UScalarTy.numBits] using this
  have hrlt : p.rng.val < 65536 := by have := p.rng.hBounds; simpa [UScalarTy.numBits] using this
  have hcastk : (core.convert.num.FromU32U8.from k8).val = k8.val := by
    unfold core.convert.num.FromU32U8.from
    change (BitVec.setWidth 32 k8.bv).toNat = k8.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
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
    simpa [Nat.shiftLeft_eq] using nat_or_shift_eq_add_p k8.val p.flags.val 8 (by omega)
  have hor2 : ((core.convert.num.FromU32U8.from k8 ||| UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.flags) 8#i32) |||
      UScalar.wrapping_shl_IScalar (UScalar.cast UScalarTy.U32 p.rng) 16#i32).val =
      k8.val + p.flags.val * 256 + p.rng.val * 65536 := by
    rw [UScalar.val_or, hor1, hshr]
    simpa [Nat.shiftLeft_eq] using nat_or_shift_eq_add_p (k8.val + p.flags.val * 256) p.rng.val 16 (by omega)
  rw [hor2]; omega

private theorem decodePacked_fields {b : ByteArray} {d : Directory} {i : Nat} {pr : PackedRecord}
    {a b' u mw : Nat}
    (hrec : record b d PACKED_NODES 4 i = some [a, b', u, mw])
    (h : decodePacked b d i = some pr) :
    pr = ⟨a, b', u, mw % 256, mw / 256 % 256, mw / 65536⟩ := by
  unfold decodePacked at h
  rw [hrec] at h
  simp only [idx, List.getElem?_cons_zero, List.getElem?_cons_succ, opt_some_bind_p] at h
  have opt_bind_some : ∀ {α β : Type} {x : Option α} {f : α → Option β} {y : β},
      (x >>= f) = some y → ∃ a, x = some a ∧ f a = some y := by
    intro α β x f y hb
    cases x with
    | none => cases hb
    | some a => exact ⟨a, rfl, hb⟩
  have hstep4 : ∀ {k : Nat} (res : PackedRecord),
      (match k with
        | 7 | 8 => if b' ≥ d.countOf EXTRA then none else pure res
        | 3 => if b' = 0 ∨ b' / wideBit % 2 = 1 then pure res
            else do let len ← u32At b d LEVEL_ARGS (b' - 1); let _ ← u32Slice b d LEVEL_ARGS (b' - 1 + 1) len; pure res
        | 9 => if a ≥ d.countOf NATS then none else pure res
        | 10 => if a ≥ d.countOf STRS then none else pure res
        | _ => pure res) = some pr → pr = res := by
    intro k res h4
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
    · exact (Option.some.inj h4).symm
    · exact (Option.some.inj h4).symm
    · exact (Option.some.inj h4).symm
    · by_cases hc : b' = 0 ∨ b' / wideBit % 2 = 1
      · simp only [hc, ↓reduceIte] at h4; exact (Option.some.inj h4).symm
      · simp only [hc, ↓reduceIte] at h4
        obtain ⟨_, _, h4⟩ := opt_bind_some h4
        obtain ⟨_, _, h4⟩ := opt_bind_some h4
        exact (Option.some.inj h4).symm
    · exact (Option.some.inj h4).symm
    · exact (Option.some.inj h4).symm
    · exact (Option.some.inj h4).symm
    · by_cases hc : b' ≥ d.countOf EXTRA <;> simp only [hc, ↓reduceIte] at h4
      · cases h4
      · exact (Option.some.inj h4).symm
    · by_cases hc : b' ≥ d.countOf EXTRA <;> simp only [hc, ↓reduceIte] at h4
      · cases h4
      · exact (Option.some.inj h4).symm
    · by_cases hc : a ≥ d.countOf NATS <;> simp only [hc, ↓reduceIte] at h4
      · cases h4
      · exact (Option.some.inj h4).symm
    · by_cases hc : a ≥ d.countOf STRS <;> simp only [hc, ↓reduceIte] at h4
      · cases h4
      · exact (Option.some.inj h4).symm
    · exact (Option.some.inj h4).symm
  have hstep3 : ∀ (body : Option PackedRecord),
      (if mw / 65536 = u16Max then do
          let w ← u64At b d WIDE_MASKS (u % wideBit)
          if w < u16Max then do none; body else body
        else if u = uAll then body
        else if u / wideBit % 2 = 0 then body
        else do
          let mask ← u64At b d WIDE_MASKS (u % wideBit)
          if mask < 2 ^ 31 ∨ mask = 2 ^ 64 - 1 then do none; body
          else if mw / 65536 > 64 then do none; body else body) = some pr → body = some pr := by
    intro body h3
    by_cases hc1 : mw / 65536 = u16Max <;> simp only [hc1, ↓reduceIte] at h3
    · obtain ⟨w, _, h3⟩ := opt_bind_some h3
      by_cases hc2 : w < u16Max <;> simp only [hc2, ↓reduceIte] at h3
      · cases h3
      · exact h3
    · by_cases hc2 : u = uAll <;> simp only [hc2, ↓reduceIte] at h3
      · exact h3
      · by_cases hc3 : u / wideBit % 2 = 0 <;> simp only [hc3, ↓reduceIte] at h3
        · exact h3
        · obtain ⟨mask, _, h3⟩ := opt_bind_some h3
          by_cases hc4 : mask < 2 ^ 31 ∨ mask = 2 ^ 64 - 1 <;> simp only [hc4, ↓reduceIte] at h3
          · cases h3
          · by_cases hc5 : mw / 65536 > 64 <;> simp only [hc5, ↓reduceIte] at h3
            · cases h3
            · exact h3
  have hstep2 : ∀ (k : Nat) (body : Option PackedRecord),
      (match k with
        | 0 | 1 | 2 | 9 | 10 => if b' ≠ 0 then do none; body else body
        | _ => body) = some pr → body = some pr := by
    intro k body h2
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
    · by_cases hc : b' ≠ 0 <;> simp [hc] at h2; exact h2
    · by_cases hc : b' ≠ 0 <;> simp [hc] at h2; exact h2
    · by_cases hc : b' ≠ 0 <;> simp [hc] at h2; exact h2
    · exact h2
    · exact h2
    · exact h2
    · exact h2
    · exact h2
    · exact h2
    · by_cases hc : b' ≠ 0 <;> simp [hc] at h2; exact h2
    · by_cases hc : b' ≠ 0 <;> simp [hc] at h2; exact h2
    · exact h2
  by_cases h1 : mw % 256 > 10
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : mw / 65536 = u16Max ∧ (u / wideBit % 2 = 0 ∨ u = uAll)
    · simp [h2] at h
    · simp only [h2, ↓reduceIte] at h
      exact hstep4 _ (hstep3 _ (hstep2 _ _ h))

private theorem pairedWords_append {prefixWords suffixWords words : List U32}
    {prefixPairs suffixPairs : List (Nat × Nat)}
    (wordsEq : words = prefixWords ++ suffixWords)
    (prefixLen : prefixWords.length = 2 * prefixPairs.length)
    (suffixLen : suffixWords.length = 2 * suffixPairs.length)
    (prefixAt : ∀ j (within : j < prefixPairs.length)
      (lo : 2 * j < prefixWords.length) (hi : 2 * j + 1 < prefixWords.length),
        prefixPairs[j]'within = ((prefixWords[2 * j]'lo).val, (prefixWords[2 * j + 1]'hi).val))
    (suffixAt : ∀ j (within : j < suffixPairs.length)
      (lo : 2 * j < suffixWords.length) (hi : 2 * j + 1 < suffixWords.length),
        suffixPairs[j]'within = ((suffixWords[2 * j]'lo).val, (suffixWords[2 * j + 1]'hi).val))
    (j : Nat) (within : j < (prefixPairs ++ suffixPairs).length)
    (lo : 2 * j < words.length) (hi : 2 * j + 1 < words.length) :
    (prefixPairs ++ suffixPairs)[j]'within = ((words[2 * j]'lo).val, (words[2 * j + 1]'hi).val) := by
  subst words
  by_cases inPrefix : j < prefixPairs.length
  · rw [List.getElem_append_left inPrefix,
      List.getElem_append_left (by omega : 2 * j < prefixWords.length),
      List.getElem_append_left (by omega : 2 * j + 1 < prefixWords.length)]
    exact prefixAt j inPrefix (by omega) (by omega)
  · have afterPrefix := Nat.le_of_not_lt inPrefix
    rw [List.getElem_append_right afterPrefix, List.getElem_append_right (by omega),
      List.getElem_append_right (by omega)]
    have first : 2 * j - prefixWords.length = 2 * (j - prefixPairs.length) := by omega
    have second : 2 * j + 1 - prefixWords.length = 2 * (j - prefixPairs.length) + 1 := by omega
    have withinSuffix : j - prefixPairs.length < suffixPairs.length := by
      simp only [List.length_append] at within
      omega
    simpa only [first, second] using suffixAt (j - prefixPairs.length) withinSuffix (by omega) (by omega)

private theorem baseSaturatedFreeBound {input : parse.Input} {baseImg : alloc.sync.Arc flat.Image}
    (hok : WriterStoreOK input) (hb : ExtendingBaseWitness input baseImg)
    {baseFbPairs : List (Nat × Nat)}
    (hbaseFb : freeBoundPairs (bytesOf hb.all) hb.baseDir = some baseFbPairs)
    (hnodesSize : hb.baseV.nodes.size = hb.baseDir.countOf PACKED_NODES)
    (hmetaAt : ∀ i, i < hb.baseDir.countOf PACKED_NODES →
      ∃ m, decodeMeta (bytesOf hb.all) hb.baseDir i = some m ∧ hb.baseV.metadata[i]? = some m)
    (i : Nat) (hiPack : i < hb.baseDir.countOf PACKED_NODES)
    (p : scope_backend.PackedNode) (e f : U32)
    (he : e.val = i) (hp : arenaCell input.t.scope.packed i = some p)
    (hsat : ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT)
    (hf : scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f)) :
    (i, f.val) ∈ baseFbPairs := by
  have hiArena : e.val < arenaLen input.t.scope.packed := by have := hb.packedLe; omega
  obtain ⟨p', raw, hp', hden, _, _, hsatDec⟩ := hok.termDecodes e hiArena
  rw [he, hp] at hp'; cases Option.some.inj hp'
  obtain ⟨f0, hf0, _, hfRaw⟩ := hsatDec hsat
  have hfEq : f0 = f := Option.some.inj (Result.ok_injective (hf0.symm.trans hf))
  subst hfEq
  obtain ⟨t, m, hunf, hmetaM, hmspec⟩ := hb.derived.2.1.2.2 i (by omega)
  have htEq : t = rawToTree raw := unfolds_eq_rawToTree hb.prefixNodes hunf he hden
  have hmFree : m.free = f0.val := by rw [hmspec.1, htEq, rawToTree_freeBound, hfRaw]
  obtain ⟨m', hdecM, hmetaM'⟩ := hmetaAt i hiPack
  rw [hmetaM'] at hmetaM; cases Option.some.inj hmetaM
  -- Unfold decodeMeta at i using hb.prefixPacked
  have hrawW : ∃ rw, scope_backend.PackedNode.to_raw_words p = Result.ok rw := by
    unfold scope_backend.PackedNode.to_raw_words
    cases p.kind <;> simp [scope_backend.PackedKind.to_u8, lift, Std.bind_ok]
  obtain ⟨rw, hrw⟩ := hrawW
  have hrec := hb.prefixPacked i hiPack p rw hp hrw
  unfold decodeMeta at hdecM
  obtain ⟨pr, hdecP, hdecM⟩ := Option.bind_eq_some_iff.mp hdecM
  have hprFlags : pr.flags = p.flags.val := by
    have hwordsN4 : ∀ (l : List U32) (hl : l.length = 4),
        wordsN l = [(l[0]'(by omega)).val, (l[1]'(by omega)).val,
          (l[2]'(by omega)).val, (l[3]'(by omega)).val] := by
      intro l hl
      rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hl
      rfl
    have hlist4 := hwordsN4 rw.val rw.property
    rw [hlist4] at hrec
    have hpr := decodePacked_fields hrec hdecP
    rw [hpr]
    exact packedNode_metaWord_flags hrw
  have hfreeSatEq : pr.flags / 2 = freeSat := by
    rw [hprFlags]
    have h1 := inlineFree_val p
    have h2 := inlineFree_le_sat p
    rw [Layered.Terms.free_sat_val] at hsat h2
    have : (127#u8 : U8).val = 127 := U8.ofNatCore_val_eq _
    have hge : ¬ (Layered.Terms.inlineFree p).val < (127#u8 : U8).val := hsat
    unfold freeSat; omega
  have hnotLt : ¬ pr.flags / 2 < freeSat := by omega
  simp only [hnotLt, ↓reduceIte, hbaseFb, opt_some_bind_p] at hdecM
  obtain ⟨fbVal, hlk, hdecM⟩ := Option.bind_eq_some_iff.mp hdecM
  have hmFb : m.free = fbVal := by
    clear * - hdecM
    split at hdecM
    · obtain ⟨_, _, hdecM⟩ := Option.bind_eq_some_iff.mp hdecM; cases Option.some.inj hdecM; rfl
    · split at hdecM
      · cases Option.some.inj hdecM; rfl
      · split at hdecM
        · cases Option.some.inj hdecM; rfl
        · obtain ⟨_, _, hdecM⟩ := Option.bind_eq_some_iff.mp hdecM; cases Option.some.inj hdecM; rfl
  rw [← hmFree, hmFb]
  exact mem_of_lookup_eq_some hlk

theorem writePackedNodesExtendingSpec : WritePackedNodesExtendingSpec := by
  intro W wi si abs input baseImg x0 x1 fnames fbounds hs hok ⟨hb⟩ hcall d0 c0 hx0
  unfold snapshot.encode.write_packed_nodes at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  simp only [lift, Std.bind_ok] at hs0
  obtain ⟨sbP, hsbP, hs0⟩ := bind_eq_ok hs0
  obtain ⟨⟨r0, xmid⟩, hput, hs0⟩ := bind_eq_ok hs0
  cases r0 with
  | Err _ =>
    cases Result.ok_injective hs0
    obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall); cases hOk
  | Ok _ =>
    obtain ⟨s2, hs2, hs0⟩ := bind_eq_ok hs0
    obtain ⟨iter0, hiter0, hs0⟩ := bind_eq_ok hs0
    obtain ⟨⟨input1, fnMid⟩, hloop0, hs0⟩ := bind_eq_ok hs0
    obtain ⟨s3, hs3, hs0⟩ := bind_eq_ok hs0
    obtain ⟨fbMid, hfbExt, hs0⟩ := bind_eq_ok hs0
    obtain ⟨rn, hrn, hs0⟩ := bind_eq_ok hs0
    cases Result.ok_injective hs0
    dsimp only at hcall
    -- Extract base directory facts from hb.decoded and hb.derived
    obtain ⟨_, _, _, hldBase, _⟩ := hb.loaded
    have hdec := hb.decoded
    unfold decodeProjection at hdec
    obtain ⟨d', hdOpt, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    have hld' : loadDirectory hb.baseFmt (bytesOf hb.all) = .ok d' := by
      match h1 : loadDirectory hb.baseFmt (bytesOf hb.all) with
      | .error _ => simp [h1, Except.toOption] at hdOpt
      | .ok d0 => simp [h1, Except.toOption] at hdOpt; subst hdOpt; rfl
    have hdEq : d' = hb.baseDir := loadDirectory_det hld' hldBase
    subst hdEq
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨baseFbPairs, hbaseFb, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    have hbaseFbOK : freeBoundsOK (hb.baseDir.countOf PACKED_NODES) baseFbPairs = true := by
      cases hokFb : freeBoundsOK (hb.baseDir.countOf PACKED_NODES) baseFbPairs
      · simp [hokFb] at hdec
      · rfl
    simp only [hbaseFbOK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
    obtain ⟨nodesDec, hnodesDec, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨metaDec, hmetaDec, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
    have hbaseVFields : nodesDec = hb.baseV.nodes ∧ metaDec = hb.baseV.metadata := by
      split at hdec
      · obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hdec
        have hEq := Option.some.inj hdec
        exact ⟨congrArg (·.nodes) hEq, congrArg (·.metadata) hEq⟩
      · split at hdec
        · have hEq := Option.some.inj hdec
          exact ⟨congrArg (·.nodes) hEq, congrArg (·.metadata) hEq⟩
        · cases hdec
    obtain ⟨hbaseVNodes, hbaseVMeta⟩ := hbaseVFields
    subst hbaseVNodes; subst hbaseVMeta
    have hnodesSize : hb.baseV.nodes.size = hb.baseDir.countOf PACKED_NODES := by
      unfold decodeAll at hnodesDec
      obtain ⟨ns, hns, hto⟩ := Option.map_eq_some_iff.mp hnodesDec
      rw [← hto]; simp [list_mapM_length hns]
    have hmetaAt : ∀ i (hi : i < hb.baseDir.countOf PACKED_NODES),
        ∃ m, decodeMeta (bytesOf hb.all) hb.baseDir i = some m ∧ hb.baseV.metadata[i]? = some m := by
      intro i hi
      unfold decodeAll at hmetaDec
      obtain ⟨ms, hms, hto⟩ := Option.map_eq_some_iff.mp hmetaDec
      have hmsLen : ms.length = hb.baseDir.countOf PACKED_NODES := by
        rw [list_mapM_length hms, List.length_range]
      have hget := list_mapM_getElem hms (i := i) (by rw [List.length_range]; exact hi) (by omega)
      simp only [List.getElem_range] at hget
      refine ⟨ms[i]'(by omega), hget, ?_⟩
      rw [← hto, List.getElem?_toArray, List.getElem?_eq_getElem (by omega)]
    -- Extract FREE_NAMES integrity from hb.derived.1
    obtain ⟨dI, hldI, _, _, _, _, _, _, _, _, _, baseFnPairs, hbaseFn, hbaseFnPerm⟩ := hb.derived.1
    have hdIEq : dI = hb.baseDir := loadDirectory_det hldI hldBase
    subst hdIEq
    -- Read rn = baseDir.countOf PACKED_NODES
    have hrnVal : rn.val = hb.baseDir.countOf PACKED_NODES := by
      obtain ⟨rn', hrn', hval⟩ := (base_image_reads hb.loaded (by rw [PackedNodesFreshProof.sec_PACKED_NODES_val]; decide) (by rw [PackedNodesFreshProof.sec_PACKED_NODES_val]; decide)).2.1
      rw [Result.ok_injective (hrn'.symm.trans hrn)] at hval
      rw [PackedNodesFreshProof.sec_PACKED_NODES_val] at hval; exact hval
    -- Read s2 (FREE_NAMES) and relate to baseFnPairs
    have hs2Len : s2.val.length = 2 * hb.baseDir.countOf FREE_NAMES := by
      have := base_u32s_len_width8 hb.loaded (sec := flat.FREE_NAMES)
        (by rw [PackedNodesFreshProof.sec_FREE_NAMES_val]; decide) (by rw [PackedNodesFreshProof.sec_FREE_NAMES_val]; decide)
        (by rw [PackedNodesFreshProof.sec_FREE_NAMES_val]; decide) hs2
      rwa [PackedNodesFreshProof.sec_FREE_NAMES_val] at this
    have hs2At : ∀ j (hj : j < s2.val.length),
        u32At (bytesOf hb.all) hb.baseDir FREE_NAMES j = some (s2.val[j]'hj).val := by
      intro j hj
      have := (base_image_reads hb.loaded (sec := flat.FREE_NAMES)
        (by rw [PackedNodesFreshProof.sec_FREE_NAMES_val]; decide) (by rw [PackedNodesFreshProof.sec_FREE_NAMES_val]; decide)).2.2.2.1 s2 hs2 j hj
      rwa [PackedNodesFreshProof.sec_FREE_NAMES_val] at this
    have hbaseFnLen : baseFnPairs.length = hb.baseDir.countOf FREE_NAMES := by
      unfold freeNamePairs at hbaseFn
      rw [list_mapM_length hbaseFn, List.length_range]
    have hbaseFnAt : ∀ k (hk : k < hb.baseDir.countOf FREE_NAMES)
        (h0 : 2 * k < s2.val.length) (h1 : 2 * k + 1 < s2.val.length),
        baseFnPairs[k]'(by omega) = ((s2.val[2 * k]'h0).val, (s2.val[2 * k + 1]'h1).val) := by
      intro k hk h0 h1
      unfold freeNamePairs at hbaseFn
      have hget := list_mapM_getElem hbaseFn (i := k) (by rw [List.length_range]; exact hk) (by omega)
      simp only [List.getElem_range] at hget
      rw [hs2At (2 * k) h0, hs2At (2 * k + 1) h1] at hget
      exact (Option.some.inj hget).symm
    -- Relate freeSpec hb.baseV.nodes to termCell on [0, rn.val)
    have hfreeSpecEq : freeSpec hb.baseV.nodes =
        (List.range rn.val).filterMap fun i =>
          match termCell input.t.scope i with
          | some (.Free v) => some (v.val, i)
          | _ => none := by
      unfold freeSpec
      rw [hnodesSize, ← hrnVal]
      apply List.filterMap_congr
      intro i hi
      have hiLt : i < hb.baseV.nodes.size := by have := List.mem_range.mp hi; omega
      rw [Array.getElem?_eq_getElem hiLt]
      have hpref := hb.prefixNodes i hiLt
      cases hnd : termCell input.t.scope i with
      | none => rw [hnd] at hpref; simp at hpref
      | some nd =>
        rw [hnd] at hpref; simp only [Option.bind_some] at hpref
        cases nd with
        | Free v =>
          simp only [nodeView, Option.some.injEq] at hpref
          rw [← hpref]
        | Bound _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
          simp only [nodeView, Option.some.injEq] at hpref
          rw [← hpref]
    -- Show chunks_exact2 and write_packed_nodes_loop0 keep all pairs of s2
    obtain ⟨cs, rem, hcsEq, hcsMap⟩ := chunks_exact2 s2 (hb.baseDir.countOf FREE_NAMES) hs2Len
    rw [hcsEq] at hiter0; cases Result.ok_injective hiter0
    have hcsAll : ∀ c ∈ cs, c.val.length = 2 ∧
        ∃ a b, c.val = [a, b] ∧ scope_backend.Storage.is_canonical_free input.t.scope a b = Result.ok true := by
      intro c hc
      have hmem : c.val ∈ cs.map (·.val) := List.mem_map_of_mem hc
      rw [hcsMap] at hmem
      obtain ⟨k, hkR, hcv⟩ := List.mem_map.mp hmem
      have hk : k < hb.baseDir.countOf FREE_NAMES := List.mem_range.mp hkR
      have h0 : 2 * k < s2.val.length := by omega
      have h1 : 2 * k + 1 < s2.val.length := by omega
      have hsliceEq : s2.val.slice (2 * k) (2 * k + 2) = [s2.val[2 * k]'h0, s2.val[2 * k + 1]'h1] := by
        simp only [List.slice, show 2 * k + 2 - 2 * k = 2 by omega]
        rw [← List.cons_getElem_drop_succ (h := h0), List.take_succ_cons,
            ← List.cons_getElem_drop_succ (h := h1), List.take_succ_cons, List.take_zero]
      have hcVal : c.val = [s2.val[2 * k]'h0, s2.val[2 * k + 1]'h1] := by rw [← hcv, hsliceEq]
      refine ⟨by rw [hcVal]; rfl, s2.val[2 * k]'h0, s2.val[2 * k + 1]'h1, hcVal, ?_⟩
      have hpairMem : ((s2.val[2 * k]'h0).val, (s2.val[2 * k + 1]'h1).val) ∈ baseFnPairs := by
        rw [← hbaseFnAt k hk h0 h1]; exact List.getElem_mem (by omega)
      have hspecMem := hbaseFnPerm.subset hpairMem
      rw [hfreeSpecEq] at hspecMem
      obtain ⟨idx, hidxR, hfm⟩ := List.mem_filterMap.mp hspecMem
      have hidxLt : idx < arenaLen input.t.scope.packed := by
        have := List.mem_range.mp hidxR; have := hb.packedLe; omega
      cases htc : termCell input.t.scope idx with
      | none => rw [htc] at hfm; simp at hfm
      | some nd =>
        rw [htc] at hfm
        cases nd with
        | Free v =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          obtain ⟨hvEq, hidxEq⟩ := hfm
          have hvU32 : v = s2.val[2 * k]'h0 := UScalar.eq_of_val_eq hvEq
          subst hvU32
          rw [hidxEq] at htc
          exact (hok.freeCanon (s2.val[2 * k + 1]'h1) (s2.val[2 * k]'h0) (by rw [← hidxEq]; exact hidxLt)).1 htc
        | Bound _ | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
          simp at hfm
    obtain ⟨hinput1, hfnMidEq⟩ := write_packed_nodes_loop0_spec xmid input baseImg (alloc.vec.Vec.new U32) s2
      (alloc.sync.Arc.deref baseImg) flat.PACKED_NODES flat.PACKED_NODES flat.FREE_NAMES cs rem
      (alloc.vec.Vec.new U32) fnMid input1 hcsAll hloop0
    rw [hinput1] at hcall
    have hflatS2 : cs.flatMap (·.val) = s2.val := by
      have hflatMap : ∀ (l : List (Slice U32)), l.flatMap (·.val) = (l.map (·.val)).flatten := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => simp [List.flatMap_cons, List.flatten_cons, ih]
      rw [hflatMap cs, hcsMap]
      have hrec : ∀ m (hm : 2 * m ≤ s2.val.length),
          ((List.range m).map fun k => s2.val.slice (2 * k) (2 * k + 2)).flatten = s2.val.take (2 * m) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega)]
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
          have h0 : 2 * m < s2.val.length := by omega
          have h1 : 2 * m + 1 < s2.val.length := by omega
          have hslice : s2.val.slice (2 * m) (2 * m + 2) = [s2.val[2 * m]'h0, s2.val[2 * m + 1]'h1] := by
            simp only [List.slice, show 2 * m + 2 - 2 * m = 2 by omega]
            rw [← List.cons_getElem_drop_succ (h := h0), List.take_succ_cons,
                ← List.cons_getElem_drop_succ (h := h1), List.take_succ_cons, List.take_zero]
          rw [hslice, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.take_succ_eq_append_getElem h1,
              List.take_succ_eq_append_getElem h0, List.append_assoc]; rfl
      rw [hrec (hb.baseDir.countOf FREE_NAMES) (by omega), ← hs2Len, List.take_length]
    have hfnNil : (alloc.vec.Vec.new U32).val = [] := rfl
    rw [hfnNil, List.nil_append, hflatS2] at hfnMidEq
    -- Read s3 (FREE_BOUNDS) and relate to baseFbPairs
    have hfbMidEq : fbMid.val = s3.val := by
      have := vec_extend_from_slice_val (fun _ => rfl) hfbExt
      rwa [hfnNil, List.nil_append] at this
    have hs3Len : s3.val.length = 2 * hb.baseDir.countOf FREE_BOUNDS := by
      have := base_u32s_len_width8 hb.loaded (sec := flat.FREE_BOUNDS)
        (by rw [PackedNodesFreshProof.sec_FREE_BOUNDS_val]; decide) (by rw [PackedNodesFreshProof.sec_FREE_BOUNDS_val]; decide)
        (by rw [PackedNodesFreshProof.sec_FREE_BOUNDS_val]; decide) hs3
      rwa [PackedNodesFreshProof.sec_FREE_BOUNDS_val] at this
    have hs3At : ∀ j (hj : j < s3.val.length),
        u32At (bytesOf hb.all) hb.baseDir FREE_BOUNDS j = some (s3.val[j]'hj).val := by
      intro j hj
      have := (base_image_reads hb.loaded (sec := flat.FREE_BOUNDS)
        (by rw [PackedNodesFreshProof.sec_FREE_BOUNDS_val]; decide) (by rw [PackedNodesFreshProof.sec_FREE_BOUNDS_val]; decide)).2.2.2.1 s3 hs3 j hj
      rwa [PackedNodesFreshProof.sec_FREE_BOUNDS_val] at this
    have hbaseFbLen : baseFbPairs.length = hb.baseDir.countOf FREE_BOUNDS := by
      unfold freeBoundPairs at hbaseFb
      rw [list_mapM_length hbaseFb, List.length_range]
    have hbaseFbAt : ∀ k (hk : k < hb.baseDir.countOf FREE_BOUNDS)
        (h0 : 2 * k < s3.val.length) (h1 : 2 * k + 1 < s3.val.length),
        baseFbPairs[k]'(by omega) = ((s3.val[2 * k]'h0).val, (s3.val[2 * k + 1]'h1).val) := by
      intro k hk h0 h1
      unfold freeBoundPairs at hbaseFb
      have hget := list_mapM_getElem hbaseFb (i := k) (by rw [List.length_range]; exact hk) (by omega)
      simp only [List.getElem_range] at hget
      rw [hs3At (2 * k) h0, hs3At (2 * k + 1) h1] at hget
      exact (Option.some.inj hget).symm
    -- Now step through the tail of write_packed_nodes (loop1)
    obtain ⟨sc, hsc, hcall⟩ := bind_eq_ok hcall
    change term.Terms.Insts.CoreOpsDerefDerefStorage.deref input.t = Result.ok sc at hsc
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsc; cases Result.ok_injective hsc
    obtain ⟨n, hn, hcall⟩ := bind_eq_ok hcall
    have hnVal : n.val = arenaLen input.t.scope.packed := by
      unfold scope_backend.Storage.node_len at hn
      exact arena_len_of_bounded hok.termStoreWF.packed.bounded hn
    have hrnLe : rn.val ≤ n.val := by rw [hrnVal, hnVal]; exact hb.packedLe
    obtain ⟨sLoop, hloop1, hcall⟩ := bind_eq_ok hcall
    have hspec := write_packed_nodes_loop1_spec wi si abs input hs hok
      { start := rn, «end» := n } xmid fnMid fbMid sLoop hnVal hrnLe hloop1
    cases sLoop with
    | inr p =>
      obtain ⟨hOk, -⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact absurd hOk (hspec (fnames, fbounds))
    | inl t =>
      rcases t with ⟨x2, fn1, fb1⟩
      obtain ⟨hOk, hxEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hOk)
      subst hxEq
      obtain ⟨⟨fnSuf, hfn1Eq, hfnSufLen, hfnSufAt⟩,
        ⟨fbSuf, fbPairsSuf, hfb1Eq, hfbSufLen, hfbSufAt, hfbSufOK, hfbSufGe, hfbSufCov⟩, hwr⟩ := hspec
      have hfnSufLen : fnSuf.length = 2 * ((List.range' rn.val (n.val - rn.val)).filterMap fun i =>
          match termCell input.t.scope i with
          | some (.Free v) => some (v.val, i)
          | _ => none).length := hfnSufLen
      obtain ⟨dmid, cmid, hxmid, hdm0, -, hsec0⟩ := put_view hs hx0 hput
      obtain ⟨d1, c1, ws, hx1, hdm1, hother1, hsec1, hwsLen, hwsAt⟩ := hwr dmid cmid hxmid
      have hbaseFbCov : ∀ i (hi : i < rn.val) (p : scope_backend.PackedNode) (e f : U32),
          e.val = i → arenaCell input.t.scope.packed i = some p →
          ¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
          scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) →
          (i, f.val) ∈ baseFbPairs :=
        fun i hi p e f he hp hsat hf =>
          baseSaturatedFreeBound hok hb hbaseFb hnodesSize hmetaAt i (hrnVal ▸ hi) p e f he hp hsat hf
      refine ⟨d1, c1, rn.val, ws, hx1,
        ⟨sbP, rn, hsbP, hrn, rfl, Nat.le_trans hdm0 hdm1,
          fun j hj => by rw [hother1 j (by rw [← PackedNodesFreshProof.sec_PACKED_NODES_val]; exact hj), hsec0 j, ite_eq_right hj],
          by rw [PackedNodesFreshProof.sec_PACKED_NODES_val, hsec1, ← PackedNodesFreshProof.sec_PACKED_NODES_val, hsec0, ite_eq_left rfl]⟩,
        by rw [← hnVal]; exact hrnLe,
        by dsimp only at hwsLen; rw [hwsLen, hnVal],
        fun i p hge hi hc => hwsAt i p hge (hnVal ▸ hi) hc,
        ⟨baseFnPairs ++ ((List.range' rn.val (n.val - rn.val)).filterMap fun i =>
            match termCell input.t.scope i with
            | some (.Free v) => some (v.val, i)
            | _ => none),
          by rw [hfn1Eq, hfnMidEq, List.length_append, List.length_append, hs2Len, ← hbaseFnLen, hfnSufLen]; omega,
          fun k hk h0 h1 => ?_,
          ?_⟩,
        ⟨baseFbPairs ++ fbPairsSuf,
          by rw [hfb1Eq, hfbMidEq, List.length_append, List.length_append, hs3Len, ← hbaseFbLen, hfbSufLen]; omega,
          fun k hk h0 h1 => ?_,
          freeBoundsOK_go_append (hb.baseDir.countOf PACKED_NODES) (arenaLen input.t.scope.packed) hb.packedLe
            baseFbPairs fbPairsSuf none (fun _ h => by cases h) hbaseFbOK hfbSufOK
            (fun q hq => by have := hfbSufGe q hq; dsimp only at this; omega),
          fun i hi p e f he hp hsat hf => ?_⟩⟩
      · have row := pairedWords_append (by rw [hfn1Eq, hfnMidEq])
          (hs2Len.trans (congrArg (2 * ·) hbaseFnLen.symm)) hfnSufLen
          (fun j within => hbaseFnAt j (hbaseFnLen ▸ within))
          (fun j within lo hi => (Prod.ext (hfnSufAt j within lo hi).1 (hfnSufAt j within lo hi).2).symm)
          k hk h0 h1
        exact ⟨congrArg Prod.fst row.symm, congrArg Prod.snd row.symm⟩
      · have hsplit := list_range_split rn.val (arenaLen input.t.scope.packed) (by omega)
        rw [hnVal, hsplit, List.filterMap_append]
        have hperm1 : baseFnPairs.Perm
            ((List.range rn.val).filterMap fun i =>
              match termCell input.t.scope i with
              | some (.Free v) => some (v.val, i)
              | _ => none) := hfreeSpecEq ▸ hbaseFnPerm
        exact hperm1.append (List.Perm.refl _)
      · have row := pairedWords_append (by rw [hfb1Eq, hfbMidEq])
          (hs3Len.trans (congrArg (2 * ·) hbaseFbLen.symm)) hfbSufLen
          (fun j within => hbaseFbAt j (hbaseFbLen ▸ within))
          (fun j within lo hi => (Prod.ext (hfbSufAt j within lo hi).1 (hfbSufAt j within lo hi).2).symm)
          k hk h0 h1
        exact ⟨congrArg Prod.fst row.symm, congrArg Prod.snd row.symm⟩
      · by_cases hi1 : i < rn.val
        · exact List.mem_append_left _ (hbaseFbCov i hi1 p e f he hp hsat hf)
        · exact List.mem_append_right _ (hfbSufCov i (by dsimp only; omega) (by dsimp only; omega) p e f he hp hsat hf)

end packed_nodes_ext

end PackedNodesExtProof

theorem writePackedNodesExtendingSpec : WritePackedNodesExtendingSpec :=
  PackedNodesExtProof.writePackedNodesExtendingSpec

/-- Complete extending-branch writer decoding theorem assembled from all 12 proved section specs. -/
theorem extendingWriterDecodes_proved : ExtendingWriterDecodes :=
  extending_writer_decodes_of_sections
    writePackedNodesExtendingSpec writeExtraExtendingSpec writeLevelArgsExtendingSpec
    writeWideMasksExtendingSpec writeNatsExtendingSpec writeStrsExtendingSpec
    packedDecodeRoundTripSpec writeLevelsExtendingSpec writeNamesExtendingSpec
    writeDeclsExtendingSpec storageTableSpec writeHintsExtendingSpec

private theorem nodup_length_le_of_subset {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hnd, hsub => by
    classical
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hle := nodup_length_le_of_subset hnd.2 (l₂ := l₂.erase a) (fun x hx => by
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    have her : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Complete `WriteBootstrapDecodes` pipeline theorem assembled from `encodeBootstrapHeadLayoutSpec`,
`streamBootstrapModules_spec`, `encode_bootstrap_registry_of_parts`, `freshWriterDecodes_proved`, and
`extendingWriterDecodes_proved`. -/
theorem writeBootstrapDecodes_proved : WriteBootstrapDecodes := by
  intro hk hb W r wi si abs input sections toolchain reg w0 w fp hs hfp hst hviews
    ⟨baseOpt, hcoh, hbase⟩ hreg henc hchk
  classical
  let P : U32 → Prop := fun k => ∃ d, lookupDeclInMap input.env.decls k = Result.ok (some d)
  let ds : List U32 :=
    (List.range (min (arenaLen input.env.names) (2 ^ 32))).filterMap fun n =>
      if h : n < 2 ^ 32 then
        let k : U32 := ⟨BitVec.ofNat 32 n⟩
        if P k then some k else none
      else none
  have hdsNodup : ds.Nodup := by
    refine List.Nodup.filterMap (f := fun n =>
      if h : n < 2 ^ 32 then
        let k : U32 := ⟨BitVec.ofNat 32 n⟩
        if P k then some k else none
      else none) ?_ List.nodup_range
    intro n₁ n₂ k h1 h2
    by_cases hn1 : n₁ < 2 ^ 32
    · simp only [hn1, ↓reduceDIte] at h1
      by_cases hp1 : P ⟨BitVec.ofNat 32 n₁⟩
      · simp only [hp1, ↓reduceIte] at h1
        cases Option.some.inj h1
        by_cases hn2 : n₂ < 2 ^ 32
        · simp only [hn2, ↓reduceDIte] at h2
          by_cases hp2 : P ⟨BitVec.ofNat 32 n₂⟩
          · simp only [hp2, ↓reduceIte] at h2
            have hbv := congrArg UScalar.bv (Option.some.inj h2)
            have hnat := congrArg BitVec.toNat hbv
            change (BitVec.ofNat 32 n₂).toNat = (BitVec.ofNat 32 n₁).toNat at hnat
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hn2] at hnat
            exact hnat.symm
          · simp only [hp2, ↓reduceIte] at h2; cases h2
        · simp only [hn2, ↓reduceDIte] at h2; cases h2
      · simp only [hp1, ↓reduceIte] at h1; cases h1
    · simp only [hn1, ↓reduceDIte] at h1; cases h1
  have hdsMem : ∀ k : U32, k ∈ ds ↔ P k := by
    intro k
    constructor
    · intro hmem
      obtain ⟨n, _, hn⟩ := List.mem_filterMap.mp hmem
      by_cases hn32 : n < 2 ^ 32
      · simp only [hn32, ↓reduceDIte] at hn
        by_cases hpk : P ⟨BitVec.ofNat 32 n⟩
        · simp only [hpk, ↓reduceIte] at hn
          cases Option.some.inj hn
          exact hpk
        · simp only [hpk, ↓reduceIte] at hn; cases hn
      · simp only [hn32, ↓reduceDIte] at hn; cases hn
    · rintro ⟨d, hd⟩
      have hltN : k.val < arenaLen input.env.names := hst.declNames k d hd
      have hlt32 : k.val < 2 ^ 32 := k.bv.isLt
      have hkEq : (⟨BitVec.ofNat 32 k.val⟩ : U32) = k := by
        cases k with | mk bv =>
          congr 1; apply BitVec.eq_of_toNat_eq
          simp
      refine List.mem_filterMap.mpr ⟨k.val, List.mem_range.mpr (by omega), ?_⟩
      simp only [hlt32, ↓reduceDIte, hkEq]
      exact ite_eq_left ⟨d, hd⟩
  obtain ⟨tailBytes, htailSpec, hstream⟩ :=
    streamBootstrapModules_spec hs hviews
  obtain ⟨R, hdecReg, hbootReg, hregProps⟩ :=
    encode_bootstrap_registry_of_parts encodeBootstrapHeadLayoutSpec hk input sections toolchain reg
      tailBytes hviews hreg htailSpec ds.length ⟨ds, hdsNodup, rfl, hdsMem⟩
  have hbootPrem :
      ∀ (d : Directory) (V : ImageProjection),
        loadDirectory (formatOfWith true snapshot.BOOTSTRAP_SOURCE fp) (bytesOfL (abs w).bytes) = .ok d →
        WriterRowsWith input (some R) V.rows →
        V.decls.toList.Pairwise (fun a b => a.name < b.name) →
        d.countOf DECLS = V.decls.size → d.countOf NAMES = V.display.size →
        (∀ row ∈ V.decls, row.name < 2 ^ 32) → (∀ row ∈ V.decls, (declK row).isSome) →
        decodeRegistry (u8ListToUInt8 ((alloc.vec.Vec.deref reg).val ++ tailBytes)) (d.countOf DECLS) (d.countOf NAMES) = some R ∧
        RegistryOwnership V R ∧ RegistryLevelsClosed V R := by
    intro d V _ hrows hpw hcD hcN hlt32 hdeclK
    have hnamesEq : V.display.size = arenaLen input.env.names := by
      have hlen := congrArg List.length hrows.display
      simp only [arenaList, List.length_map, List.length_range, ImageProjection.rows, Array.length_toList] at hlen
      exact hlen.symm
    have hdeclsNodup : (V.decls.toList.map (·.name)).Nodup :=
      List.pairwise_map.mpr (hpw.imp fun h => Nat.ne_of_lt h)
    have hdsValNodup : (ds.map (·.val)).Nodup :=
      hdsNodup.map (fun _ _ h => UScalar.eq_of_val_eq h)
    have hmemEq : ∀ n, n ∈ V.decls.toList.map (·.name) ↔ n ∈ ds.map (·.val) := by
      intro n
      constructor
      · intro hm
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
        have hlt := hlt32 row (Array.mem_def.mpr hrow)
        let k : U32 := ⟨BitVec.ofNat 32 row.name⟩
        have hkVal : k.val = row.name := by
          change (BitVec.ofNat 32 row.name).toNat = row.name
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hlt
        have hobs := hrows.decls k
        have hfind : ∃ row', V.rows.decls.find? (·.name = k.val) = some row' := by
          cases hf : V.rows.decls.find? (·.name = k.val) with
          | some row' => exact ⟨row', rfl⟩
          | none =>
            have hall := Array.find?_eq_none.mp hf
            have hne := hall row (Array.mem_def.mpr hrow)
            simp [hkVal] at hne
        obtain ⟨row', hrow'⟩ := hfind
        rw [hrow'] at hobs
        dsimp only at hobs
        have hrow'Mem : row' ∈ V.decls := Array.mem_of_find?_eq_some hrow'
        obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp (hdeclK row' hrow'Mem)
        rw [hdv] at hobs
        have hlk : ∃ raw, lookupDeclInMap input.env.decls k = Result.ok (some raw) :=
          ⟨dv, observe_present.mp hobs⟩
        exact List.mem_map.mpr ⟨k, (hdsMem k).mpr hlk, hkVal⟩
      · intro hm
        obtain ⟨k, hkDs, rfl⟩ := List.mem_map.mp hm
        obtain ⟨raw, hraw⟩ := (hdsMem k).mp hkDs
        have hobs := hrows.decls k
        rw [hraw] at hobs
        cases hf : V.rows.decls.find? (·.name = k.val) with
        | none => rw [hf] at hobs; simp [observe] at hobs
        | some row =>
          have hrowMem : row ∈ V.decls.toList := Array.mem_def.mp (Array.mem_of_find?_eq_some hf)
          have hnameEq : row.name = k.val := by
            have := Array.find?_some hf; simpa using this
          exact List.mem_map.mpr ⟨row, hrowMem, hnameEq⟩
    have hdeclsEq : V.decls.size = ds.length := by
      have h1 := nodup_length_le_of_subset hdeclsNodup (fun x hx => (hmemEq x).mp hx)
      have h2 := nodup_length_le_of_subset hdsValNodup (fun x hx => (hmemEq x).mpr hx)
      simp only [List.length_map, Array.length_toList] at h1 h2
      omega
    have hregDeref : (alloc.vec.Vec.deref reg).val = reg.val := by
      simp [alloc.vec.Vec.deref]
    rw [hregDeref, hcD, hcN, hdeclsEq, hnamesEq]
    exact ⟨hdecReg, hregProps V hrows hpw hlt32 hdeclK⟩
  have hregDeref : (alloc.vec.Vec.deref reg).val = reg.val := by
    simp [alloc.vec.Vec.deref]
  unfold encodeReply at henc
  obtain ⟨rw, hrw, henc⟩ := bind_eq_ok henc
  cases rw with
  | Err e => cases Result.ok_injective henc
  | Ok val =>
    obtain ⟨bimg, hbimg, henc⟩ := bind_eq_ok henc
    cases bimg with
    | none =>
      obtain ⟨d, V, hd, hproj, hder, htab, hrows, hsecs⟩ :=
        freshWriterDecodes_proved hk wi si abs input (alloc.vec.Vec.deref reg) sections tailBytes
          snapshot.BOOTSTRAP_SOURCE w0 w val true (some R) hs hfp hst hrw henc hstream hchk hbootPrem
      rw [hregDeref] at hsecs
      exact ⟨d, V, R, tailBytes, hd, hproj, hder, Leap.Image.decode_eq_some.mpr ⟨V, hproj, hder, rfl⟩,
        htab, hrows, hsecs, hbootReg, htailSpec⟩
    | some img =>
      have hbi : baseOpt = some img := shared_base_image_reply_coherent hcoh hbimg
      obtain ⟨d, V, hd, hproj, hder, htab, hrows, hsecs⟩ :=
        extendingWriterDecodes_proved hk hb wi si abs input img (alloc.vec.Vec.deref reg) sections tailBytes
          snapshot.BOOTSTRAP_SOURCE w0 w val true (some R) hs hfp hst (hbase img hbi) hrw henc hstream hchk hbootPrem
      rw [hregDeref] at hsecs
      exact ⟨d, V, R, tailBytes, hd, hproj, hder, Leap.Image.decode_eq_some.mpr ⟨V, hproj, hder, rfl⟩,
        htab, hrows, hsecs, hbootReg, htailSpec⟩

end Layered.Check
