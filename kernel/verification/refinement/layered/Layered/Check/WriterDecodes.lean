import Layered.Terms.MetaCell
import LeapRefinement.Image.WriterRows
import LeapRefinement.Image.DirCounts

/-!
# The encoder's stream decodes to its rows (fresh and extending, empty and bootstrap)

Specifies that the flat-image encoder (`snapshot::encode::encode`) — on both the fresh branch
(`shared_base_image = none`) and the extending branch (`shared_base_image = some baseImg`), and
with both an empty bootstrap section (`formatOf`) and a non-empty registry produced by
`parse::artifact::io::bootstrap::encode_bootstrap_registry` (`snapshot::write_bootstrap`,
`formatOfWith true snapshot.BOOTSTRAP_SOURCE fp`) — produces a stream that `Leap.Image.decode`
accepts and decodes to `WriterRowsWith input reg r`.

## `Arc::ptr_eq` reply parameterization (C2)

`scope_backend::Storage::image_prefix_all` and `snapshot::encode::shared_base_image` make ten
`Arc::ptr_eq` calls. Because a real host run may answer two `Arc::ptr_eq` calls on equal values
differently, `imagePrefixAllReply`, `sharedBaseImageReply`, and `encodeReply` parameterize over an
arbitrary 10-bit reply record `PtrEqReplies` with no hypothesis on the replies; `encode_eq_some_reply`
pins `snapshot.encode.encode'` to `encodeReply` unconditionally, and `shared_base_image_reply_coherent`
proves that under `SingleBaseImageCoherent` every reply tuple either takes the fresh branch or
returns the unique coherent `baseImg`.

## Discharging each `*OK` hypothesis (C3)

- `WriterStoreOK`, `BootstrapViewsOK`, and `SingleBaseImageCoherent` are discharged from `RepM` and
  quiescence at the caller (`Layered.Stateful.Module`: `RepPacked`'s flat-aware arena/map clauses
  and `BaseImageOK`, `RepViews.artifactsMatch` and `ownersMatch` together with `Model.NoUnowned`
  and `Model.SectionsMatch`, and `Layered.Terms.TermStoreOK` supplying `CellMetaOK`).
- `ExtendingBaseOK`: its `decoded`, `derived` and `tables` fields come from the inductive
  postcondition (`Image.decode = some _`, `BaseHashTableOK`, `BaseHintTableOK`) of the earlier
  certified writer site that produced the loaded base image, together with loader acceptance
  (`Loaded`); its `prefix*` fields relate the input's arenas to that image and come from the arenas
  being backed by it (`RepPacked`'s base clauses and `BaseImageOK`).
- `DirChecks` on the written stream is discharged by loader acceptance (`dirChecks_of_loadDirectory`, C1).
- These obligations meet `Layered.Stateful.Module.snapshot_encode_sim` and
  `Layered.Stateful.Module.load_bootstrap_mapped_sim`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory
open Leap.Refinement.Terms Leap.Refinement.Fixpoint Leap.Image

namespace Layered.Check

/-! ### 1. Loader-acceptance helpers (C1) -/

/-- `loadDirectory` does not inspect `f.bootstrap`, so `formatOfWith boot` and `formatOf` load the
exact same directory. -/
theorem loadDirectory_formatOfWith (boot : Bool) (source : U64 × U64) (fp : U64) (b : ByteArray) :
    loadDirectory (formatOfWith boot source fp) b = loadDirectory (formatOf source fp) b := rfl

/-- Acceptance by `loadDirectory` directly establishes `DirChecks`. -/
theorem dirChecks_of_loadDirectory {f : ImageFormat} {b : ByteArray} {d : Directory}
    (h : loadDirectory f b = .ok d) : DirChecks d b := by
  unfold loadDirectory at h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨count, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨-, h⟩ := Leap.Image.ite_ok h
  obtain ⟨⟨counts, offsets, last⟩, -, h⟩ := Leap.Image.bind_ok h
  obtain ⟨hc, h⟩ := Leap.Image.ite_ok h
  obtain ⟨hk, h⟩ := Leap.Image.ite_ok h
  obtain ⟨hle, h⟩ := Leap.Image.ite_ok h
  obtain ⟨hcap, h⟩ := Leap.Image.ite_ok h
  cases h
  simp only [not_or, Decidable.not_not] at hc hk hle hcap
  exact ⟨hc.2, hk, hle, hcap.1, hcap.2.1, hcap.2.2⟩

/-! ### 2. Reply-parametric unfolding of `shared_base_image` and `encode` (C2) -/

/-- The ten `Bool` replies returned by the `Arc::ptr_eq` calls in
`scope_backend.Storage.image_prefix_all` (6 calls) and `snapshot.encode.shared_base_image`
(4 calls). -/
structure PtrEqReplies where
  extra : Bool
  levelArgs : Bool
  wideMasks : Bool
  nats : Bool
  strs : Bool
  hints : Bool
  levels : Bool
  names : Bool
  nameKeys : Bool
  decls : Bool
  deriving DecidableEq

/-- Verbatim unfolding of `scope_backend.Storage.image_prefix_all` with the six `Arc::ptr_eq` calls
replaced by the booleans in `r`. -/
noncomputable def imagePrefixAllReply (r : PtrEqReplies) (self : scope_backend.Storage) :
    Result (Option (alloc.sync.Arc flat.Image)) := do
  let o ← storage.producer.Arena.image_prefix self.packed
  match o with
  | some (img, n_packed) =>
    let o1 ← storage.producer.Arena.image_prefix self.extra
    match o1 with
    | some (_e_img, n_extra) =>
      let o2 ← storage.producer.Arena.image_prefix self.level_args
      match o2 with
      | some (_la_img, n_level_args) =>
        let o3 ← storage.producer.Arena.image_prefix self.wide_masks
        match o3 with
        | some (_wm_img, n_wide_masks) =>
          let o4 ← storage.producer.Arena.image_prefix self.nats
          match o4 with
          | some (_nat_img, n_nats) =>
            let o5 ← storage.producer.Arena.image_prefix self.strs
            match o5 with
            | some (_str_img, n_strs) =>
              if r.extra then
                if r.levelArgs then
                  if r.wideMasks then
                    if r.nats then
                      if r.strs then
                        let i ← lift (alloc.sync.Arc.deref img)
                        let i1 ← flat.Image.records i flat.PACKED_NODES
                        if n_packed = i1 then
                          let i2 ← lift (alloc.sync.Arc.deref img)
                          let i3 ← flat.Image.records i2 flat.EXTRA
                          if n_extra = i3 then
                            let i4 ← lift (alloc.sync.Arc.deref img)
                            let i5 ← flat.Image.records i4 flat.LEVEL_ARGS
                            if n_level_args = i5 then
                              let i6 ← lift (alloc.sync.Arc.deref img)
                              let i7 ← flat.Image.records i6 flat.WIDE_MASKS
                              if n_wide_masks = i7 then
                                let i8 ← lift (alloc.sync.Arc.deref img)
                                let i9 ← flat.Image.records i8 flat.NATS
                                if n_nats = i9 then
                                  let i10 ← lift (alloc.sync.Arc.deref img)
                                  let i11 ← flat.Image.records i10 flat.STRS
                                  if n_strs = i11 then
                                    let o6 ← core.option.Option.as_ref self.hints.packed
                                    let b5 ← match o6 with
                                      | none => Result.ok false
                                      | some tupled_args =>
                                        let hi ← lift (alloc.sync.Arc.deref tupled_args)
                                        let _a ← hint_index.HintIndex.impl.image hi
                                        Result.ok r.hints
                                    if b5 then Result.ok (some img) else Result.ok none
                                  else Result.ok none
                                else Result.ok none
                              else Result.ok none
                            else Result.ok none
                          else Result.ok none
                        else Result.ok none
                      else Result.ok none
                    else Result.ok none
                  else Result.ok none
                else Result.ok none
              else Result.ok none
            | none => Result.ok none
          | none => Result.ok none
        | none => Result.ok none
      | none => Result.ok none
    | none => Result.ok none
  | none => Result.ok none

/-- Verbatim unfolding of `snapshot.encode.shared_base_image` with `imagePrefixAllReply r` and the
four `Arc::ptr_eq` calls replaced by `r`. -/
noncomputable def sharedBaseImageReply (r : PtrEqReplies) (input : parse.Input) :
    Result (Option (alloc.sync.Arc flat.Image)) := do
  let o ← imagePrefixAllReply r input.t.scope
  match o with
  | some val =>
    let o1 ← storage.producer.Arena.image_prefix input.t.u.levels
    match o1 with
    | some p =>
      let (_l_img, n_levels) := p
      let a ← env.Environment.impl.names input.env
      let o2 ← storage.producer.Arena.image_prefix a
      match o2 with
      | some p1 =>
        let (_nm_img, n_names) := p1
        let a1 ← env.Environment.impl.name_keys input.env
        let o3 ← storage.producer.Arena.image_prefix a1
        match o3 with
        | some p2 =>
          let (_nk_img, n_name_keys) := p2
          let m ← env.Environment.impl.decls input.env
          let o4 ←
            storage.producer.Map.image_prefix U32.Insts.CoreHashHash
              core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m
          match o4 with
          | some p3 =>
            let (_d_img, n_decls) := p3
            if r.levels then
              if r.names then
                if r.nameKeys then
                  if r.decls then
                    let i ← lift (alloc.sync.Arc.deref val)
                    let i1 ← flat.Image.records i flat.LEVELS
                    if n_levels = i1 then
                      let i2 ← lift (alloc.sync.Arc.deref val)
                      let i3 ← flat.Image.records i2 flat.NAMES
                      if n_names = i3 then
                        let i4 ← lift (alloc.sync.Arc.deref val)
                        let i5 ← flat.Image.records i4 flat.NAMES
                        if n_name_keys = i5 then
                          let i6 ← lift (alloc.sync.Arc.deref val)
                          let i7 ← flat.Image.records i6 flat.DECLS
                          if n_decls = i7 then Result.ok o else Result.ok none
                        else Result.ok none
                      else Result.ok none
                    else Result.ok none
                  else Result.ok none
                else Result.ok none
              else Result.ok none
            else Result.ok none
          | none => Result.ok none
        | none => Result.ok none
      | none => Result.ok none
    | none => Result.ok none
  | none => Result.ok none

/-- Verbatim continuation of `snapshot.encode.encode'` after `shared_base_image` (contains zero
`Arc::ptr_eq` calls). -/
noncomputable def encodeBody {W : Type} (coreiowriteWriteInst : core.io.write.Write W)
    (coreioseekSeekInst : core.io.seek.Seek W) (input : parse.Input)
    (bootstrap : Slice Std.U8) (sections : Slice (Std.U32 × Array Std.U8 32#usize))
    (source : (Std.U64 × Std.U64))
    (val : flat.writer.Writer W) (base_img : Option (alloc.sync.Arc flat.Image)) :
    Result (core.result.Result W core.io.error.Error) := do
  let pool ←
    match base_img with
    | none => snapshot.encode.Pools.new 0#u32 0#u64
    | some img =>
      do
      let i ← lift (alloc.sync.Arc.deref img)
      let i1 ← flat.Image.records i flat.WORDS
      let i2 ← snapshot.encode.narrow i1
      let i3 ← lift (alloc.sync.Arc.deref img)
      let i4 ← flat.Image.records i3 flat.BYTES
      let i5 ← lift (UScalar.cast .U64 i4)
      snapshot.encode.Pools.new i2 i5
  let (r1, val1) ←
    snapshot.encode.write_packed_nodes coreiowriteWriteInst
      coreioseekSeekInst val input base_img
  match r1 with
  | core.result.Result.Ok val2 =>
    let (free_names, free_bounds) := val2
    let (r2, val3) ←
      snapshot.encode.write_extra coreiowriteWriteInst coreioseekSeekInst
        val1 input base_img
    match r2 with
    | core.result.Result.Ok _ =>
      let (r3, val4) ←
        snapshot.encode.write_level_args coreiowriteWriteInst
          coreioseekSeekInst val3 input base_img
      match r3 with
      | core.result.Result.Ok _ =>
        let (r4, val5) ←
          snapshot.encode.write_wide_masks coreiowriteWriteInst
            coreioseekSeekInst val4 input base_img
        match r4 with
        | core.result.Result.Ok _ =>
          let (r5, val6, pool1) ←
            snapshot.encode.write_nats coreiowriteWriteInst
              coreioseekSeekInst val5 input base_img pool
          match r5 with
          | core.result.Result.Ok _ =>
            let (r6, val7, pool2) ←
              snapshot.encode.write_strs coreiowriteWriteInst
                coreioseekSeekInst val6 input base_img pool1
            match r6 with
            | core.result.Result.Ok _ =>
              let (r7, val8) ←
                snapshot.encode.write_levels coreiowriteWriteInst
                  coreioseekSeekInst val7 input base_img
              match r7 with
              | core.result.Result.Ok val9 =>
                let a ← env.Environment.impl.names input.env
                let total_names ← verified_arena.Arena.len a
                let (r8, val10, pool3) ←
                  snapshot.encode.write_names coreiowriteWriteInst
                    coreioseekSeekInst val8 input base_img pool2 total_names
                match r8 with
                | core.result.Result.Ok val11 =>
                  let (name_hashes, display_hashes) := val11
                  let (r9, val12, pool4) ←
                    snapshot.encode.write_decls coreiowriteWriteInst
                      coreioseekSeekInst val10 input base_img pool3
                      total_names
                  match r9 with
                  | core.result.Result.Ok val13 =>
                    let s : _root_.Sum (_ × (Option (alloc.sync.Arc
                      flat.Image)) × _) (core.result.Result W
                      core.io.error.Error) ←
                      match base_img with
                      | none => Result.ok (Sum.inl (val12, none, pool4))
                      | some img =>
                        do
                        let i ← lift (alloc.sync.Arc.deref img)
                        let s1 ← flat.Image.section_bytes i flat.WORDS
                        let (r10, val14) ←
                          flat.writer.Writer.put coreiowriteWriteInst
                            coreioseekSeekInst val12 flat.WORDS s1
                        match r10 with
                        | core.result.Result.Ok _ =>
                          Result.ok (Sum.inl (val14, base_img, pool4))
                        | core.result.Result.Err e =>
                          Result.ok (Sum.inr (core.result.Result.Err e))
                    match s with
                    | Sum.inl t =>
                      let (out, base_img1, pool5) := t
                      let s1 := alloc.vec.Vec.deref pool5.words
                      let (r10, out1) ←
                        flat.writer.Writer.u32s coreiowriteWriteInst
                          coreioseekSeekInst out flat.WORDS s1
                      match r10 with
                      | core.result.Result.Ok _ =>
                        let s2 : _root_.Sum (_ × (Option (alloc.sync.Arc
                          flat.Image))) (core.result.Result W
                          core.io.error.Error) ←
                          match base_img1 with
                          | none => Result.ok (Sum.inl (out1, none))
                          | some img =>
                            do
                            let i ← lift (alloc.sync.Arc.deref img)
                            let s3 ← flat.Image.section_bytes i flat.BYTES
                            let (r11, out2) ←
                              flat.writer.Writer.put coreiowriteWriteInst
                                coreioseekSeekInst out1 flat.BYTES s3
                            match r11 with
                            | core.result.Result.Ok _ =>
                              Result.ok (Sum.inl (out2, base_img1))
                            | core.result.Result.Err e =>
                              Result.ok (Sum.inr (core.result.Result.Err e))
                        match s2 with
                        | Sum.inl p =>
                          let (out2, base_img2) := p
                          let s3 := alloc.vec.Vec.deref pool5.bytes
                          let (r11, out3) ←
                            flat.writer.Writer.put coreiowriteWriteInst
                              coreioseekSeekInst out2 flat.BYTES s3
                          match r11 with
                          | core.result.Result.Ok _ =>
                            core.mem.drop pool5
                            let s4 ←
                              term.Terms.Insts.CoreOpsDerefDerefStorage.deref
                                input.t
                            let i ← scope_backend.Storage.node_len s4
                            let node_count ← snapshot.encode.narrow i
                            let name_count ←
                              snapshot.encode.narrow total_names
                            let o ←
                              lift (U32.checked_add node_count name_count)
                            let i1 ←
                              core.option.Option.expect o (toStr
                                "hint index exhausted")
                            let o1 ← lift (U32.checked_add i1 1#u32)
                            let total_keys ←
                              core.option.Option.expect o1 (toStr
                                "hint index exhausted")
                            let s5 : _root_.Sum _ (core.result.Result W
                              core.io.error.Error) ←
                              match base_img2 with
                              | none =>
                                do
                                let (r12, out4) ←
                                  snapshot.encode.write_hints_fresh
                                    coreiowriteWriteInst coreioseekSeekInst
                                    out3 input node_count name_count
                                    total_keys
                                match r12 with
                                | core.result.Result.Ok _ =>
                                  Result.ok (Sum.inl out4)
                                | core.result.Result.Err e =>
                                  Result.ok (Sum.inr (core.result.Result.Err e))
                              | some img =>
                                do
                                let i2 ← lift (alloc.sync.Arc.deref img)
                                let (r12, out4) ←
                                  snapshot.encode.write_hints_extending
                                    coreiowriteWriteInst coreioseekSeekInst
                                    out3 input i2 node_count name_count
                                    total_keys
                                match r12 with
                                | core.result.Result.Ok _ =>
                                  Result.ok (Sum.inl out4)
                                | core.result.Result.Err e =>
                                  Result.ok (Sum.inr (core.result.Result.Err e))
                            match s5 with
                            | Sum.inl out4 =>
                              let s6 := alloc.vec.Vec.deref val9
                              let v ← storage.table s6
                              let s7 := alloc.vec.Vec.deref v
                              let (r12, out5) ←
                                flat.writer.Writer.u64s coreiowriteWriteInst
                                  coreioseekSeekInst out4 flat.LEVEL_TABLE s7
                              match r12 with
                              | core.result.Result.Ok _ =>
                                core.mem.drop val9
                                let s8 := alloc.vec.Vec.deref name_hashes
                                let v1 ← storage.table s8
                                let s9 := alloc.vec.Vec.deref v1
                                let (r13, out6) ←
                                  flat.writer.Writer.u64s
                                    coreiowriteWriteInst coreioseekSeekInst
                                    out5 flat.NAME_TABLE s9
                                match r13 with
                                | core.result.Result.Ok _ =>
                                  core.mem.drop name_hashes
                                  let s10 :=
                                    alloc.vec.Vec.deref display_hashes
                                  let v2 ← storage.table s10
                                  let s11 := alloc.vec.Vec.deref v2
                                  let (r14, out7) ←
                                    flat.writer.Writer.u64s
                                      coreiowriteWriteInst coreioseekSeekInst
                                      out6 flat.DISPLAY_TABLE s11
                                  match r14 with
                                  | core.result.Result.Ok _ =>
                                    core.mem.drop display_hashes
                                    let s12 := alloc.vec.Vec.deref val13
                                    let (r15, out8) ←
                                      flat.writer.Writer.u32s
                                        coreiowriteWriteInst
                                        coreioseekSeekInst out7
                                        flat.DECL_INDEX s12
                                    match r15 with
                                    | core.result.Result.Ok _ =>
                                      core.mem.drop val13
                                      let s13 :=
                                        alloc.vec.Vec.deref free_names
                                      let (r16, out9) ←
                                        flat.writer.Writer.u32s
                                          coreiowriteWriteInst
                                          coreioseekSeekInst out8
                                          flat.FREE_NAMES s13
                                      match r16 with
                                      | core.result.Result.Ok _ =>
                                        core.mem.drop free_names
                                        let s14 :=
                                          alloc.vec.Vec.deref free_bounds
                                        let (r17, out10) ←
                                          flat.writer.Writer.u32s
                                            coreiowriteWriteInst
                                            coreioseekSeekInst out9
                                            flat.FREE_BOUNDS s14
                                        match r17 with
                                        | core.result.Result.Ok _ =>
                                          core.mem.drop free_bounds
                                          let (r18, out11) ←
                                            flat.writer.Writer.put
                                              coreiowriteWriteInst
                                              coreioseekSeekInst out10
                                              flat.BOOTSTRAP bootstrap
                                          match r18 with
                                          | core.result.Result.Ok _ =>
                                            let (r19, out12) ←
                                              parse.artifact.io.bootstrap.stream_bootstrap_modules
                                                coreiowriteWriteInst
                                                coreioseekSeekInst out11
                                                input sections
                                            match r19 with
                                            | core.result.Result.Ok _ =>
                                              flat.writer.Writer.finish
                                                coreiowriteWriteInst
                                                coreioseekSeekInst out12
                                                input.count source
                                            | core.result.Result.Err e =>
                                              Result.ok (core.result.Result.Err e)
                                          | core.result.Result.Err e =>
                                            Result.ok (core.result.Result.Err e)
                                        | core.result.Result.Err e =>
                                          Result.ok (core.result.Result.Err e)
                                      | core.result.Result.Err e =>
                                        Result.ok (core.result.Result.Err e)
                                    | core.result.Result.Err e =>
                                      Result.ok (core.result.Result.Err e)
                                  | core.result.Result.Err e =>
                                    Result.ok (core.result.Result.Err e)
                                | core.result.Result.Err e =>
                                  Result.ok (core.result.Result.Err e)
                              | core.result.Result.Err e =>
                                Result.ok (core.result.Result.Err e)
                            | Sum.inr r12 => Result.ok r12
                          | core.result.Result.Err e =>
                            Result.ok (core.result.Result.Err e)
                        | Sum.inr r11 => Result.ok r11
                      | core.result.Result.Err e =>
                        Result.ok (core.result.Result.Err e)
                    | Sum.inr r10 => Result.ok r10
                  | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
                | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
              | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
            | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
      | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e)
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e)

/-- Reply-parametric unfolding of `snapshot.encode.encode'` over `r : PtrEqReplies`. -/
noncomputable def encodeReply {W : Type} (r : PtrEqReplies)
    (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (input : parse.Input) (bootstrap : Slice Std.U8)
    (sections : Slice (Std.U32 × Array Std.U8 32#usize))
    (source : U64 × U64) (w : W) :
    Result (core.result.Result W core.io.error.Error) := do
  let res ← flat.writer.Writer.new wi si w
  match res with
  | .Ok val =>
    let base_img ← sharedBaseImageReply r input
    encodeBody wi si input bootstrap sections source val base_img
  | .Err e => Result.ok (.Err e)

/-- Unconditional source pin for `image_prefix_all`: any returning call agrees with
`imagePrefixAllReply r` for some 6-bit slice of `r : PtrEqReplies`. -/
theorem image_prefix_all_eq_some_reply (self : scope_backend.Storage)
    (res : Option (alloc.sync.Arc flat.Image))
    (h : scope_backend.Storage.image_prefix_all self = Result.ok res) :
    ∃ r : PtrEqReplies, imagePrefixAllReply r self = Result.ok res := by
  unfold scope_backend.Storage.image_prefix_all at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rcases o with _ | ⟨img, n_packed⟩
  · cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, Std.bind_ok]⟩
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  rcases o1 with _ | ⟨e_img, n_extra⟩
  · cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, ho1, Std.bind_ok]⟩
  obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
  rcases o2 with _ | ⟨la_img, n_la⟩
  · cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, ho1, ho2, Std.bind_ok]⟩
  obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
  rcases o3 with _ | ⟨wm_img, n_wm⟩
  · cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, Std.bind_ok]⟩
  obtain ⟨o4, ho4, h⟩ := bind_eq_ok h
  rcases o4 with _ | ⟨nat_img, n_nat⟩
  · cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, Std.bind_ok]⟩
  obtain ⟨o5, ho5, h⟩ := bind_eq_ok h
  rcases o5 with _ | ⟨str_img, n_str⟩
  · cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, ho5, Std.bind_ok]⟩
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    cases Result.ok_injective h
    exact ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, by
      unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, ho5, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]⟩
  | true =>
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    cases b1 with
    | false =>
      cases Result.ok_injective h
      exact ⟨⟨true, false, false, false, false, false, false, false, false, false⟩, by
        unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, ho5, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]⟩
    | true =>
      obtain ⟨b2, _, h⟩ := bind_eq_ok h
      cases b2 with
      | false =>
        cases Result.ok_injective h
        exact ⟨⟨true, true, false, false, false, false, false, false, false, false⟩, by
          unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, ho5, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]⟩
      | true =>
        obtain ⟨b3, _, h⟩ := bind_eq_ok h
        cases b3 with
        | false =>
          cases Result.ok_injective h
          exact ⟨⟨true, true, true, false, false, false, false, false, false, false⟩, by
            unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, ho5, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]⟩
        | true =>
          obtain ⟨b4, _, h⟩ := bind_eq_ok h
          cases b4 with
          | false =>
            cases Result.ok_injective h
            exact ⟨⟨true, true, true, true, false, false, false, false, false, false⟩, by
              unfold imagePrefixAllReply; simp only [ho, ho1, ho2, ho3, ho4, ho5, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]⟩
          | true =>
            obtain ⟨i, hi, h⟩ := bind_eq_ok h
            simp only [hi, Std.bind_ok] at h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            by_cases heq1 : n_packed = i1
            · simp only [heq1, ↓reduceIte] at h
              obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
              by_cases heq2 : n_extra = i3
              · simp only [heq2, ↓reduceIte] at h
                obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                by_cases heq3 : n_la = i5
                · simp only [heq3, ↓reduceIte] at h
                  obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
                  by_cases heq4 : n_wm = i7
                  · simp only [heq4, ↓reduceIte] at h
                    obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
                    by_cases heq5 : n_nat = i9
                    · simp only [heq5, ↓reduceIte] at h
                      obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
                      by_cases heq6 : n_str = i11
                      · simp only [heq6, ↓reduceIte] at h
                        obtain ⟨o6, ho6, h⟩ := bind_eq_ok h
                        obtain ⟨b5, hb5, hres⟩ := bind_eq_ok h
                        cases o6 with
                        | none =>
                          unfold core.option.Option.is_some_and at hb5
                          have hb5f : b5 = false := (Result.ok_injective hb5).symm
                          subst hb5f
                          refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
                          unfold imagePrefixAllReply
                          simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, hi5, heq3,
                            hi7, heq4, hi9, heq5, hi11, heq6, ho6, Std.bind_ok, ↓reduceIte]
                          exact hres
                        | some ta =>
                          unfold core.option.Option.is_some_and at hb5
                          dsimp only [scope_backend.Storage.image_prefix_all.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcHintIndexBool,
                            scope_backend.Storage.image_prefix_all.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcHintIndexBool.call_once] at hb5
                          obtain ⟨hi_v, hhi_v, hb5⟩ := bind_eq_ok hb5
                          obtain ⟨a_v, ha_v, _⟩ := bind_eq_ok hb5
                          refine ⟨⟨true, true, true, true, true, b5, false, false, false, false⟩, ?_⟩
                          unfold imagePrefixAllReply
                          simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, hi5, heq3,
                            hi7, heq4, hi9, heq5, hi11, heq6, ho6, hhi_v, ha_v, Std.bind_ok, ↓reduceIte]
                          exact hres
                      · simp only [heq6, ↓reduceIte] at h
                        refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
                        unfold imagePrefixAllReply
                        simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, hi5, heq3,
                          hi7, heq4, hi9, heq5, hi11, heq6, Std.bind_ok, ↓reduceIte]
                        exact h
                    · simp only [heq5, ↓reduceIte] at h
                      refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
                      unfold imagePrefixAllReply
                      simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, hi5, heq3,
                        hi7, heq4, hi9, heq5, Std.bind_ok, ↓reduceIte]
                      exact h
                  · simp only [heq4, ↓reduceIte] at h
                    refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
                    unfold imagePrefixAllReply
                    simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, hi5, heq3,
                      hi7, heq4, Std.bind_ok, ↓reduceIte]
                    exact h
                · simp only [heq3, ↓reduceIte] at h
                  refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
                  unfold imagePrefixAllReply
                  simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, hi5, heq3,
                    Std.bind_ok, ↓reduceIte]
                  exact h
              · simp only [heq2, ↓reduceIte] at h
                refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
                unfold imagePrefixAllReply
                simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, hi3, heq2, Std.bind_ok, ↓reduceIte]
                exact h
            · simp only [heq1, ↓reduceIte] at h
              refine ⟨⟨true, true, true, true, true, false, false, false, false, false⟩, ?_⟩
              unfold imagePrefixAllReply
              simp only [ho, ho1, ho2, ho3, ho4, ho5, hi, hi1, heq1, Std.bind_ok, ↓reduceIte]
              exact h

/-- `imagePrefixAllReply` depends only on the first six fields of `r`. -/
theorem imagePrefixAllReply_congr {r₁ r₂ : PtrEqReplies} (self : scope_backend.Storage)
    (he : r₁.extra = r₂.extra) (hl : r₁.levelArgs = r₂.levelArgs)
    (hw : r₁.wideMasks = r₂.wideMasks) (hn : r₁.nats = r₂.nats)
    (hs : r₁.strs = r₂.strs) (hh : r₁.hints = r₂.hints) :
    imagePrefixAllReply r₁ self = imagePrefixAllReply r₂ self := by
  unfold imagePrefixAllReply
  rw [he, hl, hw, hn, hs, hh]

/-- Unconditional source pin for `shared_base_image`. -/
theorem shared_base_image_eq_some_reply (input : parse.Input)
    (res : Option (alloc.sync.Arc flat.Image))
    (h : snapshot.encode.shared_base_image input = Result.ok res) :
    ∃ r : PtrEqReplies, sharedBaseImageReply r input = Result.ok res := by
  unfold snapshot.encode.shared_base_image at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨r0, hr0⟩ := image_prefix_all_eq_some_reply input.t.scope o ho
  rcases o with _ | val
  · cases Result.ok_injective h
    exact ⟨r0, by unfold sharedBaseImageReply; simp only [hr0, Std.bind_ok]⟩
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  rcases o1 with _ | ⟨l_img, n_levels⟩
  · cases Result.ok_injective h
    exact ⟨r0, by unfold sharedBaseImageReply; simp only [hr0, ho1, Std.bind_ok]⟩
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
  rcases o2 with _ | ⟨nm_img, n_names⟩
  · cases Result.ok_injective h
    exact ⟨r0, by unfold sharedBaseImageReply; simp only [hr0, ho1, ha, ho2, Std.bind_ok]; rfl⟩
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
  rcases o3 with _ | ⟨nk_img, n_name_keys⟩
  · cases Result.ok_injective h
    exact ⟨r0, by unfold sharedBaseImageReply; simp only [hr0, ho1, ha, ho2, ha1, ho3, Std.bind_ok]; rfl⟩
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨o4, ho4, h⟩ := bind_eq_ok h
  rcases o4 with _ | ⟨d_img, n_decls⟩
  · cases Result.ok_injective h
    exact ⟨r0, by unfold sharedBaseImageReply; simp only [hr0, ho1, ha, ho2, ha1, ho3, hm, ho4, Std.bind_ok]; rfl⟩
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    cases Result.ok_injective h
    let r1 : PtrEqReplies := { r0 with levels := false }
    have hr1 : imagePrefixAllReply r1 input.t.scope = Result.ok (some val) :=
      (imagePrefixAllReply_congr (r₁ := r1) (r₂ := r0) input.t.scope rfl rfl rfl rfl rfl rfl).trans hr0
    exact ⟨r1, by
      unfold sharedBaseImageReply
      simp only [hr1, ho1, ha, ho2, ha1, ho3, hm, ho4, r1, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  | true =>
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    cases b1 with
    | false =>
      cases Result.ok_injective h
      let r1 : PtrEqReplies := { r0 with levels := true, names := false }
      have hr1 : imagePrefixAllReply r1 input.t.scope = Result.ok (some val) :=
        (imagePrefixAllReply_congr (r₁ := r1) (r₂ := r0) input.t.scope rfl rfl rfl rfl rfl rfl).trans hr0
      exact ⟨r1, by
        unfold sharedBaseImageReply
        simp only [hr1, ho1, ha, ho2, ha1, ho3, hm, ho4, r1, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    | true =>
      obtain ⟨b2, _, h⟩ := bind_eq_ok h
      cases b2 with
      | false =>
        cases Result.ok_injective h
        let r1 : PtrEqReplies := { r0 with levels := true, names := true, nameKeys := false }
        have hr1 : imagePrefixAllReply r1 input.t.scope = Result.ok (some val) :=
          (imagePrefixAllReply_congr (r₁ := r1) (r₂ := r0) input.t.scope rfl rfl rfl rfl rfl rfl).trans hr0
        exact ⟨r1, by
          unfold sharedBaseImageReply
          simp only [hr1, ho1, ha, ho2, ha1, ho3, hm, ho4, r1, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl⟩
      | true =>
        obtain ⟨b3, _, h⟩ := bind_eq_ok h
        let r1 : PtrEqReplies := { r0 with levels := true, names := true, nameKeys := true, decls := b3 }
        have hr1 : imagePrefixAllReply r1 input.t.scope = Result.ok (some val) :=
          (imagePrefixAllReply_congr (r₁ := r1) (r₂ := r0) input.t.scope rfl rfl rfl rfl rfl rfl).trans hr0
        refine ⟨r1, ?_⟩
        unfold sharedBaseImageReply
        simp only [hr1, ho1, ha, ho2, ha1, ho3, hm, ho4, r1, Std.bind_ok, ↓reduceIte]; exact h

/-- Unconditional source pin for `snapshot.encode.encode'`: any returning call is realized by
`encodeReply r` for some `r : PtrEqReplies`, with zero assumptions on `Arc::ptr_eq`. -/
theorem encode_eq_some_reply {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (input : parse.Input) (bootstrap : Slice Std.U8)
    (sections : Slice (Std.U32 × Array Std.U8 32#usize)) (source : U64 × U64) (w : W)
    (res : core.result.Result W core.io.error.Error)
    (h : snapshot.encode.encode' wi si input bootstrap sections source w = Result.ok res) :
    ∃ r : PtrEqReplies, encodeReply r wi si input bootstrap sections source w = Result.ok res := by
  unfold snapshot.encode.encode' at h
  obtain ⟨rw, hrw, h⟩ := bind_eq_ok h
  cases rw with
  | Err e =>
    refine ⟨⟨false, false, false, false, false, false, false, false, false, false⟩, ?_⟩
    unfold encodeReply; rw [hrw, Std.bind_ok]; exact h
  | Ok val =>
    dsimp only at h
    obtain ⟨base_img, hb, h⟩ := bind_eq_ok h
    obtain ⟨r, hr⟩ := shared_base_image_eq_some_reply input base_img hb
    refine ⟨r, ?_⟩
    unfold encodeReply
    rw [hrw, Std.bind_ok]
    dsimp only
    rw [hr, Std.bind_ok]
    exact h

/-! ### 3. Flat-aware input store invariants (`WriterStoreOK`) -/

/-- Every cell `< arenaLen a` is present via `arenaCell` and agrees with `ArenaUncached`. -/
def ArenaUncachedMatches {T : Type} [Leap.EndStatement.ArenaRecord T] (a : verified_arena.Arena T) : Prop :=
  ∀ i : Nat, i < arenaLen a →
    ∃ v, arenaCell a i = some v ∧
      ∀ iu : Usize, iu.val = i → ArenaUncached Leap.EndStatement.ArenaRecord.record a iu v

/-- A hint-chain read: `Interner::get` on one of the term hints' interners. -/
noncomputable abbrev hintGet (m : verified_interner.Interner U32 U32) (k : U32) : Result (Option U32) :=
  verified_interner.Interner.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    core.clone.CloneU32 PairU32U32.Insts.Leap_kernelStoragePageRecord m k

/-- The term hints' chains (`heads` from a key to its newest node, `previous` from a node to the next older
node of its key) are disjoint and run down through nodes of the store: so all chains together visit at most
`termLen` nodes, each once. Every `previous` key is a node of the store, so a pushed node is never already
one. -/
structure HintChainsOK (s : scope_backend.Storage) : Prop where
  headsIn : ∀ k n, hintGet s.hints.heads k = Result.ok (some n) → n.val < termLen s
  prevDown : ∀ n p, hintGet s.hints.previous n = Result.ok (some p) → p.val < n.val
  prevKeysIn : ∀ n p, hintGet s.hints.previous n = Result.ok (some p) → n.val < termLen s
  prevInj : ∀ n n' p, hintGet s.hints.previous n = Result.ok (some p) →
    hintGet s.hints.previous n' = Result.ok (some p) → n = n'
  headNotPrev : ∀ k h n, hintGet s.hints.heads k = Result.ok (some h) →
    hintGet s.hints.previous n ≠ Result.ok (some h)
  headsInj : ∀ k k' h, hintGet s.hints.heads k = Result.ok (some h) →
    hintGet s.hints.heads k' = Result.ok (some h) → k = k'
  /-- `Interner::entries` lists the heads' keys once each, with the head each key reads to. -/
  headsListed : ∀ v, verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.hints.heads = Result.ok v →
    (v.val.map (·.1)).Nodup ∧ ∀ e ∈ v.val, hintGet s.hints.heads e.1 = Result.ok (some e.2)

/-- Flat-aware invariants of the writer's input stores (`RepM` + `Layered.Terms.TermStoreOK` at the
caller), allowing both in-memory (`base.flat = none`) and flat-backed (`base.flat = some _`) tables.
Keeps only genuine input invariants (`wide_masks < 2 ^ 31`) and reuses `Layered.Terms.CellMetaOK`
directly for packed-node metadata. -/
structure WriterStoreOK (input : parse.Input) : Prop where
  packedBound : arenaLen input.t.scope.packed ≤ U32.max
  termStoreWF : Leap.Refinement.Terms.TermStoreWF input.t.scope
  extraBound : arenaLen input.t.scope.extra ≤ U32.max
  levelArgsBound : arenaLen input.t.scope.level_args < 2 ^ 31
  wideMasksBound : arenaLen input.t.scope.wide_masks < 2 ^ 31
  natsBound : arenaLen input.t.scope.nats ≤ U32.max
  strsBound : arenaLen input.t.scope.strs ≤ U32.max
  levelsPos : 0 < arenaLen input.t.u.levels
  levelsBound : arenaLen input.t.u.levels ≤ Usize.max
  levelsWF : Leap.Refinement.Terms.ArenaWF input.t.u.levels
  namesPos : 0 < arenaLen input.env.names
  namesBound : arenaLen input.env.names ≤ Usize.max
  namesLenEq : arenaLen input.env.names = arenaLen input.env.name_keys
  packedUncached : ArenaUncachedMatches input.t.scope.packed
  extraUncached : ArenaUncachedMatches input.t.scope.extra
  levelArgsUncached : ArenaUncachedMatches input.t.scope.level_args
  wideMasksUncached : ArenaUncachedMatches input.t.scope.wide_masks
  natsUncached : ArenaUncachedMatches input.t.scope.nats
  strsUncached : ArenaUncachedMatches input.t.scope.strs
  levelsUncached : ArenaUncachedMatches input.t.u.levels
  namesUncached : ArenaUncachedMatches input.env.names
  nameKeysUncached : ArenaUncachedMatches input.env.name_keys
  writerInput : WriterInputOK input
  declNames : ∀ k d, lookupDeclInMap input.env.decls k = Result.ok (some d) →
    k.val < arenaLen input.env.names
  utf8 : NamesUTF8 input
  nameKeysNodup : ∀ i j k, i < arenaLen input.env.name_keys → j < arenaLen input.env.name_keys →
    arenaCell input.env.name_keys i = some k → arenaCell input.env.name_keys j = some k → i = j
  termDecodes : ∀ (e : U32), e.val < arenaLen input.t.scope.packed →
    ∃ p raw, arenaCell input.t.scope.packed e.val = some p ∧
      RawTermDenotes (termCell input.t.scope) e raw ∧
      raw.LevelsOK (fun l => l.val < arenaLen input.t.u.levels) ∧
      Layered.Terms.CellMetaOK input.t.u.levels input.t.scope e p raw ∧
      (¬ Layered.Terms.inlineFree p < scope_backend.FREE_SAT →
        ∃ f : U32, scope_backend.Storage.free_bound_lookup input.t.scope e = Result.ok (some f) ∧
          127 ≤ f.val ∧ f.val = raw.freeBound)
  freeCanon : ∀ (e : U32) (v : U32), e.val < arenaLen input.t.scope.packed →
    (termCell input.t.scope e.val = some (.Free v) ↔
      scope_backend.Storage.is_canonical_free input.t.scope v e = Result.ok true)
  freeUnique : ∀ (i j : Nat) (v : U32),
    i < arenaLen input.t.scope.packed → j < arenaLen input.t.scope.packed →
    termCell input.t.scope i = some (.Free v) → termCell input.t.scope j = some (.Free v) → i = j
  hintChains : HintChainsOK input.t.scope

/-! ### 4. Bootstrap registry invariants and specification -/

/-- Exact lookup in `input.views.artifacts` (`storage.Map.get` matching `Map::index` in
`encode_bootstrap_registry`). -/
noncomputable def lookupArtifactInMap (m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) (k : U32) :
    Result (Option (alloc.sync.Arc parse.artifact.Installed)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord m k

/-- Convert a list of `Std.U8` to `List UInt8`. -/
def u8ListToUInt8 (bs : List U8) : List UInt8 :=
  bs.map (fun b => UInt8.ofNat b.val)

/-- Installed-module and declaration-ownership invariants of `input` for `sections`
(discharged from `RepViews.artifactsMatch`/`ownersMatch`, `NoUnowned`, `SectionsMatch`, and the level arena's representation). -/
structure BootstrapViewsOK (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) : Prop where
  modulesOK : ∀ (ord : Nat) (hord : ord < sections.val.length),
    let modIdx := (sections.val[ord]'hord).1
    ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8)
      (names : List Nat) (levels : List (Nat × Nat)) (terms : List Nat) (rows : List BootRow),
      lookupArtifactInMap input.views.artifacts modIdx = Result.ok (some inst) ∧
      displayView inst.«name» = some nmStr ∧
      storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 tblBytes.val) =
        some (names, levels, terms, rows) ∧
      (∃ cnt : Usize, storage.packed.MappedArtifactRows.declaration_count inst.rows = Result.ok cnt ∧
        cnt.val = rows.length) ∧
      (∀ (r : Nat) (hr : r < rows.length) (ru : Usize), ru.val = r →
        ∃ k : U32, storage.packed.MappedArtifactRows.declaration inst.rows ru = Result.ok (some k) ∧
          k.val = (rows[r]'hr).name) ∧
      (∀ e ∈ levels, e.2 = 0 →
        ∃ l : U32, l.val = e.1 ∧ Layered.Terms.LevelClosedA (arenaCell input.t.u.levels) l)
  ownersDeclared : ∀ (ord : Nat) (hord : ord < sections.val.length) (inst : parse.artifact.Installed)
      (tblBytes : Slice U8) (names : List Nat) (levels : List (Nat × Nat)) (terms : List Nat)
      (rows : List BootRow),
      lookupArtifactInMap input.views.artifacts (sections.val[ord]'hord).1 = Result.ok (some inst) →
      storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes →
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 tblBytes.val) =
        some (names, levels, terms, rows) →
      ∀ row ∈ rows, ∃ (k : U32) (d : env.Decl),
        k.val = row.name ∧ lookupDeclInMap input.env.decls k = Result.ok (some d)
  ownersUnique : ∀ (o₁ o₂ : Nat) (ho₁ : o₁ < sections.val.length) (ho₂ : o₂ < sections.val.length)
      (i₁ i₂ : parse.artifact.Installed) (tb₁ tb₂ : Slice U8)
      (ns₁ ns₂ : List Nat) (ls₁ ls₂ : List (Nat × Nat)) (ts₁ ts₂ : List Nat)
      (rs₁ rs₂ : List BootRow) (r₁ r₂ : Nat) (hr₁ : r₁ < rs₁.length) (hr₂ : r₂ < rs₂.length),
      lookupArtifactInMap input.views.artifacts (sections.val[o₁]'ho₁).1 = Result.ok (some i₁) →
      lookupArtifactInMap input.views.artifacts (sections.val[o₂]'ho₂).1 = Result.ok (some i₂) →
      storage.packed.MappedArtifactRows.encoded_tables i₁.rows = Result.ok tb₁ →
      storage.packed.MappedArtifactRows.encoded_tables i₂.rows = Result.ok tb₂ →
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 tb₁.val) =
        some (ns₁, ls₁, ts₁, rs₁) →
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 tb₂.val) =
        some (ns₂, ls₂, ts₂, rs₂) →
      (rs₁[r₁]'hr₁).name = (rs₂[r₂]'hr₂).name → o₁ = o₂ ∧ r₁ = r₂
  ownersComplete : ∀ (k : U32) (d : env.Decl),
    lookupDeclInMap input.env.decls k = Result.ok (some d) →
    ∃ (ord : Nat) (hord : ord < sections.val.length) (inst : parse.artifact.Installed)
      (tblBytes : Slice U8) (names : List Nat) (levels : List (Nat × Nat)) (terms : List Nat)
      (rows : List BootRow) (r : Nat) (hr : r < rows.length),
      lookupArtifactInMap input.views.artifacts (sections.val[ord]'hord).1 = Result.ok (some inst) ∧
      storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 tblBytes.val) =
        some (names, levels, terms, rows) ∧
      (rows[r]'hr).name = k.val
  /-- Every level cell that reads lies below the level arena's length. -/
  levelsBelow : ∀ (i : Nat) (u : level_ast.Univ), arenaCell input.t.u.levels i = some u → i < arenaLen input.t.u.levels

/-- The decoded `RegistryProjection` `R` is the exact registry `encode_bootstrap_registry` encodes
from `input`, `sections`, and `toolchain`. -/
structure BootstrapRegistryOf (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) (toolchain : Array U8 32#usize)
    (R : RegistryProjection) : Prop where
  toolchainEq : R.toolchain = u8ListToUInt8 toolchain.val
  identitiesLen : R.identities.length = sections.val.length
  modulesLen : R.modules.length = sections.val.length
  sectionMatch : ∀ (ord : Nat) (hord : ord < sections.val.length),
    let p := sections.val[ord]'hord
    ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8)
      (names : List Nat) (levels : List (Nat × Nat)) (terms : List Nat) (rows : List BootRow),
      lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
      displayView inst.«name» = some nmStr ∧
      storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 tblBytes.val) =
        some (names, levels, terms, rows) ∧
      R.identities[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩ ∧
      R.modules[ord]? = some ⟨nmStr, inst.direct.val.map (·.val), names, levels, terms, rows⟩

/-- Little-endian bytes of a `u32` value. -/
def le32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n / 65536 % 256),
    UInt8.ofNat (n / 16777216 % 256)]

/-- `Writer::count` then the entries of a `u32` table. -/
def encU32Table (xs : List Nat) : List UInt8 := le32 xs.length ++ xs.flatMap le32

/-- `Writer::blob`: a counted byte string. -/
def encBlob (bs : List UInt8) : List UInt8 := le32 bs.length ++ bs

/-- One section's module: its name, its direct dependencies, and its encoded tables. -/
def encModule (nm : List UInt8) (direct : List Nat) (tables : List UInt8) : List UInt8 :=
  encBlob nm ++ encU32Table direct ++ tables

/-- The streamed per-module tail `stream_bootstrap_modules` appends after the registry head. -/
def StreamModulesTail (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) (tailBytes : List U8) : Prop :=
  ∃ modules : List (List UInt8),
    u8ListToUInt8 tailBytes = modules.flatten ∧
    modules.length = sections.val.length ∧
    ∀ (ord : Nat) (hord : ord < sections.val.length),
      let p := sections.val[ord]'hord
      ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
        lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
        displayView inst.«name» = some nmStr ∧
        storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
        modules[ord]? = some (encModule nmStr.toUTF8.toList (inst.direct.val.map (·.val))
          (u8ListToUInt8 tblBytes.val))

/-- Specification of the combined bootstrap registry (`encode_bootstrap_registry_head` followed by
`stream_bootstrap_modules` appending `tailBytes` matching `StreamModulesTail`): under
`BootstrapViewsOK`, the concatenated bytes decode to `R` satisfying `BootstrapRegistryOf`, and for
any `ImageProjection` `V` matching `input`'s levels and ascending declaration table,
`RegistryOwnership V R` and `RegistryLevelsClosed V R` hold. -/
def EncodeBootstrapRegistrySpec : Prop :=
  Leap.Statement.SortUnstableByKeyLaw →
  ∀ (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (toolchain : Array U8 32#usize) (reg : alloc.vec.Vec U8) (tailBytes : List U8),
    BootstrapViewsOK input sections →
    parse.artifact.io.bootstrap.encode_bootstrap_registry_head input sections toolchain = Result.ok (.Ok reg) →
    StreamModulesTail input sections tailBytes →
    ∀ (declCount : Nat),
      (∃ ds : List U32, ds.Nodup ∧ ds.length = declCount ∧
        ∀ k : U32, k ∈ ds ↔ ∃ d, lookupDeclInMap input.env.decls k = Result.ok (some d)) →
      ∃ R : RegistryProjection,
        decodeRegistry (u8ListToUInt8 (reg.val ++ tailBytes)) declCount (arenaLen input.env.names) = some R ∧
        BootstrapRegistryOf input sections toolchain R ∧
        ∀ V : ImageProjection,
          WriterRowsWith input (some R) V.rows →
          V.decls.toList.Pairwise (fun a b => a.name < b.name) →
          (∀ row ∈ V.decls, row.name < 2 ^ 32) → (∀ row ∈ V.decls, (declK row).isSome) →
          RegistryOwnership V R ∧ RegistryLevelsClosed V R

/-! ### 5. Single-base-image coherence & extending-branch invariants -/

/-- Every flat-backed prefix table and packed hint index of `input` shares at most one backing
`flat.Image` `baseOpt`. -/
def SingleBaseImageCoherent (input : parse.Input) (baseOpt : Option (alloc.sync.Arc flat.Image)) : Prop :=
  let arenaMatches {T : Type} (a : verified_arena.Arena T) : Prop :=
    ∀ img n, storage.producer.Arena.image_prefix a = Result.ok (some (img, n)) → baseOpt = some img
  let mapMatches (m : storage.Map U32 (alloc.sync.Arc env.Decl)) : Prop :=
    ∀ img n, storage.producer.Map.image_prefix U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash m = Result.ok (some (img, n)) → baseOpt = some img
  arenaMatches input.t.scope.packed ∧
  arenaMatches input.t.scope.extra ∧
  arenaMatches input.t.scope.level_args ∧
  arenaMatches input.t.scope.wide_masks ∧
  arenaMatches input.t.scope.nats ∧
  arenaMatches input.t.scope.strs ∧
  arenaMatches input.t.u.levels ∧
  arenaMatches input.env.names ∧
  arenaMatches input.env.name_keys ∧
  mapMatches input.env.decls ∧
  ∀ hi, input.t.scope.hints.packed = some hi → baseOpt = some hi.image

/-- Under `SingleBaseImageCoherent`, for EVERY `r : PtrEqReplies` (with zero assumptions on
`Arc::ptr_eq`), `sharedBaseImageReply r input = Result.ok (some img)` forces `baseOpt = some img`. -/
theorem shared_base_image_reply_coherent {input : parse.Input}
    {baseOpt : Option (alloc.sync.Arc flat.Image)}
    {r : PtrEqReplies} {img : alloc.sync.Arc flat.Image}
    (hcoh : SingleBaseImageCoherent input baseOpt)
    (h : sharedBaseImageReply r input = Result.ok (some img)) :
    baseOpt = some img := by
  unfold sharedBaseImageReply at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h
  | some val =>
    unfold imagePrefixAllReply at ho
    obtain ⟨op, hop, ho⟩ := bind_eq_ok ho
    cases op with
    | none => cases Result.ok_injective ho
    | some p =>
      obtain ⟨pimg, np⟩ := p
      rcases r with ⟨re, rl, rw, rn, rs, rh, rlv, rnm, rnk, rd⟩
      have hval : val = pimg := by
        obtain ⟨o1, _, ho⟩ := bind_eq_ok ho; rcases o1 with _ | ⟨_, n1⟩; · cases Result.ok_injective ho
        obtain ⟨o2, _, ho⟩ := bind_eq_ok ho; rcases o2 with _ | ⟨_, n2⟩; · cases Result.ok_injective ho
        obtain ⟨o3, _, ho⟩ := bind_eq_ok ho; rcases o3 with _ | ⟨_, n3⟩; · cases Result.ok_injective ho
        obtain ⟨o4, _, ho⟩ := bind_eq_ok ho; rcases o4 with _ | ⟨_, n4⟩; · cases Result.ok_injective ho
        obtain ⟨o5, _, ho⟩ := bind_eq_ok ho; rcases o5 with _ | ⟨_, n5⟩; · cases Result.ok_injective ho
        cases re; · cases Result.ok_injective ho
        cases rl; · cases Result.ok_injective ho
        cases rw; · cases Result.ok_injective ho
        cases rn; · cases Result.ok_injective ho
        cases rs; · cases Result.ok_injective ho
        dsimp only [↓reduceIte] at ho
        obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨k1, _, ho⟩ := bind_eq_ok ho
        by_cases h1 : np = k1
        · simp only [h1, ↓reduceIte] at ho
          obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨k2, _, ho⟩ := bind_eq_ok ho
          by_cases h2 : n1 = k2
          · simp only [h2, ↓reduceIte] at ho
            obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨k3, _, ho⟩ := bind_eq_ok ho
            by_cases h3 : n2 = k3
            · simp only [h3, ↓reduceIte] at ho
              obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨k4, _, ho⟩ := bind_eq_ok ho
              by_cases h4 : n3 = k4
              · simp only [h4, ↓reduceIte] at ho
                obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨k5, _, ho⟩ := bind_eq_ok ho
                by_cases h5 : n4 = k5
                · simp only [h5, ↓reduceIte] at ho
                  obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨k6, _, ho⟩ := bind_eq_ok ho
                  by_cases h6 : n5 = k6
                  · simp only [h6, ↓reduceIte] at ho
                    obtain ⟨_, _, ho⟩ := bind_eq_ok ho; obtain ⟨b5, _, ho⟩ := bind_eq_ok ho
                    cases b5
                    · cases Result.ok_injective ho
                    · exact (Option.some.inj (Result.ok_injective ho)).symm
                  · simp only [h6, ↓reduceIte] at ho; cases Result.ok_injective ho
                · simp only [h5, ↓reduceIte] at ho; cases Result.ok_injective ho
              · simp only [h4, ↓reduceIte] at ho; cases Result.ok_injective ho
            · simp only [h3, ↓reduceIte] at ho; cases Result.ok_injective ho
          · simp only [h2, ↓reduceIte] at ho; cases Result.ok_injective ho
        · simp only [h1, ↓reduceIte] at ho; cases Result.ok_injective ho
      have himg : img = val := by
        obtain ⟨o1, _, h⟩ := bind_eq_ok h; rcases o1 with _ | ⟨_, m1⟩; · cases Result.ok_injective h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o2, _, h⟩ := bind_eq_ok h
        rcases o2 with _ | ⟨_, m2⟩; · cases Result.ok_injective h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o3, _, h⟩ := bind_eq_ok h
        rcases o3 with _ | ⟨_, m3⟩; · cases Result.ok_injective h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨o4, _, h⟩ := bind_eq_ok h
        rcases o4 with _ | ⟨_, m4⟩; · cases Result.ok_injective h
        cases rlv; · cases Result.ok_injective h
        cases rnm; · cases Result.ok_injective h
        cases rnk; · cases Result.ok_injective h
        cases rd; · cases Result.ok_injective h
        dsimp only [↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨k1, _, h⟩ := bind_eq_ok h
        by_cases h1 : m1 = k1
        · simp only [h1, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨k2, _, h⟩ := bind_eq_ok h
          by_cases h2 : m2 = k2
          · simp only [h2, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨k3, _, h⟩ := bind_eq_ok h
            by_cases h3 : m3 = k3
            · simp only [h3, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨k4, _, h⟩ := bind_eq_ok h
              by_cases h4 : m4 = k4
              · simp only [h4, ↓reduceIte] at h
                exact (Option.some.inj (Result.ok_injective h)).symm
              · simp only [h4, ↓reduceIte] at h; cases Result.ok_injective h
            · simp only [h3, ↓reduceIte] at h; cases Result.ok_injective h
          · simp only [h2, ↓reduceIte] at h; cases Result.ok_injective h
        · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
      rw [himg, hval]
      exact hcoh.1 pimg np hop

/-- Hash-table completeness for `hashes_from_base_table` (`snapshot/encode.rs:168-185`), carried
inductively on every image produced by the encoder: every nonzero slot `e` has `0 < e % 2 ^ 32`,
`id = e % 2 ^ 32 - 1 < keys.size`, high word `e / 2 ^ 32 = hashFn keys[id]`, no duplicate `id`,
and every `id < keys.size` appears in some slot. -/
def BaseHashTableOK {K : Type} (b : ByteArray) (d : Directory) (tableSec : Nat)
    (keys : Array K) (hashFn : K → Nat) : Prop :=
  (∀ s < d.countOf tableSec, ∃ e, u64At b d tableSec s = some e ∧
    (e ≠ 0 →
      0 < e % 2 ^ 32 ∧
      ∃ hlt : e % 2 ^ 32 - 1 < keys.size,
        e / 2 ^ 32 = hashFn (keys[e % 2 ^ 32 - 1]'hlt))) ∧
  (∀ s₁ s₂ e₁ e₂, s₁ < d.countOf tableSec → s₂ < d.countOf tableSec →
    u64At b d tableSec s₁ = some e₁ → u64At b d tableSec s₂ = some e₂ →
    e₁ ≠ 0 → e₂ ≠ 0 → e₁ % 2 ^ 32 = e₂ % 2 ^ 32 → s₁ = s₂) ∧
  (∀ id < keys.size, ∃ s < d.countOf tableSec, ∃ e,
    u64At b d tableSec s = some e ∧ e ≠ 0 ∧ e % 2 ^ 32 = id + 1)

/-- Hint-table monotonicity for `write_hints_extending` (`snapshot/encode.rs:570-601`), carried
inductively on every image produced by the encoder. -/
def BaseHintTableOK (b : ByteArray) (d : Directory) (V : ImageProjection) : Prop :=
  d.countOf HINT_TABLE = hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 ∧
  u32At b d HINT_TABLE 0 = some 0 ∧
  u32At b d HINT_TABLE (hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES)) =
    some (d.countOf HINTS) ∧
  (∀ k, k + 1 < d.countOf HINT_TABLE →
    ∃ lo hi, u32At b d HINT_TABLE k = some lo ∧ u32At b d HINT_TABLE (k + 1) = some hi ∧
      lo ≤ hi ∧ hi ≤ d.countOf HINTS) ∧
  (∃ ids, hintIds b d = some ids ∧
    ∀ id ∈ ids, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome)

/-- Inductive encoder-output invariants carried alongside `Image.decode` so repeated restaging
(extending an image produced by an earlier fresh or extending write) composes directly. -/
def EncoderTablesOK (b : ByteArray) (d : Directory) (V : ImageProjection) : Prop :=
  BaseHashTableOK b d LEVEL_TABLE V.levels levelHash ∧
  BaseHashTableOK b d NAME_TABLE V.keys keyHash ∧
  BaseHashTableOK b d DISPLAY_TABLE V.display strHash ∧
  BaseHintTableOK b d V

/-- Base-image invariants required by the `shared_base_image = some baseImg` extending path
(discharged from the earlier certified writer's postcondition + loader acceptance). -/
structure ExtendingBaseWitness (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) where
  all : Slice U8
  baseFmt : ImageFormat
  baseDir : Directory
  baseV : ImageProjection
  loaded : Loaded all baseDir baseImg
  decoded : decodeProjection baseFmt (bytesOf all) = some baseV
  derived : DerivedAgree baseFmt (bytesOf all) baseV
  tables : EncoderTablesOK (bytesOf all) baseDir baseV
  packedLe : baseDir.countOf PACKED_NODES ≤ arenaLen input.t.scope.packed
  extraLe : baseDir.countOf EXTRA ≤ arenaLen input.t.scope.extra
  levelArgsLe : baseDir.countOf LEVEL_ARGS ≤ arenaLen input.t.scope.level_args
  wideMasksLe : baseDir.countOf WIDE_MASKS ≤ arenaLen input.t.scope.wide_masks
  natsLe : baseDir.countOf NATS ≤ arenaLen input.t.scope.nats
  strsLe : baseDir.countOf STRS ≤ arenaLen input.t.scope.strs
  levelsLe : baseDir.countOf LEVELS ≤ arenaLen input.t.u.levels
  namesLe : baseDir.countOf NAMES ≤ arenaLen input.env.names
  prefixKeys : ∀ (i : Nat) (hi : i < baseV.keys.size),
    (arenaCell input.env.name_keys i).bind keyView = some (baseV.keys[i]'hi)
  prefixDisplay : ∀ (i : Nat) (hi : i < baseV.display.size),
    (arenaCell input.env.names i).bind displayView = some (baseV.display[i]'hi)
  prefixLevels : ∀ (i : Nat) (hi : i < baseV.levels.size),
    (arenaCell input.t.u.levels i).map levelView = some (baseV.levels[i]'hi)
  prefixNodes : ∀ (i : Nat) (hi : i < baseV.nodes.size),
    (termCell input.t.scope i).bind nodeView = some (baseV.nodes[i]'hi)
  prefixPacked : ∀ i < baseDir.countOf PACKED_NODES, ∀ (p : scope_backend.PackedNode) (rw : Array U32 4#usize),
    arenaCell input.t.scope.packed i = some p → scope_backend.PackedNode.to_raw_words p = Result.ok rw →
    record (bytesOf all) baseDir PACKED_NODES 4 i = some (wordsN rw.val)
  prefixExtra : ∀ i < baseDir.countOf EXTRA, ∀ pair : Array U32 2#usize,
    arenaCell input.t.scope.extra i = some pair → record (bytesOf all) baseDir EXTRA 2 i = some (wordsN pair.val)
  prefixLevelArgs : ∀ i < baseDir.countOf LEVEL_ARGS, ∀ w : U32,
    arenaCell input.t.scope.level_args i = some w → u32At (bytesOf all) baseDir LEVEL_ARGS i = some w.val
  prefixWideMasks : ∀ i < baseDir.countOf WIDE_MASKS, ∀ w : U64,
    arenaCell input.t.scope.wide_masks i = some w → u64At (bytesOf all) baseDir WIDE_MASKS i = some w.val
  prefixNats : ∀ i < baseDir.countOf NATS, ∀ n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint,
    arenaCell input.t.scope.nats i = some n → decodeNat (bytesOf all) baseDir i = some n.val
  prefixStrs : ∀ i < baseDir.countOf STRS, ∀ s : alloc.sync.Arc String,
    arenaCell input.t.scope.strs i = some s → decodeStr (bytesOf all) baseDir i = some s
  declsFlat : ∃ fa, input.env.decls.flat = some fa ∧
    fa.entries.len.val = baseDir.countOf DECLS ∧
    ∀ (bi : Usize) (hbi : bi.val < baseV.decls.size),
      ∃ k d, k.val = (baseV.decls[bi.val]'hbi).name ∧
        declK (baseV.decls[bi.val]'hbi) = some d ∧
        BaseUncached DeclInst fa.entries bi (k, d)

/-- Prop wrapper for `ExtendingBaseWitness`. -/
def ExtendingBaseOK (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) : Prop :=
  Nonempty (ExtendingBaseWitness input baseImg)

/-- Exact physical section-count, term-arena record, and bootstrap-payload agreement between
`input` and a written image `(b, dir)`. Discharged directly from
the fresh and extending section assemblies so `from_image_sim` recovers all auxiliary term arena
cells (`TermsCellsEq`), `TermStoreWF.{extraLe, natsLe, strsLe}`, `ExtendingBaseWitness`, and
`flat.Image.bootstrap`. -/
structure WriterSectionsAgree (input : parse.Input) (b : ByteArray) (dir : Directory)
    (boot : List UInt8) : Prop where
  countPacked : dir.countOf PACKED_NODES = arenaLen input.t.scope.packed
  countExtra : dir.countOf EXTRA = arenaLen input.t.scope.extra
  countLevelArgs : dir.countOf LEVEL_ARGS = arenaLen input.t.scope.level_args
  countWideMasks : dir.countOf WIDE_MASKS = arenaLen input.t.scope.wide_masks
  countNats : dir.countOf NATS = arenaLen input.t.scope.nats
  countStrs : dir.countOf STRS = arenaLen input.t.scope.strs
  countLevels : dir.countOf LEVELS = arenaLen input.t.u.levels
  countNames : dir.countOf NAMES = arenaLen input.env.names
  packed : ∀ i < arenaLen input.t.scope.packed, ∀ (p : scope_backend.PackedNode) (rw : Array U32 4#usize),
    arenaCell input.t.scope.packed i = some p → scope_backend.PackedNode.to_raw_words p = Result.ok rw →
    record b dir PACKED_NODES 4 i = some (wordsN rw.val)
  extra : ∀ i < arenaLen input.t.scope.extra, ∀ pair : Array U32 2#usize,
    arenaCell input.t.scope.extra i = some pair → record b dir EXTRA 2 i = some (wordsN pair.val)
  levelArgs : ∀ i < arenaLen input.t.scope.level_args, ∀ w : U32,
    arenaCell input.t.scope.level_args i = some w → u32At b dir LEVEL_ARGS i = some w.val
  wideMasks : ∀ i < arenaLen input.t.scope.wide_masks, ∀ w : U64,
    arenaCell input.t.scope.wide_masks i = some w → u64At b dir WIDE_MASKS i = some w.val
  nats : ∀ i < arenaLen input.t.scope.nats, ∀ n : alloc.sync.Arc _root_.num_bigint.biguint.BigUint,
    arenaCell input.t.scope.nats i = some n → decodeNat b dir i = some n.val
  strs : ∀ i < arenaLen input.t.scope.strs, ∀ s : alloc.sync.Arc String,
    arenaCell input.t.scope.strs i = some s → decodeStr b dir i = some s
  bootstrap : sectionBytes b dir BOOTSTRAP = some boot

/-! ### 6. Modular encoder specifications -/

/-- Branch-level specification of `encodeBody` for `base_img = none` (fresh branch) over any
`bootstrap` prefix slice, streamed `sections`, and expected `reg : Option RegistryProjection`. -/
def FreshWriterDecodes : Prop :=
  Leap.Statement.SortUnstableByKeyLaw →
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (bootstrap : Slice U8)
    (sections : Slice (U32 × Array U8 32#usize)) (tailBytes : List U8) (source : U64 × U64)
    (w0 w : W) (val : flat.writer.Writer W) {fp : U64} (boot : Bool)
    (reg : Option RegistryProjection),
    SinkFollows wi si abs →
    _root_.flat.fingerprint = Result.ok fp →
    WriterStoreOK input →
    flat.writer.Writer.new wi si w0 = Result.ok (.Ok val) →
    encodeBody wi si input bootstrap sections source val none = Result.ok (.Ok w) →
    (∀ (x19 x20 : flat.writer.Writer W) d19 c19,
      WriterAt abs x19 d19 c19 →
      parse.artifact.io.bootstrap.stream_bootstrap_modules wi si x19 input sections = Result.ok (.Ok (), x20) →
      ∃ dF cF, WriterAt abs x20 dF cF ∧
        ∀ j, secView dF cF j =
          if j = flat.BOOTSTRAP.val - 1 then secView d19 c19 j ++ tailBytes else secView d19 c19 j) →
    (∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)) →
    (match boot, reg with
      | false, none => bootstrap.val ++ tailBytes = []
      | true, some R =>
        ∀ (d : Directory) (V : ImageProjection),
          loadDirectory (formatOfWith true source fp) (bytesOfL (abs w).bytes) = .ok d →
          WriterRowsWith input (some R) V.rows →
          V.decls.toList.Pairwise (fun a b => a.name < b.name) →
          d.countOf DECLS = V.decls.size → d.countOf NAMES = V.display.size →
          (∀ row ∈ V.decls, row.name < 2 ^ 32) → (∀ row ∈ V.decls, (declK row).isSome) →
          decodeRegistry (u8ListToUInt8 (bootstrap.val ++ tailBytes)) (d.countOf DECLS) (d.countOf NAMES) = some R ∧
          RegistryOwnership V R ∧ RegistryLevelsClosed V R
      | _, _ => False) →
    ∃ d V,
      loadDirectory (formatOfWith boot source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      decodeProjection (formatOfWith boot source fp) (bytesOfL (abs w).bytes) = some V ∧
      DerivedAgree (formatOfWith boot source fp) (bytesOfL (abs w).bytes) V ∧
      EncoderTablesOK (bytesOfL (abs w).bytes) d V ∧
      WriterRowsWith input reg V.rows ∧
      WriterSectionsAgree input (bytesOfL (abs w).bytes) d (u8ListToUInt8 (bootstrap.val ++ tailBytes))

/-- Branch-level specification of `encodeBody` for `base_img = some baseImg` (extending branch) over
any `bootstrap` prefix slice, streamed `sections`, and expected `reg : Option RegistryProjection`. -/
def ExtendingWriterDecodes : Prop :=
  Leap.Statement.SortUnstableByKeyLaw → Leap.Statement.SortUnstableByLaw →
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → FileSink)
    (input : parse.Input) (baseImg : alloc.sync.Arc flat.Image) (bootstrap : Slice U8)
    (sections : Slice (U32 × Array U8 32#usize)) (tailBytes : List U8)
    (source : U64 × U64) (w0 w : W) (val : flat.writer.Writer W) {fp : U64} (boot : Bool)
    (reg : Option RegistryProjection),
    SinkFollows wi si abs →
    _root_.flat.fingerprint = Result.ok fp →
    WriterStoreOK input →
    ExtendingBaseOK input baseImg →
    flat.writer.Writer.new wi si w0 = Result.ok (.Ok val) →
    encodeBody wi si input bootstrap sections source val (some baseImg) = Result.ok (.Ok w) →
    (∀ (x19 x20 : flat.writer.Writer W) d19 c19,
      WriterAt abs x19 d19 c19 →
      parse.artifact.io.bootstrap.stream_bootstrap_modules wi si x19 input sections = Result.ok (.Ok (), x20) →
      ∃ dF cF, WriterAt abs x20 dF cF ∧
        ∀ j, secView dF cF j =
          if j = flat.BOOTSTRAP.val - 1 then secView d19 c19 j ++ tailBytes else secView d19 c19 j) →
    (∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp source c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)) →
    (match boot, reg with
      | false, none => bootstrap.val ++ tailBytes = []
      | true, some R =>
        ∀ (d : Directory) (V : ImageProjection),
          loadDirectory (formatOfWith true source fp) (bytesOfL (abs w).bytes) = .ok d →
          WriterRowsWith input (some R) V.rows →
          V.decls.toList.Pairwise (fun a b => a.name < b.name) →
          d.countOf DECLS = V.decls.size → d.countOf NAMES = V.display.size →
          (∀ row ∈ V.decls, row.name < 2 ^ 32) → (∀ row ∈ V.decls, (declK row).isSome) →
          decodeRegistry (u8ListToUInt8 (bootstrap.val ++ tailBytes)) (d.countOf DECLS) (d.countOf NAMES) = some R ∧
          RegistryOwnership V R ∧ RegistryLevelsClosed V R
      | _, _ => False) →
    ∃ d V,
      loadDirectory (formatOfWith boot source fp) (bytesOfL (abs w).bytes) = .ok d ∧
      decodeProjection (formatOfWith boot source fp) (bytesOfL (abs w).bytes) = some V ∧
      DerivedAgree (formatOfWith boot source fp) (bytesOfL (abs w).bytes) V ∧
      EncoderTablesOK (bytesOfL (abs w).bytes) d V ∧
      WriterRowsWith input reg V.rows ∧
      WriterSectionsAgree input (bytesOfL (abs w).bytes) d (u8ListToUInt8 (bootstrap.val ++ tailBytes))

/-- Top-level `snapshot::write_bootstrap` pipeline theorem (`encode_bootstrap_registry_head`
followed by `encodeReply r` streaming `sections` at `snapshot.BOOTSTRAP_SOURCE`), covering BOTH
fresh and extending branches, universally quantified over all `PtrEqReplies`, carrying
`EncoderTablesOK` inductively. -/
def WriteBootstrapDecodes : Prop :=
  Leap.Statement.SortUnstableByKeyLaw → Leap.Statement.SortUnstableByLaw →
  ∀ {W : Type} (r : PtrEqReplies) (wi : core.io.write.Write W) (si : core.io.seek.Seek W)
    (abs : W → FileSink) (input : parse.Input)
    (sections : Slice (U32 × Array U8 32#usize)) (toolchain : Array U8 32#usize)
    (reg : alloc.vec.Vec U8) (w0 w : W) {fp : U64},
    SinkFollows wi si abs →
    _root_.flat.fingerprint = Result.ok fp →
    WriterStoreOK input →
    BootstrapViewsOK input sections →
    (∃ baseOpt, SingleBaseImageCoherent input baseOpt ∧
      ∀ img, baseOpt = some img → ExtendingBaseOK input img) →
    parse.artifact.io.bootstrap.encode_bootstrap_registry_head input sections toolchain = Result.ok (.Ok reg) →
    encodeReply r wi si input (alloc.vec.Vec.deref reg) sections snapshot.BOOTSTRAP_SOURCE w0 = Result.ok (.Ok w) →
    (∀ (c : U64) secs, secs.length = 20 → (abs w).bytes = streamOf fp snapshot.BOOTSTRAP_SOURCE c secs →
      DirChecks (streamDir c.val secs) (bytesOfL (abs w).bytes)) →
    ∃ d V R, ∃ tailBytes : List U8,
      loadDirectory (formatOfWith true snapshot.BOOTSTRAP_SOURCE fp) (bytesOfL (abs w).bytes) = .ok d ∧
      decodeProjection (formatOfWith true snapshot.BOOTSTRAP_SOURCE fp) (bytesOfL (abs w).bytes) = some V ∧
      DerivedAgree (formatOfWith true snapshot.BOOTSTRAP_SOURCE fp) (bytesOfL (abs w).bytes) V ∧
      Leap.Image.decode (formatOfWith true snapshot.BOOTSTRAP_SOURCE fp) (bytesOfL (abs w).bytes) = some V.rows ∧
      EncoderTablesOK (bytesOfL (abs w).bytes) d V ∧
      WriterRowsWith input (some R) V.rows ∧
      WriterSectionsAgree input (bytesOfL (abs w).bytes) d (u8ListToUInt8 (reg.val ++ tailBytes)) ∧
      BootstrapRegistryOf input sections toolchain R ∧
      StreamModulesTail input sections tailBytes

end Layered.Check
