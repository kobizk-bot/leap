import Layered.Stateful.Module
import Layered.Stateful.DagTypes
import Layered.Check.WriterDecodes
import LeapRefinement.Transfer.Twin.BootstrapWrite
import LeapRefinement.Host.ReadsWithin
import LeapRefinement.Host.Twin.Reads
import LeapRefinement.Host.Twin.Reads.Sites
import LeapRefinement.Host.Twin.Bodies.L000_8
import LeapRefinement.Host.Twin.Bodies.L000_11
import LeapRefinement.Host.Twin.Bodies.L001_6
import LeapRefinement.Host.Twin.Bodies.L001_7
import LeapRefinement.Host.Twin.Bodies.L002_6
import LeapRefinement.Host.Twin.Bodies.L003_7
import LeapRefinement.Host.Twin.Bodies.L006_4
import LeapRefinement.Host.ReadsCores

/-!
# Bootstrap snapshot writer simulation (`snapshot.write_bootstrap`)

Bridges the generated Twin body `Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap` under
`SimpleReplies` to `Layered.Stateful.WriteBootstrapBytes` and `Model.NoUnowned` /
`Model.SectionsMatch` (`encode_bootstrap_registry_sim`), closing the `.writeBootstrap` arm of
`Layered.Stateful.dag_step_local_simple`.
-/

namespace Layered.Stateful.WriteBootstrap

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Generated Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Layered.Check Layered.Sim Leap.Refinement.Terms

/-! ### 0. Reply-state threading, stateless sites, and `ByteBuf` / `Sink` correspondence -/

/-- Pure sites whose `ReplyOK` rule leaves `ReplyState` unchanged (`σ' = σ`). -/
def statelessPureSite : PureSite → Bool
  | .vecCapacity _ | .mapCapacity _ | .storeSize | .claimRange | .claimQueueNew
  | .bufNew | .stagingLockNew | .stagingLock | .stagingUnlock | .mappedAligned
  | .arcGetMut _ | .arcStrongCount _ | .arcPtrEqImage
  | .pagesNew _ | .pagesGet _ | .pagesTrim _ | .pagesShare _ | .pagesRenewed _
  | .pagesBytes _ | .pagesIsShared _
  | .limitsDeclaring | .cancelNever | .cancelPoll | .idleMutexNew => true
  | .nextCheckpoint | .checkersRun | .handleWait | .catchWorker _
  | .stagedCreate | .bufWriteAll | .bufStreamPosition | .bufSeek | .bufFlush
  | .bufIntoInner | .fileSyncAll | .fsRename | .fsRemoveFile => false

/-- Pure sites whose `ReplyOK` rule leaves `ReplyState.draws` unchanged (`σ'.draws = σ.draws`). -/
def noDrawPureSite : PureSite → Bool
  | .nextCheckpoint | .checkersRun | .handleWait | .catchWorker _ => false
  | _ => true

private theorem replyOK_stateless {own : Option InputId} {σ σ' : ReplyState}
    {r : ReplyAt pureSignature}
    (hs : statelessPureSite r.site = true)
    (h : ReplyOK pureClosures own σ r σ') : σ' = σ := by
  cases h <;> first | rfl | simp [statelessPureSite] at hs

private theorem replyOK_noDraws {own : Option InputId} {σ σ' : ReplyState}
    {r : ReplyAt pureSignature}
    (hs : noDrawPureSite r.site = true)
    (h : ReplyOK pureClosures own σ r σ') : σ'.draws = σ.draws := by
  cases h with
  | stagedCreateErr hf | bufWriteAll hf | bufStreamPosition hf | bufSeek hf
  | bufFlush hf | bufIntoInner hf | fileSyncAll hf | renameErr hf | removeFileErr hf =>
    exact hf.1
  | drawSome | runOk | waitLost | waitOk | catchOk =>
    simp [noDrawPureSite] at hs
  | _ => rfl

private theorem simpleReplies_append_split {own : Option InputId} {σ σ' : ReplyState}
    {u rest : Cursor pureSignature}
    (h : SimpleReplies pureClosures own σ (u ++ rest) σ') :
    ∃ σ₁, SimpleReplies pureClosures own σ u σ₁ ∧ SimpleReplies pureClosures own σ₁ rest σ' := by
  induction u generalizing σ with
  | nil => exact ⟨σ, .nil, h⟩
  | cons r u ih =>
    cases h with
    | cons hr hrest =>
      obtain ⟨σ₁, hu, htail⟩ := ih hrest
      exact ⟨σ₁, .cons hr hu, htail⟩

private theorem simpleReplies_stateless_eq {own : Option InputId} {σ σ' : ReplyState}
    {u : Cursor pureSignature}
    (hs : ∀ r ∈ u, statelessPureSite r.site = true)
    (h : SimpleReplies pureClosures own σ u σ') : σ' = σ := by
  induction u generalizing σ with
  | nil => cases h; rfl
  | cons r u ih =>
    cases h with
    | cons hr hrest =>
      have h1 := replyOK_stateless (hs _ (List.mem_cons_self ..)) hr
      subst h1
      exact ih (fun r' hr' => hs r' (List.mem_cons_of_mem _ hr')) hrest

private theorem simpleReplies_noDraws_eq {own : Option InputId} {σ σ' : ReplyState}
    {u : Cursor pureSignature}
    (hs : ∀ r ∈ u, noDrawPureSite r.site = true)
    (h : SimpleReplies pureClosures own σ u σ') : σ'.draws = σ.draws := by
  induction u generalizing σ with
  | nil => cases h; rfl
  | cons r u ih =>
    cases h with
    | cons hr hrest =>
      exact (ih (fun r' hr' => hs r' (List.mem_cons_of_mem _ hr')) hrest).trans
        (replyOK_noDraws (hs _ (List.mem_cons_self ..)) hr)

private theorem simpleReplies_after_stateless {α : Type} {own : Option InputId}
    {σ σ_end : ReplyState} {b : Body pureSignature α} {q rest : Cursor pureSignature} {res : α}
    (hw : b.ReadsWithin (fun s => statelessPureSite s = true))
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hrun : b.eval b.entry q = .ok (res, rest)) :
    SimpleReplies pureClosures own σ rest σ_end := by
  obtain ⟨pre, rfl, hpre⟩ := hw.eval_consumed hrun
  obtain ⟨σ₁, h1, h2⟩ := simpleReplies_append_split hrel
  have heq := simpleReplies_stateless_eq hpre h1
  subst heq
  exact h2

theorem write_bootstrap_noDraws {own : Option InputId} {σ σ' : ReplyState}
    {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (U32 × Array U8 32#usize)} {tc : Array U8 32#usize}
    {q : Cursor pureSignature} {out : core.result.Result Unit core.io.error.Error}
    (hrel : SimpleReplies pureClosures own σ q σ')
    (hrun : (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry q = .ok (out, [])) :
    σ'.draws = σ.draws := by
  have hw : (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).ReadsWithin
      (fun s => noDrawPureSite s = true) := by reads_within
  obtain ⟨pre, hq, hpre⟩ := hw.eval_consumed hrun
  rw [List.append_nil] at hq
  subst hq
  exact simpleReplies_noDraws_eq hpre hrel

/-- Arbitrary `core.io.error.Error` value for `ByteBuf.writeInst` / `ByteBuf.seekInst` (unused on
`.Ok` paths; already in the kernel's `flat.writer.Writer.new` dependency cone). -/
noncomputable def defaultIoErr : core.io.error.Error :=
  flat.invalidDataError (toStr "")

/-- Convert a `PureHost.Sink` into the matching `ByteBuf`. -/
def byteBufOfSink (s : Sink) : ByteBuf :=
  ⟨MultiProcess.bytesOfU8List s.bytes, s.pos⟩

/-- Build the `flat.writer.Writer ByteBuf` matching a `BufWriter`-backed `Writer` at sink `s`. -/
def writerOfSink (w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
    (s : Sink) : flat.writer.Writer ByteBuf :=
  { w := byteBufOfSink s, current := w.current, lens := w.lens }

private theorem u8OfUInt8_ofNat_u8 (b : U8) : MultiProcess.u8OfUInt8 (UInt8.ofNat b.val) = b := by
  unfold MultiProcess.u8OfUInt8
  apply UScalar.eq_of_val_eq
  change (UInt8.ofNat b.val).toNat = b.val
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]

private theorem uint8_ofNat_u8OfUInt8 (b : UInt8) : UInt8.ofNat (MultiProcess.u8OfUInt8 b).val = b := by
  unfold MultiProcess.u8OfUInt8
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt b.toBitVec.isLt

private theorem bytesOfU8List_map_u8OfUInt8 (bs : List UInt8) :
    MultiProcess.bytesOfU8List (bs.map MultiProcess.u8OfUInt8) = bs := by
  simp only [MultiProcess.bytesOfU8List, List.map_map]
  change List.map (fun b => UInt8.ofNat (MultiProcess.u8OfUInt8 b).val) bs = bs
  simp [uint8_ofNat_u8OfUInt8]

private theorem byteBufOfSink_write (s : Sink) (bs : List U8) :
    (byteBufOfSink s).writeBytes (MultiProcess.bytesOfU8List bs) = byteBufOfSink (s.write bs) := by
  cases bs with
  | nil => simp [byteBufOfSink, ByteBuf.writeBytes, Sink.write, MultiProcess.bytesOfU8List]
  | cons b tl =>
    unfold byteBufOfSink ByteBuf.writeBytes Sink.write MultiProcess.bytesOfU8List
    simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_map, List.map_append, List.map_take, List.map_drop,
      List.map_replicate, show UInt8.ofNat (0#u8).val = 0 from rfl]

private theorem sink_write_pos (s : Sink) (bs : List U8) :
    (s.write bs).pos = s.pos + bs.length := by
  cases bs <;> simp [Sink.write]

private theorem usize_max_le_u64_max : Usize.max ≤ U64.max := by
  cases System.Platform.numBits_eq with
  | inl h32 => simp only [Usize.max, U64.max, Usize.numBits, U64.numBits, UScalarTy.numBits, h32]; decide
  | inr h64 => simp only [Usize.max, U64.max, Usize.numBits, U64.numBits, UScalarTy.numBits, h64]; decide

private theorem u64_ofNat_eq {n : Nat} (h : n ≤ U64.max) :
    (⟨BitVec.ofNat 64 n⟩ : U64).val = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]
  have hlt : n < 2 ^ 64 := Nat.lt_of_le_of_lt h (by simp only [U64.max, U64.numBits, UScalarTy.numBits]; decide)
  exact Nat.mod_eq_of_lt hlt

private theorem body_bind_read_ok {β : Type} {k : pureSignature.Site} {arg : pureSignature.Arg k}
    {g : pureSignature.Reply k → Body pureSignature β} {q rest : Cursor pureSignature} {y : β}
    (h : ((Body.read (σ := pureSignature) k arg).bind g).eval
      ((Body.read (σ := pureSignature) k arg).bind g).entry q = .ok (y, rest)) :
    ∃ v t mid, q = ⟨k, arg, v, t⟩ :: mid ∧ (g v).eval (g v).entry mid = .ok (y, rest) := by
  obtain ⟨v, mid, hr, h2⟩ := body_bind_ok h
  obtain ⟨t, hq⟩ := body_read_ok hr
  exact ⟨v, t, mid, hq, h2⟩

private theorem mbody_bind_read_ok {I : Type} {In Out : I → Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {β : Type}
    {k : pureSignature.Site} {arg : pureSignature.Arg k}
    {g : pureSignature.Reply k → MBody pureSignature I In Out β}
    {q rest : Cursor pureSignature} {y : β}
    (h : ((MBody.ofBody (Body.read (σ := pureSignature) k arg)).bind g).evalWith cc
      ((MBody.ofBody (Body.read (σ := pureSignature) k arg)).bind g).entry q = .ok (y, rest)) :
    ∃ v t mid, q = ⟨k, arg, v, t⟩ :: mid ∧ (g v).evalWith cc (g v).entry mid = .ok (y, rest) := by
  obtain ⟨v, mid, hr, h2⟩ := bind_body_ok h
  obtain ⟨t, hq⟩ := body_read_ok hr
  exact ⟨v, t, mid, hq, h2⟩

private theorem result_fail_ne_ok {α : Type} {e : Error} {a : α} (h : Result.fail e = Result.ok a) : False := by
  simp at h

private theorem byteBuf_stream_position (ioErr : core.io.error.Error) (s : Sink) (h : s.pos ≤ U64.max) :
    (ByteBuf.seekInst ioErr).stream_position (byteBufOfSink s) =
      .ok (.Ok ⟨BitVec.ofNat 64 s.pos⟩, byteBufOfSink s) := by
  simp [ByteBuf.seekInst, byteBufOfSink, h]

private theorem byteBuf_seek_start (ioErr : core.io.error.Error) (s : Sink) (n : U64) :
    (ByteBuf.seekInst ioErr).seek' (byteBufOfSink s) (.Start n) =
      .ok (.Ok ⟨BitVec.ofNat 64 n.val⟩, byteBufOfSink { s with pos := n.val }) := by
  have hb : 0 ≤ (n.val : Int) ∧ (n.val : Int) ≤ (U64.max : Int) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by scalar_tac)⟩
  simp [ByteBuf.seekInst, byteBufOfSink, hb]

private theorem byteBuf_write_all (ioErr : core.io.error.Error) (s : Sink) (sl : Slice U8)
    (h : s.pos + sl.val.length ≤ U64.max) :
    (ByteBuf.writeInst ioErr).write_all (byteBufOfSink s) sl =
      .ok (.Ok (), byteBufOfSink (s.write sl.val)) := by
  have h' : (byteBufOfSink s).pos + (MultiProcess.bytesOfU8List sl.val).length ≤ U64.max := by
    simpa [byteBufOfSink, MultiProcess.bytesOfU8List] using h
  simp [ByteBuf.writeInst, h', byteBufOfSink_write]

private theorem byteBuf_flush (ioErr : core.io.error.Error) (s : Sink) :
    (ByteBuf.writeInst ioErr).flush (byteBufOfSink s) = .ok (.Ok (), byteBufOfSink s) := rfl

/-! ### 1. `shared_base_image` reply-parametric transfer -/

private theorem image_prefix_all_closure_reply {own : Option InputId} {σ σ_end : ReplyState}
    {img : alloc.sync.Arc flat.Image} {hi : alloc.sync.Arc hint_index.HintIndex}
    {q rest : Cursor pureSignature} {b : Bool}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hrun : (Twin.Body.Kernel.scope_backend.Storage.image_prefix_all.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcHintIndexBool.call_once
      img hi).eval
      (Twin.Body.Kernel.scope_backend.Storage.image_prefix_all.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcHintIndexBool.call_once
      img hi).entry q = .ok (b, rest)) :
    (∃ a, hint_index.HintIndex.impl.image (alloc.sync.Arc.deref hi) = .ok a) ∧
    SimpleReplies pureClosures own σ rest σ_end := by
  rw [Twin.Body.Kernel.scope_backend.Storage.image_prefix_all.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcHintIndexBool.call_once.eq_body] at hrun
  obtain ⟨hi1, hhi1, hrun1⟩ := body_bind_lift_ok hrun
  obtain ⟨a, ha, hrun2⟩ := body_bind_lift_ok hrun1
  obtain ⟨t, rfl⟩ := body_read_ok hrun2
  cases hrel with
  | cons hr htail =>
    have heq := replyOK_stateless (by rfl) hr
    subst heq
    have hhiEq : hi1 = alloc.sync.Arc.deref hi := (Result.ok_injective hhi1).symm
    subst hhiEq
    exact ⟨⟨a, ha⟩, htail⟩

private theorem image_prefix_all_reply {own : Option InputId} {σ σ_end : ReplyState}
    {sc : scope_backend.Storage} {q rest : Cursor pureSignature}
    {res : Option (alloc.sync.Arc flat.Image)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hrun : (Twin.Body.Kernel.scope_backend.Storage.image_prefix_all sc).eval
      (Twin.Body.Kernel.scope_backend.Storage.image_prefix_all sc).entry q = .ok (res, rest)) :
    (∃ b_e b_la b_wm b_n b_s b_h,
      ∀ b_lv b_nm b_nk b_d,
        imagePrefixAllReply ⟨b_e, b_la, b_wm, b_n, b_s, b_h, b_lv, b_nm, b_nk, b_d⟩ sc = .ok res) ∧
    SimpleReplies pureClosures own σ rest σ_end := by
  rw [Twin.Body.Kernel.scope_backend.Storage.image_prefix_all.eq_body] at hrun
  obtain ⟨o0, ho0, hrun⟩ := body_bind_lift_ok hrun
  cases o0 with
  | none =>
    obtain ⟨hr, rfl⟩ := body_lift_ok hrun
    cases Result.ok_injective hr
    exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
      unfold imagePrefixAllReply; simp [ho0]⟩, hrel⟩
  | some p0 =>
    rcases p0 with ⟨img, n_packed⟩
    obtain ⟨o1, ho1, hrun⟩ := body_bind_lift_ok hrun
    cases o1 with
    | none =>
      obtain ⟨hr, rfl⟩ := body_lift_ok hrun
      cases Result.ok_injective hr
      exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
        unfold imagePrefixAllReply; simp [ho0, ho1]⟩, hrel⟩
    | some p1 =>
      rcases p1 with ⟨e_img, n_extra⟩
      obtain ⟨o2, ho2, hrun⟩ := body_bind_lift_ok hrun
      cases o2 with
      | none =>
        obtain ⟨hr, rfl⟩ := body_lift_ok hrun
        cases Result.ok_injective hr
        exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
          unfold imagePrefixAllReply; simp [ho0, ho1, ho2]⟩, hrel⟩
      | some p2 =>
        rcases p2 with ⟨la_img, n_la⟩
        obtain ⟨o3, ho3, hrun⟩ := body_bind_lift_ok hrun
        cases o3 with
        | none =>
          obtain ⟨hr, rfl⟩ := body_lift_ok hrun
          cases Result.ok_injective hr
          exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
            unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3]⟩, hrel⟩
        | some p3 =>
          rcases p3 with ⟨wm_img, n_wm⟩
          obtain ⟨o4, ho4, hrun⟩ := body_bind_lift_ok hrun
          cases o4 with
          | none =>
            obtain ⟨hr, rfl⟩ := body_lift_ok hrun
            cases Result.ok_injective hr
            exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
              unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4]⟩, hrel⟩
          | some p4 =>
            rcases p4 with ⟨nat_img, n_nats⟩
            obtain ⟨o5, ho5, hrun⟩ := body_bind_lift_ok hrun
            cases o5 with
            | none =>
              obtain ⟨hr, rfl⟩ := body_lift_ok hrun
              cases Result.ok_injective hr
              exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
                unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4, ho5]⟩, hrel⟩
            | some p5 =>
              rcases p5 with ⟨str_img, n_strs⟩
              obtain ⟨b0, _, q1, hq1, hrun⟩ := body_bind_read_ok hrun
              rw [hq1] at hrel
              cases hrel with | cons hr0 hrel =>
              cases replyOK_stateless (by rfl) hr0
              cases b0 with
              | false =>
                rw [body_dite_neg (by decide)] at hrun
                obtain ⟨hr, hq⟩ := body_lift_ok hrun
                rw [← hq] at hrel
                cases Result.ok_injective hr
                exact ⟨⟨false, false, false, false, false, false, fun _ _ _ _ => by
                  unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4, ho5]⟩, hrel⟩
              | true =>
                rw [body_dite_pos rfl] at hrun
                obtain ⟨b1, _, q2, hq2, hrun⟩ := body_bind_read_ok hrun
                rw [hq2] at hrel
                cases hrel with | cons hr1 hrel =>
                cases replyOK_stateless (by rfl) hr1
                cases b1 with
                | false =>
                  rw [body_dite_neg (by decide)] at hrun
                  obtain ⟨hr, hq⟩ := body_lift_ok hrun
                  rw [← hq] at hrel
                  cases Result.ok_injective hr
                  exact ⟨⟨true, false, false, false, false, false, fun _ _ _ _ => by
                    unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4, ho5]⟩, hrel⟩
                | true =>
                  rw [body_dite_pos rfl] at hrun
                  obtain ⟨b2, _, q3, hq3, hrun⟩ := body_bind_read_ok hrun
                  rw [hq3] at hrel
                  cases hrel with | cons hr2 hrel =>
                  cases replyOK_stateless (by rfl) hr2
                  cases b2 with
                  | false =>
                    rw [body_dite_neg (by decide)] at hrun
                    obtain ⟨hr, hq⟩ := body_lift_ok hrun
                    rw [← hq] at hrel
                    cases Result.ok_injective hr
                    exact ⟨⟨true, true, false, false, false, false, fun _ _ _ _ => by
                      unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4, ho5]⟩, hrel⟩
                  | true =>
                    rw [body_dite_pos rfl] at hrun
                    obtain ⟨b3, _, q4, hq4, hrun⟩ := body_bind_read_ok hrun
                    rw [hq4] at hrel
                    cases hrel with | cons hr3 hrel =>
                    cases replyOK_stateless (by rfl) hr3
                    cases b3 with
                    | false =>
                      rw [body_dite_neg (by decide)] at hrun
                      obtain ⟨hr, hq⟩ := body_lift_ok hrun
                      rw [← hq] at hrel
                      cases Result.ok_injective hr
                      exact ⟨⟨true, true, true, false, false, false, fun _ _ _ _ => by
                        unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4, ho5]⟩, hrel⟩
                    | true =>
                      rw [body_dite_pos rfl] at hrun
                      obtain ⟨b4, _, q5, hq5, hrun⟩ := body_bind_read_ok hrun
                      rw [hq5] at hrel
                      cases hrel with | cons hr4 hrel =>
                      cases replyOK_stateless (by rfl) hr4
                      cases b4 with
                      | false =>
                        rw [body_dite_neg (by decide)] at hrun
                        obtain ⟨hr, hq⟩ := body_lift_ok hrun
                        rw [← hq] at hrel
                        cases Result.ok_injective hr
                        exact ⟨⟨true, true, true, true, false, false, fun _ _ _ _ => by
                          unfold imagePrefixAllReply; simp [ho0, ho1, ho2, ho3, ho4, ho5]⟩, hrel⟩
                      | true =>
                        rw [body_dite_pos rfl] at hrun
                        obtain ⟨i0, hi0, hrun⟩ := body_bind_lift_ok hrun
                        obtain ⟨r0, hr0', hrun⟩ := body_bind_lift_ok hrun
                        have hi0' : lift (alloc.sync.Arc.deref img) = .ok i0 := hi0
                        by_cases h0 : n_packed = r0
                        · rw [body_dite_pos h0] at hrun
                          obtain ⟨i1, hi1, hrun⟩ := body_bind_lift_ok hrun
                          obtain ⟨r1, hr1', hrun⟩ := body_bind_lift_ok hrun
                          have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
                          rw [hi1Eq] at hr1'
                          by_cases h1 : n_extra = r1
                          · rw [body_dite_pos h1] at hrun
                            obtain ⟨i2, hi2, hrun⟩ := body_bind_lift_ok hrun
                            obtain ⟨r2, hr2', hrun⟩ := body_bind_lift_ok hrun
                            have hi2Eq : i2 = i0 := Result.ok_injective (hi2.symm.trans hi0)
                            rw [hi2Eq] at hr2'
                            by_cases h2 : n_la = r2
                            · rw [body_dite_pos h2] at hrun
                              obtain ⟨i3, hi3, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨r3, hr3', hrun⟩ := body_bind_lift_ok hrun
                              have hi3Eq : i3 = i0 := Result.ok_injective (hi3.symm.trans hi0)
                              rw [hi3Eq] at hr3'
                              by_cases h3 : n_wm = r3
                              · rw [body_dite_pos h3] at hrun
                                obtain ⟨i4, hi4, hrun⟩ := body_bind_lift_ok hrun
                                obtain ⟨r4, hr4', hrun⟩ := body_bind_lift_ok hrun
                                have hi4Eq : i4 = i0 := Result.ok_injective (hi4.symm.trans hi0)
                                rw [hi4Eq] at hr4'
                                by_cases h4 : n_nats = r4
                                · rw [body_dite_pos h4] at hrun
                                  obtain ⟨i5, hi5, hrun⟩ := body_bind_lift_ok hrun
                                  obtain ⟨r5, hr5', hrun⟩ := body_bind_lift_ok hrun
                                  have hi5Eq : i5 = i0 := Result.ok_injective (hi5.symm.trans hi0)
                                  rw [hi5Eq] at hr5'
                                  by_cases h5 : n_strs = r5
                                  · rw [body_dite_pos h5] at hrun
                                    obtain ⟨o6, ho6, hrun⟩ := body_bind_lift_ok hrun
                                    cases o6 with
                                    | none =>
                                      obtain ⟨bh, q6, hbh, hrun⟩ := body_bind_ok hrun
                                      obtain ⟨hbh', hq6⟩ := body_lift_ok hbh
                                      rw [← hq6] at hrel
                                      have hbhF : bh = false := (Result.ok_injective hbh').symm
                                      rw [hbhF] at hrun
                                      obtain ⟨hr, hq⟩ := body_lift_ok hrun
                                      rw [← hq] at hrel
                                      exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                                        unfold imagePrefixAllReply
                                        simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                          ↓reduceIte, hi0', hr0', h0, hr1', h1, hr2', h2,
                                          hr3', h3, hr4', h4, hr5', h5, ho6]
                                        exact hr⟩, hrel⟩
                                    | some tupled =>
                                      obtain ⟨bh, q6, hbh, hrun⟩ := body_bind_ok hrun
                                      obtain ⟨⟨_, himg⟩, hrel⟩ := image_prefix_all_closure_reply hrel hbh
                                      obtain ⟨hr, hq⟩ := body_lift_ok hrun
                                      rw [← hq] at hrel
                                      have hhiLift : lift (alloc.sync.Arc.deref tupled) = .ok (alloc.sync.Arc.deref tupled) := rfl
                                      exact ⟨⟨true, true, true, true, true, bh, fun _ _ _ _ => by
                                        unfold imagePrefixAllReply
                                        simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                          ↓reduceIte, hi0', hr0', h0, hr1', h1, hr2', h2,
                                          hr3', h3, hr4', h4, hr5', h5, ho6, hhiLift, himg]
                                        exact hr⟩, hrel⟩
                                  · rw [body_dite_neg h5] at hrun
                                    obtain ⟨hr, hq⟩ := body_lift_ok hrun
                                    rw [← hq] at hrel
                                    exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                                      unfold imagePrefixAllReply
                                      simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                        ↓reduceIte, hi0', hr0', h0, hr1', h1, hr2', h2,
                                        hr3', h3, hr4', h4, hr5', h5]
                                      exact hr⟩, hrel⟩
                                · rw [body_dite_neg h4] at hrun
                                  obtain ⟨hr, hq⟩ := body_lift_ok hrun
                                  rw [← hq] at hrel
                                  exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                                    unfold imagePrefixAllReply
                                    simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                      ↓reduceIte, hi0', hr0', h0, hr1', h1, hr2', h2,
                                      hr3', h3, hr4', h4]
                                    exact hr⟩, hrel⟩
                              · rw [body_dite_neg h3] at hrun
                                obtain ⟨hr, hq⟩ := body_lift_ok hrun
                                rw [← hq] at hrel
                                exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                                  unfold imagePrefixAllReply
                                  simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                    ↓reduceIte, hi0', hr0', h0, hr1', h1, hr2', h2,
                                    hr3', h3]
                                  exact hr⟩, hrel⟩
                            · rw [body_dite_neg h2] at hrun
                              obtain ⟨hr, hq⟩ := body_lift_ok hrun
                              rw [← hq] at hrel
                              exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                                unfold imagePrefixAllReply
                                simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                  ↓reduceIte, hi0', hr0', h0, hr1', h1, hr2', h2]
                                exact hr⟩, hrel⟩
                          · rw [body_dite_neg h1] at hrun
                            obtain ⟨hr, hq⟩ := body_lift_ok hrun
                            rw [← hq] at hrel
                            exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                              unfold imagePrefixAllReply
                              simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                                ↓reduceIte, hi0', hr0', h0, hr1', h1]
                              exact hr⟩, hrel⟩
                        · rw [body_dite_neg h0] at hrun
                          obtain ⟨hr, hq⟩ := body_lift_ok hrun
                          rw [← hq] at hrel
                          exact ⟨⟨true, true, true, true, true, false, fun _ _ _ _ => by
                            unfold imagePrefixAllReply
                            simp only [ho0, ho1, ho2, ho3, ho4, ho5, Std.bind_ok,
                              ↓reduceIte, hi0', hr0', h0]
                            exact hr⟩, hrel⟩

private theorem shared_base_image_reply {own : Option InputId} {σ σ_end : ReplyState}
    {inp : parse.Input} {q rest : Cursor pureSignature}
    {res : Option (alloc.sync.Arc flat.Image)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hrun : (Twin.Body.Kernel.snapshot.encode.shared_base_image inp).eval
      (Twin.Body.Kernel.snapshot.encode.shared_base_image inp).entry q = .ok (res, rest)) :
    (∃ r : PtrEqReplies, sharedBaseImageReply r inp = .ok res) ∧
    SimpleReplies pureClosures own σ rest σ_end := by
  rw [Twin.Body.Kernel.snapshot.encode.shared_base_image.eq_body] at hrun
  obtain ⟨o0, q1, ho0, hrun⟩ := body_bind_ok hrun
  obtain ⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, hpre⟩, hrel⟩ := image_prefix_all_reply hrel ho0
  cases o0 with
  | none =>
    obtain ⟨hr, rfl⟩ := body_lift_ok hrun
    cases Result.ok_injective hr
    exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, false, false, false, false⟩, by
      unfold sharedBaseImageReply; simp [hpre]⟩, hrel⟩
  | some val =>
    obtain ⟨o1, ho1, hrun⟩ := body_bind_lift_ok hrun
    cases o1 with
    | none =>
      obtain ⟨hr, rfl⟩ := body_lift_ok hrun
      cases Result.ok_injective hr
      exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, false, false, false, false⟩, by
        unfold sharedBaseImageReply; simp [hpre, ho1]⟩, hrel⟩
    | some p1 =>
      rcases p1 with ⟨l_img, n_levels⟩
      obtain ⟨a0, ha0, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨o2, ho2, hrun⟩ := body_bind_lift_ok hrun
      cases o2 with
      | none =>
        obtain ⟨hr, rfl⟩ := body_lift_ok hrun
        cases Result.ok_injective hr
        exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, false, false, false, false⟩, by
          unfold sharedBaseImageReply; simp [hpre false false false false, ho1, ha0, ho2]⟩, hrel⟩
      | some p2 =>
        rcases p2 with ⟨nm_img, n_names⟩
        obtain ⟨a1, ha1, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨o3, ho3, hrun⟩ := body_bind_lift_ok hrun
        cases o3 with
        | none =>
          obtain ⟨hr, rfl⟩ := body_lift_ok hrun
          cases Result.ok_injective hr
          exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, false, false, false, false⟩, by
            unfold sharedBaseImageReply; simp [hpre false false false false, ho1, ha0, ho2, ha1, ho3]⟩, hrel⟩
        | some p3 =>
          rcases p3 with ⟨nk_img, n_name_keys⟩
          obtain ⟨m0, hm0, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨o4, ho4, hrun⟩ := body_bind_lift_ok hrun
          cases o4 with
          | none =>
            obtain ⟨hr, rfl⟩ := body_lift_ok hrun
            cases Result.ok_injective hr
            exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, false, false, false, false⟩, by
              unfold sharedBaseImageReply; simp [hpre false false false false, ho1, ha0, ho2, ha1, ho3, hm0, ho4]⟩, hrel⟩
          | some p4 =>
            rcases p4 with ⟨d_img, n_decls⟩
            obtain ⟨b0, _, q2, hq2, hrun⟩ := body_bind_read_ok hrun
            rw [hq2] at hrel
            cases hrel with | cons hr0 hrel =>
            cases replyOK_stateless (by rfl) hr0
            cases b0 with
            | false =>
              rw [body_dite_neg (by decide)] at hrun
              obtain ⟨hr, hq⟩ := body_lift_ok hrun
              rw [← hq] at hrel
              cases Result.ok_injective hr
              exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, false, false, false, false⟩, by
                unfold sharedBaseImageReply; simp [hpre false false false false, ho1, ha0, ho2, ha1, ho3, hm0, ho4]⟩, hrel⟩
            | true =>
              rw [body_dite_pos rfl] at hrun
              obtain ⟨b1, _, q3, hq3, hrun⟩ := body_bind_read_ok hrun
              rw [hq3] at hrel
              cases hrel with | cons hr1 hrel =>
              cases replyOK_stateless (by rfl) hr1
              cases b1 with
              | false =>
                rw [body_dite_neg (by decide)] at hrun
                obtain ⟨hr, hq⟩ := body_lift_ok hrun
                rw [← hq] at hrel
                cases Result.ok_injective hr
                exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, true, false, false, false⟩, by
                  unfold sharedBaseImageReply; simp [hpre true false false false, ho1, ha0, ho2, ha1, ho3, hm0, ho4]⟩, hrel⟩
              | true =>
                rw [body_dite_pos rfl] at hrun
                obtain ⟨b2, _, q4, hq4, hrun⟩ := body_bind_read_ok hrun
                rw [hq4] at hrel
                cases hrel with | cons hr2 hrel =>
                cases replyOK_stateless (by rfl) hr2
                cases b2 with
                | false =>
                  rw [body_dite_neg (by decide)] at hrun
                  obtain ⟨hr, hq⟩ := body_lift_ok hrun
                  rw [← hq] at hrel
                  cases Result.ok_injective hr
                  exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, true, true, false, false⟩, by
                    unfold sharedBaseImageReply; simp [hpre true true false false, ho1, ha0, ho2, ha1, ho3, hm0, ho4]⟩, hrel⟩
                | true =>
                  rw [body_dite_pos rfl] at hrun
                  obtain ⟨b3, _, q5, hq5, hrun⟩ := body_bind_read_ok hrun
                  rw [hq5] at hrel
                  cases hrel with | cons hr3 hrel =>
                  cases replyOK_stateless (by rfl) hr3
                  obtain ⟨hr, hq⟩ := body_lift_ok hrun
                  rw [← hq] at hrel
                  exact ⟨⟨⟨b_e, b_la, b_wm, b_n, b_s, b_h, true, true, true, b3⟩, by
                    unfold sharedBaseImageReply
                    simp only [hpre true true true b3, ho1, ha0, ho2, ha1, ho3, hm0, ho4,
                      Std.bind_ok, ↓reduceIte]
                    exact hr⟩, hrel⟩

/-! ### 2. `flat.writer.Writer` monotonic simulation against `ByteBuf` -/

private theorem writer_new_sim {own : Option InputId} {σ σ_end : ReplyState}
    {bw : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) core.io.error.Error}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some ⟨[], 0⟩)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.new.i637899328.LeapRefinement.Host.Twin.Bodies.L006_4 bw).eval
      (Twin.Body.Kernel.flat.writer.Writer.new.i637899328.LeapRefinement.Host.Twin.Bodies.L006_4 bw).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w, res = .Ok w →
        ∃ s', σ'.staged = some s' ∧
          flat.writer.Writer.new (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr) ByteBuf.empty =
            .ok (.Ok (writerOfSink w s')) := by
  rw [Twin.Body.Kernel.flat.writer.Writer.new.i637899328.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨⟨r0, w1⟩, _, q1, hq1, hrun⟩ := body_bind_read_ok hrun
  rw [hq1] at hrel
  cases hrel with | cons hr0 hrel =>
  cases hr0 with | bufStreamPosition hf0 =>
  cases r0 with
  | Err e =>
    obtain ⟨hr, hq⟩ := body_lift_ok hrun
    rw [← hq] at hrel
    cases Result.ok_injective hr
    exact ⟨_, hrel, fun _ h => nomatch h⟩
  | Ok val0 =>
    obtain ⟨s0, s0', hs0, hstep0, hs0'⟩ := hf0.2.2.2 rfl
    rw [hs] at hs0; cases Option.some.inj hs0
    dsimp only at hstep0
    split at hstep0
    · rename_i hval0
      cases Option.some.inj hstep0
      have hv0 : val0 = 0#u64 := UScalar.eq_of_val_eq hval0
      rw [hv0] at hrun
      rw [body_dite_neg (by decide)] at hrun
      obtain ⟨⟨r1, w2⟩, _, q2, hq2, hrun⟩ := body_bind_read_ok hrun
      rw [hq2] at hrel
      cases hrel with | cons hr1 hrel =>
      cases hr1 with | bufSeek hf1 =>
      cases r1 with
      | Err e =>
        obtain ⟨hr, hq⟩ := body_lift_ok hrun
        rw [← hq] at hrel
        cases Result.ok_injective hr
        exact ⟨_, hrel, fun _ h => nomatch h⟩
      | Ok val1 =>
        obtain ⟨s1, s1', hs1, hstep1, hs1'⟩ := hf1.2.2.2 rfl
        rw [hs0'] at hs1; cases Option.some.inj hs1
        dsimp only [Sink.seek] at hstep1
        simp only [List.length_nil, Int.natCast_zero, show (0#i64).val = 0 from rfl,
          Int.add_zero, le_refl, ↓reduceIte, Int.toNat_zero] at hstep1
        split at hstep1
        · rename_i hval1
          cases Option.some.inj hstep1
          have hv1 : val1 = 0#u64 := UScalar.eq_of_val_eq hval1
          rw [hv1] at hrun
          rw [body_dite_neg (by decide)] at hrun
          obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨⟨r2, w3⟩, _, q3, hq3, hrun⟩ := body_bind_read_ok hrun
          rw [hq3] at hrel
          cases hrel with | cons hr2 hrel =>
          cases hr2 with | bufWriteAll hf2 =>
          obtain ⟨hfin, hq⟩ := body_lift_ok hrun
          rw [← hq] at hrel
          cases r2 with
          | Err e =>
            cases Result.ok_injective hfin
            exact ⟨_, hrel, fun _ h => nomatch h⟩
          | Ok _ =>
            cases Result.ok_injective hfin
            obtain ⟨s2, s2', hs2, hstep2, hs2'⟩ := hf2.2.2.2 rfl
            rw [hs1'] at hs2; cases Option.some.inj hs2
            cases Option.some.inj hstep2
            refine ⟨_, hrel, fun w hw => ?_⟩
            cases hw
            refine ⟨_, hs2', ?_⟩
            have hcap : (0 : Nat) + sl.val.length ≤ U64.max := by
              rw [Nat.zero_add]; exact Nat.le_trans sl.property usize_max_le_u64_max
            have h0u64 : (0 : Nat) ≤ U64.max := Nat.zero_le _
            have h0u64I : (0 : Int) ≤ (U64.max : Int) := Int.ofNat_le.mpr h0u64
            have h0ne : ((⟨BitVec.ofNat 64 0⟩ : U64) != 0#u64) = false := by decide
            have hsp := byteBuf_stream_position defaultIoErr ⟨[], 0⟩ h0u64
            have hsk : (ByteBuf.seekInst defaultIoErr).seek' (byteBufOfSink ⟨[], 0⟩) (.End 0#i64) =
                .ok (.Ok ⟨BitVec.ofNat 64 0⟩, byteBufOfSink ⟨[], 0⟩) := by
              simp [ByteBuf.seekInst, byteBufOfSink, MultiProcess.bytesOfU8List, h0u64I]
            have hwr := byteBuf_write_all defaultIoErr ⟨[], 0⟩ sl hcap
            change flat.writer.Writer.new (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (byteBufOfSink ⟨[], 0⟩) = _
            unfold flat.writer.Writer.new
            rw [hsp]
            simp only [Std.bind_ok, Std.uncurry, h0ne, Bool.false_eq_true, ↓reduceIte]
            rw [hsk]
            simp only [Std.bind_ok, Std.uncurry, h0ne, Bool.false_eq_true, ↓reduceIte, hsl]
            rw [hwr]
            simp only [Std.bind_ok, Std.uncurry, writerOfSink]
        · cases hstep1
    · cases hstep0

private theorem writer_end_section_sim {own : Option InputId} {σ σ_end : ReplyState}
    {s : Sink} {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.end_section.i2329396380.LeapRefinement.Host.Twin.Bodies.L006_4 w).eval
      (Twin.Body.Kernel.flat.writer.Writer.end_section.i2329396380.LeapRefinement.Host.Twin.Bodies.L006_4 w).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            flat.writer.Writer.end_section (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.flat.writer.Writer.end_section.i2329396380.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨i, hi, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨len, hlen, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨i1, hi1, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨i2, hi2, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨lv, hlv, hrun⟩ := body_bind_lift_ok hrun
  by_cases h0 : lv = 0#u64
  · rw [body_dite_pos h0] at hrun
    obtain ⟨i3, hi3, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨i4, hi4, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨i5, hi5, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨i6, hi6, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨⟨r, t⟩, _, q1, hq1, hrun⟩ := body_bind_read_ok hrun
    rw [hq1] at hrel
    cases hrel with | cons hr hrel =>
    cases hr with | bufWriteAll hf =>
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun
    rw [← hq] at hrel
    cases r with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨_, hrel, fun _ h => by cases h⟩
    | Ok _ =>
      obtain ⟨i7, hi7, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      obtain ⟨s1, s', hs1, hstep, hs'⟩ := hf.2.2.2 rfl
      rw [hs] at hs1; cases Option.some.inj hs1
      cases Option.some.inj hstep
      refine ⟨_, hrel, fun w' hw' => ?_⟩
      cases hw'
      refine ⟨s.write sl.val, hs', by rw [sink_write_pos]; exact Nat.le_add_right _ _, fun hcap => ?_⟩
      have hcap' : (byteBufOfSink s).pos + (MultiProcess.bytesOfU8List sl.val).length ≤ U64.max := by
        simpa [byteBufOfSink, MultiProcess.bytesOfU8List, sink_write_pos] using hcap
      have hi1Eq : i1 = i := Result.ok_injective (hi1.symm.trans hi)
      rw [hi1Eq] at hi2
      unfold flat.writer.Writer.end_section
      simp only [writerOfSink, hi, hlen, hi2, hlv, h0, ↓reduceIte,
        hi3, hi4, hi5, hi6, hsl, ByteBuf.writeInst, hcap', byteBufOfSink_write, hi7, Std.bind_ok]
      rfl
  · rw [body_dite_neg h0] at hrun
    obtain ⟨hfail, _⟩ := body_lift_ok hrun
    obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
    obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
    exact absurd hfail result_fail_ne_ok

private theorem writer_put_loop_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)} {id : Usize}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum (core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.put_loop.i436568099.LeapRefinement.Host.Twin.Bodies.L006_4 w id).eval
      (Twin.Body.Kernel.flat.writer.Writer.put_loop.i436568099.LeapRefinement.Host.Twin.Bodies.L006_4 w id).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inl p' → p'.1 ≠ .Ok ()) ∧
      ∀ w', res = .inr w' →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            flat.writer.Writer.put_loop (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) id = .ok (.inr (writerOfSink w' s')) := by
  rw [Twin.Body.Kernel.flat.writer.Writer.put_loop.i436568099.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit → (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × Usize) →
      Cursor pureSignature →
      _root_.Sum (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inl p' → p'.1 ≠ .Ok ()) ∧
          ∀ w', res0 = .inr w' →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                flat.writer.Writer.put_loop (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  (writerOfSink p.1 s0) p.2 = .ok (.inr (writerOfSink w' s'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      by_cases hlt : p.1.current < p.2
      · rw [evalWith_dite_pos hlt] at hrun0
        obtain ⟨⟨r, w1⟩, q1, hend, hrun1⟩ := bind_body_ok hrun0
        obtain ⟨σ1, hrel1, hendSim⟩ := writer_end_section_sim hrel0 hs0 hend
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1
          cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, (fun p' hp' hc => by have h := Sum.inl.inj hp'; subst h; cases hc),
            (fun _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hendBuf⟩ := hendSim w1 rfl
          have hcall := MBody.evalWith_call_ok hrun1
          obtain ⟨σ', hrel', hne, hrec⟩ := oracle () (w1, p.2) q1 res0 rest0 hcall σ1 σ_e s1 hrel1 hs1
          refine ⟨σ', hrel', hne, fun w' hw' => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' hw'
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [flat.writer.Writer.put_loop]
          simp only [show (writerOfSink p.1 s0).current = p.1.current from rfl, hlt, ↓reduceIte]
          rw [hendBuf (Nat.le_trans hmono2 hcap), Std.bind_ok]
          exact hrecBuf hcap
      · rw [evalWith_dite_neg hlt] at hrun0
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun0
        rw [← hq] at hrel0
        cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' hw' => ?_⟩
        have hwEq := Sum.inr.inj hw'
        subst hwEq
        refine ⟨s0, hs0, le_rfl, fun _ => ?_⟩
        rw [flat.writer.Writer.put_loop]
        simp only [show (writerOfSink p.1 s0).current = p.1.current from rfl, hlt, ↓reduceIte])
    () (w, id) q res rest hrun σ σ_end s hrel hs

private theorem writer_put_sim {own : Option InputId} {σ σ_end : ReplyState}
    {s : Sink} {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {id : Usize} {bytes : Slice U8}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4 w id bytes).eval
      (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4 w id bytes).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) id bytes = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  by_cases hge : id ≥ w.current
  · rw [body_dite_pos hge] at hrun
    by_cases hle : id ≤ flat.SECTIONS
    · rw [body_dite_pos hle] at hrun
      obtain ⟨loopRes, q1, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ1, hrel1, hloopNe, hloopSim⟩ := writer_put_loop_sim hrel hs hloop
      cases loopRes with
      | inl p =>
        have hne := hloopNe p rfl
        obtain ⟨hfin, hq1⟩ := body_lift_ok hrun
        rw [← hq1] at hrel1
        cases Result.ok_injective hfin
        refine ⟨σ1, hrel1, fun w' hw' => absurd (congrArg Prod.fst hw') hne⟩
      | inr w1 =>
        obtain ⟨s1, hs1, hmono1, hloopBuf⟩ := hloopSim w1 rfl
        obtain ⟨⟨r, t⟩, _, q2, hq2, hrun⟩ := body_bind_read_ok hrun
        rw [hq2] at hrel1
        cases hrel1 with | cons hr hrel2 =>
        cases hr with | bufWriteAll hf =>
        obtain ⟨hfin, hq⟩ := body_lift_ok hrun
        rw [← hq] at hrel2
        cases r with
        | Err e =>
          cases Result.ok_injective hfin
          exact ⟨_, hrel2, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨i1, hi1, hfin⟩ := bind_eq_ok hfin
          obtain ⟨i2, hi2, hfin⟩ := bind_eq_ok hfin
          obtain ⟨i3, hi3, hfin⟩ := bind_eq_ok hfin
          obtain ⟨i4, hi4, hfin⟩ := bind_eq_ok hfin
          obtain ⟨arr, harr, hfin⟩ := bind_eq_ok hfin
          cases Result.ok_injective hfin
          obtain ⟨s2, s', hs2, hstep, hs'⟩ := hf.2.2.2 rfl
          rw [hs1] at hs2; cases Option.some.inj hs2
          cases Option.some.inj hstep
          refine ⟨_, hrel2, fun w' hw' => ?_⟩
          cases hw'
          have hmono2 : s1.pos ≤ (s1.write bytes.val).pos := by
            rw [sink_write_pos]; exact Nat.le_add_right _ _
          refine ⟨s1.write bytes.val, hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          have hcap' : (byteBufOfSink s1).pos + (MultiProcess.bytesOfU8List bytes.val).length ≤ U64.max := by
            simpa [byteBufOfSink, MultiProcess.bytesOfU8List, sink_write_pos] using hcap
          unfold flat.writer.Writer.put
          simp only [show (writerOfSink w s).current = w.current from rfl, hge, hle, ↓reduceIte]
          rw [hloopBuf (Nat.le_trans hmono2 hcap), Std.bind_ok]
          simp only [writerOfSink, ByteBuf.writeInst, hcap', ↓reduceIte, Std.bind_ok,
            byteBufOfSink_write, hi1, hi2, hi3, hi4, harr]
          rfl
    · rw [body_dite_neg hle] at hrun
      obtain ⟨hfail, _⟩ := body_lift_ok hrun
      obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
      obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
      exact absurd hfail result_fail_ne_ok
  · rw [body_dite_neg hge] at hrun
    obtain ⟨hfail, _⟩ := body_lift_ok hrun
    obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
    obtain ⟨_, _, hfail⟩ := bind_eq_ok hfail
    exact absurd hfail result_fail_ne_ok

private theorem writer_u32s_sim {own : Option InputId} {σ σ_end : ReplyState}
    {s : Sink} {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {id : Usize} {words : Slice U32}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4 w id words).eval
      (Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4 w id words).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) id words = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨σ', hrel', hput⟩ := writer_put_sim hrel hs hrun
  refine ⟨σ', hrel', fun w' hw' => ?_⟩
  obtain ⟨s', hs', hmono, hbuf⟩ := hput w' hw'
  refine ⟨s', hs', hmono, fun hcap => ?_⟩
  unfold flat.writer.Writer.u32s
  rw [hsl, Std.bind_ok]
  exact hbuf hcap

private theorem writer_u64s_sim {own : Option InputId} {σ σ_end : ReplyState}
    {s : Sink} {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {id : Usize} {words : Slice U64}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.u64s.i1130280834.LeapRefinement.Host.Twin.Bodies.L006_4 w id words).eval
      (Twin.Body.Kernel.flat.writer.Writer.u64s.i1130280834.LeapRefinement.Host.Twin.Bodies.L006_4 w id words).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            flat.writer.Writer.u64s (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) id words = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.flat.writer.Writer.u64s.i1130280834.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨sl, hsl, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨σ', hrel', hput⟩ := writer_put_sim hrel hs hrun
  refine ⟨σ', hrel', fun w' hw' => ?_⟩
  obtain ⟨s', hs', hmono, hbuf⟩ := hput w' hw'
  refine ⟨s', hs', hmono, fun hcap => ?_⟩
  unfold flat.writer.Writer.u64s
  rw [hsl, Std.bind_ok]
  exact hbuf hcap

private theorem writer_finish_loop0_byteBuf_ok
    {w0 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {cnt : Usize} {src0 src1 : U64}
    {s0 : Sink} (hcap0 : s0.pos ≤ U64.max)
    {val : U64} (hvalPos : val.val = s0.pos)
    (hle : ¬ w0.current ≤ flat.SECTIONS)
    {imax : U64} (himax : lift (IScalar.hcast .U64 core.num.Isize.MAX) = .ok imax)
    (hgt : ¬ val > imax)
    {i1 : U64} {i2 : Usize} {sm : Slice U8} {hd1 : alloc.vec.Vec U8}
    {av : Array U8 8#usize} {s1 : Slice U8} {hd2 : alloc.vec.Vec U8}
    {s2 : Slice U8} {hd3 : alloc.vec.Vec U8} {i3 i6 i7 : U64}
    {it : core.array.iter.IntoIter U64 6#usize} {hd4 : alloc.vec.Vec U8}
    {off : U64} {ii : core.array.iter.IntoIter U64 20#usize}
    {it1 : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter U64 20#usize)}
    {hd5 : alloc.vec.Vec U8}
    (hi1 : flat.HEADER = .ok i1)
    (hi2 : lift (UScalar.cast .Usize i1) = .ok i2)
    (hsm : lift (Array.to_slice flat.MAGIC) = .ok sm)
    (hhd1 : alloc.vec.Vec.extend_from_slice core.clone.CloneU8
      (alloc.vec.Vec.with_capacity U8 i2) sm = .ok hd1)
    (hav : lift (core.num.U64.to_le_bytes flat.VERSION) = .ok av)
    (hs1 : lift (Array.to_slice av) = .ok s1)
    (hhd2 : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hd1 s1 = .ok hd2)
    (hs2 : lift (Array.to_slice flat.HASH) = .ok s2)
    (hhd3 : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hd2 s2 = .ok hd3)
    (hi3 : flat.fingerprint = .ok i3)
    (hi6 : lift (UScalar.cast .U64 cnt) = .ok i6)
    (hi7 : lift (UScalar.cast .U64 flat.SECTIONS) = .ok i7)
    (hit : Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 6#usize (i3 :: src0 :: src1 :: i6 :: i7 :: val :: [])) = .ok it)
    (hhd4 : flat.writer.Writer.finish_loop0_loop0 it hd3 = .ok hd4)
    (hoff : flat.HEADER = .ok off)
    (hii : Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter w0.lens = .ok ii)
    (hit1 : core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U64 20#usize) ii = .ok it1)
    (hhd5 : flat.writer.Writer.finish_loop0_loop1 it1 hd4 off = .ok hd5) :
    flat.writer.Writer.finish_loop0 (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
      (writerOfSink w0 s0) cnt (src0, src1) =
    .ok (.Ok (byteBufOfSink { { s0 with pos := 0 }.write (alloc.vec.Vec.deref hd5).val with pos := val.val })) := by
  have hvalEq : (⟨BitVec.ofNat 64 s0.pos⟩ : U64) = val :=
    UScalar.eq_of_val_eq ((u64_ofNat_eq hcap0).trans hvalPos.symm)
  have hhd5Len : ({ s0 with pos := 0 } : Sink).pos + (alloc.vec.Vec.deref hd5).val.length ≤ U64.max := by
    simp only [Nat.zero_add]
    exact Nat.le_trans (alloc.vec.Vec.deref hd5).property usize_max_le_u64_max
  have hsp := byteBuf_stream_position defaultIoErr s0 hcap0
  rw [hvalEq] at hsp
  have hsk0 := byteBuf_seek_start defaultIoErr s0 0#u64
  have hwr := byteBuf_write_all defaultIoErr { s0 with pos := 0 } (alloc.vec.Vec.deref hd5) hhd5Len
  have hsk1 := byteBuf_seek_start defaultIoErr ({ s0 with pos := 0 }.write (alloc.vec.Vec.deref hd5).val) val
  have hfl := byteBuf_flush defaultIoErr { { s0 with pos := 0 }.write (alloc.vec.Vec.deref hd5).val with pos := val.val }
  have hoffEq : off = i1 := Result.ok_injective (hoff.symm.trans hi1)
  rw [hoffEq] at hhd5
  have h0v : (0#u64).val = 0 := rfl
  rw [flat.writer.Writer.finish_loop0]
  simp only [writerOfSink, hle, ↓reduceIte]
  rw [hsp]
  simp only [Std.bind_ok, Std.uncurry, himax, hgt, ↓reduceIte, hi1, hi2, hsm,
    hhd1, hav, hs1, hhd2, hs2, hhd3, hi3, hi6, hi7, hit, hhd4, hii,
    hit1, hhd5]
  rw [hsk0]
  simp only [Std.bind_ok, Std.uncurry, h0v]
  rw [hwr]
  simp only [Std.bind_ok, Std.uncurry]
  rw [hsk1]
  simp only [Std.bind_ok, Std.uncurry]
  rw [hfl]
  simp only [Std.bind_ok, Std.uncurry]

private theorem writer_finish_loop0_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {count : Usize} {source : U64 × U64}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.finish_loop0.i3125135382.LeapRefinement.Host.Twin.Bodies.L006_4
      w count source).eval
      (Twin.Body.Kernel.flat.writer.Writer.finish_loop0.i3125135382.LeapRefinement.Host.Twin.Bodies.L006_4
      w count source).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ bw', res = .Ok bw' →
        ∃ s_end, σ'.staged = some s_end ∧ s.pos ≤ U64.max ∧
          flat.writer.Writer.finish_loop0 (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            (writerOfSink w s) count source = .ok (.Ok (byteBufOfSink s_end)) := by
  rw [Twin.Body.Kernel.flat.writer.Writer.finish_loop0.i3125135382.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit → (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × Usize × (U64 × U64)) →
      Cursor pureSignature →
      core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ bw', res0 = .Ok bw' →
            ∃ s_end, σ'.staged = some s_end ∧ s0.pos ≤ U64.max ∧
              flat.writer.Writer.finish_loop0 (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                (writerOfSink p.1 s0) p.2.1 p.2.2 = .ok (.Ok (byteBufOfSink s_end))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      by_cases hle : p.1.current ≤ flat.SECTIONS
      · rw [evalWith_dite_pos hle] at hrun0
        obtain ⟨⟨r, w1⟩, q1, hend, hrun1⟩ := bind_body_ok hrun0
        obtain ⟨σ1, hrel1, hendSim⟩ := writer_end_section_sim hrel0 hs0 hend
        cases r with
        | Err e =>
          obtain ⟨hfin, rfl⟩ := MBody.evalWith_lift_ok hrun1
          cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hendBuf⟩ := hendSim w1 rfl
          have hcall := MBody.evalWith_call_ok hrun1
          obtain ⟨σ', hrel', hrec⟩ := oracle () (w1, p.2.1, p.2.2) q1 res0 rest0 hcall σ1 σ_e s1 hrel1 hs1
          refine ⟨σ', hrel', fun bw' hbw' => ?_⟩
          obtain ⟨s_end, hs_end, hcap1, hrecBuf⟩ := hrec bw' hbw'
          refine ⟨s_end, hs_end, Nat.le_trans hmono1 hcap1, ?_⟩
          rw [flat.writer.Writer.finish_loop0]
          simp only [show (writerOfSink p.1 s0).current = p.1.current from rfl, hle, ↓reduceIte]
          rw [hendBuf hcap1, Std.bind_ok]
          exact hrecBuf
      · rw [evalWith_dite_neg hle] at hrun0
        obtain ⟨⟨r0, t0⟩, _, q1, hq1, hrun1⟩ := mbody_bind_read_ok hrun0
        rw [hq1] at hrel0
        cases hrel0 with | cons hr0 hrel1 =>
        cases hr0 with | bufStreamPosition hf0 =>
        cases r0 with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1
          cases Result.ok_injective hfin
          exact ⟨_, hrel1, fun _ h => by cases h⟩
        | Ok val =>
          obtain ⟨s_a, s_b, hs_a, hstep0, hs_b⟩ := hf0.2.2.2 rfl
          rw [hs0] at hs_a; cases Option.some.inj hs_a
          dsimp only at hstep0
          split at hstep0
          · rename_i hvalPos
            cases Option.some.inj hstep0
            have hcap0 : s0.pos ≤ U64.max := by rw [← hvalPos]; scalar_tac
            obtain ⟨imax, himax, hrun1⟩ := bind_lift_ok hrun1
            by_cases hgt : val > imax
            · rw [evalWith_dite_pos hgt] at hrun1
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
              rw [← hq] at hrel1
              obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
              cases Result.ok_injective hfin
              exact ⟨_, hrel1, fun _ h => by cases h⟩
            · rw [evalWith_dite_neg hgt] at hrun1
              obtain ⟨i1, hi1, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨i2, hi2, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨sm, hsm, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨hd1, hhd1, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨av, hav, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨s1, hs1, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨hd2, hhd2, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨s2, hs2, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨hd3, hhd3, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨i3, hi3, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨i6, hi6, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨i7, hi7, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨it, hit, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨hd4, hhd4, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨off, hoff, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨ii, hii, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨it1, hit1, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨hd5, hhd5, hrun1⟩ := bind_lift_ok hrun1
              obtain ⟨⟨r1, t1⟩, _, q2, hq2, hrun1⟩ := mbody_bind_read_ok hrun1
              rw [hq2] at hrel1
              cases hrel1 with | cons hr1 hrel2 =>
              cases hr1 with | bufSeek hf1 =>
              cases r1 with
              | Err e =>
                obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
                rw [← hq] at hrel2
                cases Result.ok_injective hfin
                exact ⟨_, hrel2, fun _ h => by cases h⟩
              | Ok v1 =>
                obtain ⟨s1a, s1b, hs1a, hstep1, hs1b⟩ := hf1.2.2.2 rfl
                rw [hs_b] at hs1a; cases Option.some.inj hs1a
                dsimp only [Sink.seek] at hstep1
                split at hstep1
                · cases Option.some.inj hstep1
                  obtain ⟨⟨r2, t2⟩, _, q3, hq3, hrun1⟩ := mbody_bind_read_ok hrun1
                  rw [hq3] at hrel2
                  cases hrel2 with | cons hr2 hrel3 =>
                  cases hr2 with | bufWriteAll hf2 =>
                  cases r2 with
                  | Err e =>
                    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
                    rw [← hq] at hrel3
                    cases Result.ok_injective hfin
                    exact ⟨_, hrel3, fun _ h => by cases h⟩
                  | Ok _ =>
                    obtain ⟨s2a, s2b, hs2a, hstep2, hs2b⟩ := hf2.2.2.2 rfl
                    rw [hs1b] at hs2a; cases Option.some.inj hs2a
                    cases Option.some.inj hstep2
                    obtain ⟨⟨r3, t3⟩, _, q4, hq4, hrun1⟩ := mbody_bind_read_ok hrun1
                    rw [hq4] at hrel3
                    cases hrel3 with | cons hr3 hrel4 =>
                    cases hr3 with | bufSeek hf3 =>
                    cases r3 with
                    | Err e =>
                      obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
                      rw [← hq] at hrel4
                      cases Result.ok_injective hfin
                      exact ⟨_, hrel4, fun _ h => by cases h⟩
                    | Ok v3 =>
                      obtain ⟨s3a, s3b, hs3a, hstep3, hs3b⟩ := hf3.2.2.2 rfl
                      rw [hs2b] at hs3a; cases Option.some.inj hs3a
                      dsimp only [Sink.seek] at hstep3
                      split at hstep3
                      · cases Option.some.inj hstep3
                        obtain ⟨⟨r4, t4⟩, _, q5, hq5, hrun1⟩ := mbody_bind_read_ok hrun1
                        rw [hq5] at hrel4
                        cases hrel4 with | cons hr4 hrel5 =>
                        cases hr4 with | bufFlush hf4 =>
                        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
                        rw [← hq] at hrel5
                        cases r4 with
                        | Err e =>
                          cases Result.ok_injective hfin
                          exact ⟨_, hrel5, fun _ h => by cases h⟩
                        | Ok _ =>
                          cases Result.ok_injective hfin
                          obtain ⟨s4a, s4b, hs4a, hstep4, hs4b⟩ := hf4.2.2.2 rfl
                          rw [hs3b] at hs4a; cases Option.some.inj hs4a
                          cases Option.some.inj hstep4
                          refine ⟨_, hrel5, fun bw' hbw' => ?_⟩
                          cases hbw'
                          refine ⟨_, hs4b, hcap0, ?_⟩
                          rcases p with ⟨w0, cnt, src0, src1⟩
                          exact writer_finish_loop0_byteBuf_ok hcap0 hvalPos hle himax hgt
                            hi1 hi2 hsm hhd1 hav hs1 hhd2 hs2 hhd3 hi3 hi6 hi7 hit hhd4 hoff hii hit1 hhd5
                      · cases hstep3
                · cases hstep1
          · cases hstep0)
    () (w, count, source) q res rest hrun σ σ_end s hrel hs

private theorem writer_finish_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {count : Usize} {source : U64 × U64}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.flat.writer.Writer.finish.i3707535569.LeapRefinement.Host.Twin.Bodies.L006_4
      w count source).eval
      (Twin.Body.Kernel.flat.writer.Writer.finish.i3707535569.LeapRefinement.Host.Twin.Bodies.L006_4
      w count source).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ bw', res = .Ok bw' →
        ∃ s_end, σ'.staged = some s_end ∧ s.pos ≤ U64.max ∧
          flat.writer.Writer.finish (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            (writerOfSink w s) count source = .ok (.Ok (byteBufOfSink s_end)) := by
  rw [Twin.Body.Kernel.flat.writer.Writer.finish.i3707535569.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  exact writer_finish_loop0_sim hrel hs hrun

/-! ### Part C1. Non-hint section writers (`write_packed_nodes` through `write_decls`) -/

private theorem write_packed_nodes_loop1_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {fn fb : alloc.vec.Vec U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hp : ArenaWF inp.t.scope.packed)
    (hfb : ArenaWF inp.t.scope.free_bounds)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_packed_nodes_loop1.i4074286243.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp fn fb).eval
      (Twin.Body.Kernel.snapshot.encode.write_packed_nodes_loop1.i4074286243.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp fn fb).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ w' fn' fb', res = .inl (w', fn', fb') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_packed_nodes_loop1
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp fn fb = .ok (.inl (writerOfSink w' s', fn', fb')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_packed_nodes_loop1.i4074286243.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × alloc.vec.Vec U32 × alloc.vec.Vec U32) →
      Cursor pureSignature →
      _root_.Sum
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
          alloc.vec.Vec U32 × alloc.vec.Vec U32)
        (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ArenaWF p.2.2.1.t.scope.packed →
      ArenaWF p.2.2.1.t.scope.free_bounds →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ w' fn' fb', res0 = .inl (w', fn', fb') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_packed_nodes_loop1
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
                  .ok (.inl (writerOfSink w' s', fn', fb'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hp0 hfb0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨it, w0, inp0, fn0, fb0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0
        cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' fn' fb' heq => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        refine ⟨s0, hs0, Nat.le_refl _, fun _ => ?_⟩
        rw [snapshot.encode.write_packed_nodes_loop1]
        simp only [hnext, Std.bind_ok, Std.uncurry]
      | some idx =>
        obtain ⟨pn, q1, hpn, hrun1⟩ := bind_body_ok hrun1
        have hpnSrc := scope_backend.Storage.packed_uncached_src hp0.base (SimpleReplies.allLegal hrel0) hpn
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hpn
        obtain ⟨pk, hpk, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨b, hb, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨fn1, it2⟩, hfn1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨b1, hb1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨fb1, q2, hfbRun, hrun1⟩ := MBody.evalWith_bind_ok hrun1
        have hfbStep : SimpleReplies pureClosures own σ0 q2 σ_e ∧
            (if b1 = true then do
              let i2 ← lift (UScalar.cast .U32 idx)
              let o1 ← scope_backend.Storage.free_bound_lookup inp0.t.scope i2
              let bound ← core.option.Option.expect o1 (toStr "saturated free bound")
              let i3 ← lift (UScalar.cast .U32 idx)
              let s ← lift (Array.to_slice (Array.make 2#usize ([i3, bound])))
              alloc.vec.Vec.extend_from_slice core.clone.CloneU32 fb0 s
            else Result.ok fb0) = .ok fb1 := by
          by_cases hb1t : b1 = true
          · rw [evalWith_dite_pos hb1t] at hfbRun
            obtain ⟨i2, hi2, hfbRun⟩ := bind_lift_ok hfbRun
            obtain ⟨o1, q2a, hlook, hfbRun⟩ := bind_body_ok hfbRun
            have hlookSrc := scope_backend.Storage.free_bound_lookup_src hp0 hfb0
              (SimpleReplies.allLegal hrel1) hlook
            have hrel2 := simpleReplies_after_stateless (by reads_within) hrel1 hlook
            obtain ⟨hrest, hq2⟩ := MBody.evalWith_lift_ok hfbRun
            rw [← hq2] at hrel2
            exact ⟨hrel2, by simp only [hb1t, ↓reduceIte, hi2, hlookSrc, Std.bind_ok] at hrest ⊢; exact hrest⟩
          · rw [evalWith_dite_neg hb1t] at hfbRun
            obtain ⟨hrest, hq2⟩ := MBody.evalWith_lift_ok hfbRun
            rw [← hq2] at hrel1
            exact ⟨hrel1, by simp only [hb1t]; exact hrest⟩
        obtain ⟨hrel2, hfb1⟩ := hfbStep
        obtain ⟨rawW, hrawW, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q3, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ3, hrel3, hu32Sim⟩ := writer_u32s_sim hrel2 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel3
          cases Result.ok_injective hfin
          exact ⟨σ3, hrel3, (fun p' hp' v hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          have hcall := MBody.evalWith_call_ok hrun1
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it2, w1, inp0, fn1, fb1) q3 res0 rest0
            hcall hp0 hfb0 σ3 σ_e s1 hrel3 hs1
          refine ⟨σ', hrel', herr, fun w' fn' fb' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' fn' fb' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_packed_nodes_loop1]
          simp only [hnext, hpnSrc, hpk, hb, hfn1, hb1, hfb1, hrawW, hsl,
            hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp, fn, fb) q res rest hrun hp hfb σ σ_end s hrel hs

private theorem write_packed_nodes_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hp : ArenaWF inp.t.scope.packed)
    (hfb : ArenaWF inp.t.scope.free_bounds)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_packed_nodes.i4222688448.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).eval
      (Twin.Body.Kernel.snapshot.encode.write_packed_nodes.i4222688448.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ fn' fb' w', res = (.Ok (fn', fb'), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_packed_nodes
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg = .ok (.Ok (fn', fb'), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_packed_nodes.i4222688448.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun1⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref
    rw [← hq0] at hrel; cases Result.ok_injective hfin0
    obtain ⟨st0, hst0, hrun1⟩ := body_bind_lift_ok hrun1
    obtain ⟨nlen, hnlen, hrun1⟩ := body_bind_lift_ok hrun1
    obtain ⟨lres, q2, hloop1, hrun1⟩ := body_bind_ok hrun1
    obtain ⟨σ2, hrel2, hloop1Err, hloop1Ok⟩ := write_packed_nodes_loop1_sim hp hfb hrel hs hloop1
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun1; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun fn' fb' w' heq => absurd (congrArg Prod.fst heq) (hloop1Err res rfl (fn', fb'))⟩
    | inl t1 =>
      rcases t1 with ⟨w2, fn2, fb2⟩
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloop1Buf⟩ := hloop1Ok w2 fn2 fb2 rfl
      refine ⟨σ2, hrel2, fun fn' fb' w' heq => ?_⟩
      obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hr)
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_packed_nodes
      simp only [hst0, hnlen, hloop1Buf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun1; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ _ _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨s2, hs2, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨it0, hit0, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨⟨inp1, fn1⟩, hloop0, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨i2, hi2, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨s3, hs3, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨fb1, hfb1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨i3, hi3, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨ns1, hns1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      have hi2Eq : i2 = i0 := Result.ok_injective (hi2.symm.trans hi0)
      have hi3Eq : i3 = i0 := Result.ok_injective (hi3.symm.trans hi0)
      subst i1 i2 i3
      have hloop0_ind : ∀ it fnA res0,
          snapshot.encode.write_packed_nodes_loop0 it w1 inp img fnA
            (alloc.vec.Vec.new U32) s2 i0 flat.PACKED_NODES flat.PACKED_NODES flat.FREE_NAMES = .ok res0 →
          res0.1 = inp ∧
          snapshot.encode.write_packed_nodes_loop0 it (writerOfSink w1 s1) inp img fnA
            (alloc.vec.Vec.new U32) s2 i0 flat.PACKED_NODES flat.PACKED_NODES flat.FREE_NAMES = .ok res0 := by
        intro it fnA res0 h
        let f2 := @snapshot.encode.write_packed_nodes_loop0 ByteBuf
        change res0.1 = inp ∧ f2 it (writerOfSink w1 s1) inp img fnA
          (alloc.vec.Vec.new U32) s2 i0 flat.PACKED_NODES flat.PACKED_NODES flat.FREE_NAMES = .ok res0
        revert it fnA res0 h
        partial_induct snapshot.encode.write_packed_nodes_loop0
        intro loop ih it fnA res0 h
        beta_reduce at h
        obtain ⟨⟨o, it'⟩, hnx, h⟩ := bind_eq_ok h
        cases o with
        | none =>
          cases Result.ok_injective h
          exact ⟨rfl, by dsimp only [f2]; rw [snapshot.encode.write_packed_nodes_loop0]; simp only [hnx, Std.bind_ok, Std.uncurry]⟩
        | some pair =>
          obtain ⟨j4, hj4, h⟩ := bind_eq_ok h
          obtain ⟨j5, hj5, h⟩ := bind_eq_ok h
          obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
          cases b0 with
          | false =>
            obtain ⟨heq1, hrec⟩ := ih _ _ _ h
            exact ⟨heq1, by
              dsimp only [f2]
              rw [snapshot.encode.write_packed_nodes_loop0]
              simp only [hnx, hj4, hj5, hb0, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry]
              exact hrec⟩
          | true =>
            obtain ⟨fn', hfn', h⟩ := bind_eq_ok h
            obtain ⟨heq1, hrec⟩ := ih _ _ _ h
            exact ⟨heq1, by
              dsimp only [f2]
              rw [snapshot.encode.write_packed_nodes_loop0]
              simp only [hnx, hj4, hj5, hb0, ↓reduceIte, hfn', Std.bind_ok, Std.uncurry]
              exact hrec⟩
      obtain ⟨hinp1, hloop0Buf⟩ := hloop0_ind it0 (alloc.vec.Vec.new U32) (inp1, fn1) hloop0
      subst hinp1
      obtain ⟨st0, hst0, hrun1⟩ := body_bind_lift_ok hrun1
      obtain ⟨nlen, hnlen, hrun1⟩ := body_bind_lift_ok hrun1
      obtain ⟨lres, q2, hloop1, hrun1⟩ := body_bind_ok hrun1
      obtain ⟨σ2, hrel2, hloop1Err, hloop1Ok⟩ := write_packed_nodes_loop1_sim hp hfb hrel1 hs1 hloop1
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun1; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun fn' fb' w' heq => absurd (congrArg Prod.fst heq) (hloop1Err res rfl (fn', fb'))⟩
      | inl t1 =>
        rcases t1 with ⟨w2, fn2, fb2⟩
        cases Result.ok_injective hfin
        obtain ⟨s2', hs2', hmono2, hloop1Buf⟩ := hloop1Ok w2 fn2 fb2 rfl
        refine ⟨σ2, hrel2, fun fn' fb' w' heq => ?_⟩
        obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hr)
        refine ⟨s2', hs2', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_packed_nodes
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hs2, hit0, hloop0Buf, hs3, hfb1,
          hns1, hst0, hnlen, hloop1Buf hcap, Std.bind_ok, Std.uncurry]

private theorem write_extra_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (he : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_extra_loop.i917474175.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp).eval
      (Twin.Body.Kernel.snapshot.encode.write_extra_loop.i917474175.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → p'.1 ≠ .Ok ()) ∧
      ∀ w', res = .inl w' →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_extra_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp = .ok (.inl (writerOfSink w' s')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_extra_loop.i917474175.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × parse.Input) →
      Cursor pureSignature →
      _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (core.result.Result Unit core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord p.2.2.t.scope.extra.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → p'.1 ≠ .Ok ()) ∧
          ∀ w', res0 = .inl w' →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_extra_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2 = .ok (.inl (writerOfSink w' s'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 he0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' heq => ?_⟩
        cases Sum.inl.inj heq
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_extra_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨pair, q1, hpRun, hrun1⟩ := bind_body_ok hrun1
        have hpSrc := scope_backend.Storage.extra_uncached_src he0 (SimpleReplies.allLegal hrel0) hpRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hpRun
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) he0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_extra_loop]
          simp only [hnext, hpSrc, hsl, hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp) q res rest hrun he σ σ_end s hrel hs

private theorem write_extra_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (he : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_extra.i4276139262.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).eval
      (Twin.Body.Kernel.snapshot.encode.write_extra.i4276139262.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_extra
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_extra.i4276139262.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel; cases Result.ok_injective hfin0
    obtain ⟨elen, helen, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_extra_loop_sim he hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
    | inl w2 =>
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 rfl
      refine ⟨σ2, hrel2, fun w' heq => ?_⟩
      cases (Prod.mk.inj heq).2
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_extra
      simp only [helen, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨st1, hst1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      subst hi1Eq
      obtain ⟨elen, helen, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_extra_loop_sim he hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
      | inl w2 =>
        cases Result.ok_injective hfin
        obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 rfl
        refine ⟨σ2, hrel2, fun w' heq => ?_⟩
        cases (Prod.mk.inj heq).2
        refine ⟨s2, hs2, Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_extra
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hst1, helen, hloopBuf hcap,
          Std.bind_ok, Std.uncurry]

private theorem write_level_args_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hla : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_level_args_loop.i2061935249.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp).eval
      (Twin.Body.Kernel.snapshot.encode.write_level_args_loop.i2061935249.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → p'.1 ≠ .Ok ()) ∧
      ∀ w', res = .inl w' →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_level_args_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp = .ok (.inl (writerOfSink w' s')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_level_args_loop.i2061935249.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × parse.Input) →
      Cursor pureSignature →
      _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (core.result.Result Unit core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord p.2.2.t.scope.level_args.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → p'.1 ≠ .Ok ()) ∧
          ∀ w', res0 = .inl w' →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_level_args_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2 = .ok (.inl (writerOfSink w' s'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hla0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' heq => ?_⟩
        cases Sum.inl.inj heq
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_level_args_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨wd, q1, hwRun, hrun1⟩ := bind_body_ok hrun1
        have hwSrc := scope_backend.Storage.level_args_uncached_src hla0 (SimpleReplies.allLegal hrel0) hwRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hwRun
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) hla0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_level_args_loop]
          simp only [hnext, hwSrc, hsl, hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp) q res rest hrun hla σ σ_end s hrel hs

private theorem write_level_args_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hla : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_level_args.i3224018350.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).eval
      (Twin.Body.Kernel.snapshot.encode.write_level_args.i3224018350.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_level_args
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_level_args.i3224018350.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel; cases Result.ok_injective hfin0
    obtain ⟨lalen, hlalen, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_level_args_loop_sim hla hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
    | inl w2 =>
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 rfl
      refine ⟨σ2, hrel2, fun w' heq => ?_⟩
      cases (Prod.mk.inj heq).2
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_level_args
      simp only [hlalen, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨st1, hst1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      subst hi1Eq
      obtain ⟨lalen, hlalen, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_level_args_loop_sim hla hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
      | inl w2 =>
        cases Result.ok_injective hfin
        obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 rfl
        refine ⟨σ2, hrel2, fun w' heq => ?_⟩
        cases (Prod.mk.inj heq).2
        refine ⟨s2, hs2, Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_level_args
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hst1, hlalen, hloopBuf hcap,
          Std.bind_ok, Std.uncurry]

private theorem write_wide_masks_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_wide_masks_loop.i880387516.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp).eval
      (Twin.Body.Kernel.snapshot.encode.write_wide_masks_loop.i880387516.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → p'.1 ≠ .Ok ()) ∧
      ∀ w', res = .inl w' →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_wide_masks_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp = .ok (.inl (writerOfSink w' s')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_wide_masks_loop.i880387516.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × parse.Input) →
      Cursor pureSignature →
      _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (core.result.Result Unit core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord p.2.2.t.scope.wide_masks.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → p'.1 ≠ .Ok ()) ∧
          ∀ w', res0 = .inl w' →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_wide_masks_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2 = .ok (.inl (writerOfSink w' s'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hwm0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' heq => ?_⟩
        cases Sum.inl.inj heq
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_wide_masks_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨wd, q1, hwRun, hrun1⟩ := bind_body_ok hrun1
        have hwSrc := scope_backend.Storage.wide_masks_uncached_src hwm0 (SimpleReplies.allLegal hrel0) hwRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hwRun
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu64, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu64Sim⟩ := writer_u64s_sim hrel1 hs0 hu64
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu64Buf⟩ := hu64Sim w1 rfl
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) hwm0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_wide_masks_loop]
          simp only [hnext, hwSrc, hsl, hu64Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp) q res rest hrun hwm σ σ_end s hrel hs

private theorem write_wide_masks_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hwm : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_wide_masks.i110988543.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).eval
      (Twin.Body.Kernel.snapshot.encode.write_wide_masks.i110988543.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_wide_masks
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg = .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_wide_masks.i110988543.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel; cases Result.ok_injective hfin0
    obtain ⟨wmlen, hwmlen, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_wide_masks_loop_sim hwm hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
    | inl w2 =>
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 rfl
      refine ⟨σ2, hrel2, fun w' heq => ?_⟩
      cases (Prod.mk.inj heq).2
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_wide_masks
      simp only [hwmlen, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨st1, hst1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      subst hi1Eq
      obtain ⟨wmlen, hwmlen, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_wide_masks_loop_sim hwm hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
      | inl w2 =>
        cases Result.ok_injective hfin
        obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 rfl
        refine ⟨σ2, hrel2, fun w' heq => ?_⟩
        cases (Prod.mk.inj heq).2
        refine ⟨s2, hs2, Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_wide_masks
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hst1, hwmlen, hloopBuf hcap,
          Std.bind_ok, Std.uncurry]

private theorem write_nats_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {pool : snapshot.encode.Pools}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)}
    (hn : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_nats_loop.i3135769782.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp pool).eval
      (Twin.Body.Kernel.snapshot.encode.write_nats_loop.i3135769782.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp pool).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → p'.1 ≠ .Ok ()) ∧
      ∀ w' pool', res = .inl (w', pool') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_nats_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp pool = .ok (.inl (writerOfSink w' s', pool')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_nats_loop.i3135769782.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × snapshot.encode.Pools) →
      Cursor pureSignature →
      _root_.Sum
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
        (core.result.Result Unit core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord p.2.2.1.t.scope.nats.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → p'.1 ≠ .Ok ()) ∧
          ∀ w' pool', res0 = .inl (w', pool') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_nats_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2 = .ok (.inl (writerOfSink w' s', pool'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hn0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0, pl0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' pl' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_nats_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨nat, q1, hnRun, hrun1⟩ := bind_body_ok hrun1
        have hnSrc := scope_backend.Storage.nat_uncached_src hn0 (SimpleReplies.allLegal hrel0) hnRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hnRun
        obtain ⟨a0, ha0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨bu, hbu, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨v, hv, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨rec0, pl1⟩, hpl1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0, pl1) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) hn0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' pl' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' pl' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_nats_loop]
          simp only [hnext, hnSrc, ha0, hbu, hv, hpl1, hsl,
            hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp, pool) q res rest hrun hn σ σ_end s hrel hs

private theorem write_nats_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)} {pool : snapshot.encode.Pools}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools}
    (hn : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_nats.i3130138726.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool).eval
      (Twin.Body.Kernel.snapshot.encode.write_nats.i3130138726.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w' pool', res = (.Ok (), w', pool') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_nats
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg pool = .ok (.Ok (), writerOfSink w' s', pool') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_nats.i3130138726.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel; cases Result.ok_injective hfin0
    obtain ⟨nlen, hnlen, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_nats_loop_sim hn hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
    | inl t1 =>
      rcases t1 with ⟨w2, pl2⟩
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 pl2 rfl
      refine ⟨σ2, hrel2, fun w' pl' heq => ?_⟩
      obtain ⟨_, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_nats
      simp only [hnlen, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨st1, hst1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      subst hi1Eq
      obtain ⟨nlen, hnlen, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_nats_loop_sim hn hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
      | inl t1 =>
        rcases t1 with ⟨w2, pl2⟩
        cases Result.ok_injective hfin
        obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 pl2 rfl
        refine ⟨σ2, hrel2, fun w' pl' heq => ?_⟩
        obtain ⟨_, heq2⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
        refine ⟨s2, hs2, Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_nats
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hst1, hnlen, hloopBuf hcap,
          Std.bind_ok, Std.uncurry]

private theorem write_strs_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {pool : snapshot.encode.Pools}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)}
    (hstr : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_strs_loop.i4124934941.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp pool).eval
      (Twin.Body.Kernel.snapshot.encode.write_strs_loop.i4124934941.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp pool).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → p'.1 ≠ .Ok ()) ∧
      ∀ w' pool', res = .inl (w', pool') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_strs_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp pool = .ok (.inl (writerOfSink w' s', pool')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_strs_loop.i4124934941.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × snapshot.encode.Pools) →
      Cursor pureSignature →
      _root_.Sum
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
        (core.result.Result Unit core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord p.2.2.1.t.scope.strs.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → p'.1 ≠ .Ok ()) ∧
          ∀ w' pool', res0 = .inl (w', pool') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_strs_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2 = .ok (.inl (writerOfSink w' s', pool'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hstr0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0, pl0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' pl' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_strs_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨txt, q1, htRun, hrun1⟩ := bind_body_ok hrun1
        have htSrc := scope_backend.Storage.str_uncached_src hstr0 (SimpleReplies.allLegal hrel0) htRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 htRun
        obtain ⟨a0, ha0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sv, hsv, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨bs, hbs, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨rec0, pl1⟩, hpl1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0, pl1) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) hstr0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' pl' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' pl' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_strs_loop]
          simp only [hnext, htSrc, ha0, hsv, hbs, hpl1, hsl,
            hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp, pool) q res rest hrun hstr σ σ_end s hrel hs

private theorem write_strs_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)} {pool : snapshot.encode.Pools}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools}
    (hstr : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_strs.i2166980815.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool).eval
      (Twin.Body.Kernel.snapshot.encode.write_strs.i2166980815.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w' pool', res = (.Ok (), w', pool') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_strs
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg pool = .ok (.Ok (), writerOfSink w' s', pool') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_strs.i2166980815.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel; cases Result.ok_injective hfin0
    obtain ⟨slen, hslen, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_strs_loop_sim hstr hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
    | inl t1 =>
      rcases t1 with ⟨w2, pl2⟩
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 pl2 rfl
      refine ⟨σ2, hrel2, fun w' pl' heq => ?_⟩
      obtain ⟨_, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_strs
      simp only [hslen, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨st1, hst1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      subst hi1Eq
      obtain ⟨slen, hslen, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_strs_loop_sim hstr hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl)⟩
      | inl t1 =>
        rcases t1 with ⟨w2, pl2⟩
        cases Result.ok_injective hfin
        obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 pl2 rfl
        refine ⟨σ2, hrel2, fun w' pl' heq => ?_⟩
        obtain ⟨_, heq2⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
        refine ⟨s2, hs2, Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_strs
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hst1, hslen, hloopBuf hcap,
          Std.bind_ok, Std.uncurry]

private theorem write_levels_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {lh : alloc.vec.Vec U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × alloc.vec.Vec U32)
      (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hlv : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_levels_loop.i2470162820.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp lh).eval
      (Twin.Body.Kernel.snapshot.encode.write_levels_loop.i2470162820.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp lh).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ w' lh', res = .inl (w', lh') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_levels_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp lh = .ok (.inl (writerOfSink w' s', lh')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_levels_loop.i2470162820.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × alloc.vec.Vec U32) →
      Cursor pureSignature →
      _root_.Sum
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × alloc.vec.Vec U32)
        (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord p.2.2.1.t.u.levels.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ w' lh', res0 = .inl (w', lh') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_levels_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2 = .ok (.inl (writerOfSink w' s', lh'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hlv0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0, lh0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' lh' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_levels_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨er, q1, herRun, hrun1⟩ := bind_body_ok hrun1
        have herSrc := storage.producer.Arena.get_uncached_levels_src hlv0 (SimpleReplies.allLegal hrel0) herRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 herRun
        obtain ⟨lv, hlv', hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨a0, ha0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' v hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨h2, hh2, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨⟨_, back⟩, hback, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0, back h2) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) hlv0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' lh' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' lh' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_levels_loop]
          simp only [hnext, herSrc, hlv', ha0, hsl, hu32Buf (Nat.le_trans hmono2 hcap),
            hh2, hback, Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp, lh) q res rest hrun hlv σ σ_end s hrel hs

private theorem write_levels_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hlv : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_levels.i2278025405.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).eval
      (Twin.Body.Kernel.snapshot.encode.write_levels.i2278025405.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ lh' w', res = (.Ok lh', w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_levels
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg = .ok (.Ok lh', writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_levels.i2278025405.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨tot, htot, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel
    obtain ⟨v, hv, hfin0⟩ := bind_eq_ok hfin0; cases Result.ok_injective hfin0
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_levels_loop_sim hlv hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun lh' w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl lh')⟩
    | inl t1 =>
      rcases t1 with ⟨w2, lh2⟩
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 lh2 rfl
      refine ⟨σ2, hrel2, fun lh' w' heq => ?_⟩
      obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
      cases core.result.Result.Ok.inj hr
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_levels
      simp only [htot, hv, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨bl, hbl, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨i2, hi2, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨s2, hs2, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨v, hv, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      have hi2Eq : i2 = i0 := Result.ok_injective (hi2.symm.trans hi0)
      subst hi1Eq; subst hi2Eq
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_levels_loop_sim hlv hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun lh' w' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl lh')⟩
      | inl t1 =>
        rcases t1 with ⟨w2, lh2⟩
        cases Result.ok_injective hfin
        obtain ⟨s2', hs2', hmono2, hloopBuf⟩ := hloopOk w2 lh2 rfl
        refine ⟨σ2, hrel2, fun lh' w' heq => ?_⟩
        obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
        cases core.result.Result.Ok.inj hr
        refine ⟨s2', hs2', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_levels
        simp only [htot, hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hbl, hs2, hv, hloopBuf hcap,
          Std.bind_ok, Std.uncurry]

private theorem write_names_loop_sim {own : Option InputId}
    {iter : core.ops.range.Range Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {pool : snapshot.encode.Pools}
    {nh dh : alloc.vec.Vec U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        snapshot.encode.Pools × alloc.vec.Vec U32 × alloc.vec.Vec U32)
      (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)}
    (hnk : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnm : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_names_loop.i3259988360.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp pool nh dh).eval
      (Twin.Body.Kernel.snapshot.encode.write_names_loop.i3259988360.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp pool nh dh).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ w' pool' nh' dh', res = .inl (w', pool', nh', dh') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_names_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp pool nh dh =
              .ok (.inl (writerOfSink w' s', pool', nh', dh')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_names_loop.i3259988360.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range Usize ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × snapshot.encode.Pools × alloc.vec.Vec U32 × alloc.vec.Vec U32) →
      Cursor pureSignature →
      _root_.Sum
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
          snapshot.encode.Pools × alloc.vec.Vec U32 × alloc.vec.Vec U32)
        (core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord p.2.2.1.env.name_keys.base →
      FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.2.2.1.env.names.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ w' pool' nh' dh', res0 = .inl (w', pool', nh', dh') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_names_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
                  .ok (.inl (writerOfSink w' s', pool', nh', dh'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hnk0 hnm0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, inp0, pl0, nh0, dh0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' pl' nh' dh' heq => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_names_loop]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some idx =>
        obtain ⟨a0, ha0, hrun1⟩ := bind_lift_ok hrun1
        have ha0Eq : a0 = inp0.env.name_keys := (Result.ok_injective ha0).symm
        obtain ⟨key, q1, hkRun, hrun1⟩ := bind_body_ok hrun1
        have hkSrc := storage.producer.Arena.get_uncached_name_keys_src (ha0Eq ▸ hnk0)
          (SimpleReplies.allLegal hrel0) hkRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hkRun
        obtain ⟨a1, ha1, hrun1⟩ := bind_lift_ok hrun1
        have ha1Eq : a1 = inp0.env.names := (Result.ok_injective ha1).symm
        obtain ⟨dispStr, q2, hdRun, hrun1⟩ := bind_body_ok hrun1
        have hdSrc := storage.producer.Arena.get_uncached_names_src (ha1Eq ▸ hnm0)
          (SimpleReplies.allLegal hrel1) hdRun
        have hrel2 := simpleReplies_after_stateless (by reads_within) hrel1 hdRun
        obtain ⟨nk, hnk', hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨pl1, tag, pre, comp⟩, hcomp, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨a2, ha2, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s0v, hs0v, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s1v, hs1v, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨disp, pl2⟩, hdisp, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i1, hi1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i2, hi2, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i3, hi3, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i4, hi4, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i5, hi5, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i6, hi6, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q3, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ3, hrel3, hu32Sim⟩ := writer_u32s_sim hrel2 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel3; cases Result.ok_injective hfin
          exact ⟨σ3, hrel3, (fun p' hp' v hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ _ _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨nk1, hnk1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨i7, hi7, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨⟨_, back0⟩, hback0, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨a3, ha3, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨i8, hi8, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨⟨_, back1⟩, hback1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, inp0, pl2, back0 i7, back1 i8) q3 res0 rest0
            (MBody.evalWith_call_ok hrun1) hnk0 hnm0 σ3 σ_e s1 hrel3 hs1
          refine ⟨σ', hrel', herr, fun w' pl' nh' dh' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' pl' nh' dh' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          have hnk1Eq : nk1 = nk := Result.ok_injective (hnk1.symm.trans hnk')
          have ha3Eq : a3 = a2 := Result.ok_injective (ha3.symm.trans ha2)
          subst hnk1Eq; subst ha3Eq
          rw [snapshot.encode.write_names_loop]
          simp only [hnext, ha0, hkSrc, ha1, hdSrc, hnk', hcomp, ha2, hs0v, hs1v, hdisp,
            hi1, hi2, hi3, hi4, hi5, hi6, hsl, hu32Buf (Nat.le_trans hmono2 hcap),
            hi7, hback0, hi8, hback1, Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp, pool, nh, dh) q res rest hrun hnk hnm σ σ_end s hrel hs

private theorem write_names_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {pool : snapshot.encode.Pools} {totNames : Usize}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools}
    (hnk : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnm : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_names.i3401450056.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool totNames).eval
      (Twin.Body.Kernel.snapshot.encode.write_names.i3401450056.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool totNames).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ nh' dh' w' pool', res = (.Ok (nh', dh'), w', pool') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_names
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg pool totNames =
              .ok (.Ok (nh', dh'), writerOfSink w' s', pool') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_names.i3401450056.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st, q1, hpref, hrun⟩ := body_bind_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel
    obtain ⟨v, hv, hfin0⟩ := bind_eq_ok hfin0
    obtain ⟨v1, hv1, hfin0⟩ := bind_eq_ok hfin0; cases Result.ok_injective hfin0
    have hv1Eq : v1 = v := Result.ok_injective (hv1.symm.trans hv)
    subst hv1Eq
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_names_loop_sim hnk hnm hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun nh' dh' w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl (nh', dh'))⟩
    | inl t1 =>
      rcases t1 with ⟨w2, pl2, nh2, dh2⟩
      cases Result.ok_injective hfin
      obtain ⟨s2, hs2, hmono2, hloopBuf⟩ := hloopOk w2 pl2 nh2 dh2 rfl
      refine ⟨σ2, hrel2, fun nh' dh' w' pl' heq => ?_⟩
      obtain ⟨hr, heq2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      refine ⟨s2, hs2, hmono2, fun hcap => ?_⟩
      unfold snapshot.encode.write_names
      simp only [hv, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨sl, hsl, hpref⟩ := body_bind_lift_ok hpref
    obtain ⟨⟨r, w1⟩, q1a, hput, hpref⟩ := body_bind_ok hpref
    obtain ⟨σ1, hrel1, hputSim⟩ := writer_put_sim hrel hs hput
    cases r with
    | Err e =>
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1; cases Result.ok_injective hfin0
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun _ _ _ _ heq => by cases (Prod.mk.inj heq).1⟩
    | Ok _ =>
      obtain ⟨s1, hs1, hmono1, hputBuf⟩ := hputSim w1 rfl
      obtain ⟨hfin0, hq0⟩ := body_lift_ok hpref; rw [← hq0] at hrel1
      obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨bl, hbl, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨i2, hi2, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨s2, hs2, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨v, hv, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨i3, hi3, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨s3, hs3, hfin0⟩ := bind_eq_ok hfin0
      obtain ⟨v1, hv1, hfin0⟩ := bind_eq_ok hfin0
      cases Result.ok_injective hfin0
      have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
      have hi2Eq : i2 = i0 := Result.ok_injective (hi2.symm.trans hi0)
      have hi3Eq : i3 = i0 := Result.ok_injective (hi3.symm.trans hi0)
      subst i1 i2 i3
      obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_names_loop_sim hnk hnm hrel1 hs1 hloop
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
      cases lres with
      | inr p' =>
        cases Result.ok_injective hfin
        exact ⟨σ2, hrel2, fun nh' dh' w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl (nh', dh'))⟩
      | inl t1 =>
        rcases t1 with ⟨w2, pl2, nh2, dh2⟩
        cases Result.ok_injective hfin
        obtain ⟨s2', hs2', hmono2, hloopBuf⟩ := hloopOk w2 pl2 nh2 dh2 rfl
        refine ⟨σ2, hrel2, fun nh' dh' w' pl' heq => ?_⟩
        obtain ⟨hr, heq2⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hr)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
        refine ⟨s2', hs2', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
        unfold snapshot.encode.write_names
        simp only [hi0, hsl, hputBuf (Nat.le_trans hmono2 hcap), hbl, hs2, hv, hs3, hv1,
          hloopBuf hcap, Std.bind_ok, Std.uncurry]

private theorem write_decls_loop0_sim {own : Option InputId}
    {iter : alloc.vec.into_iter.IntoIter (U32 × storage.producer.SortedSource)}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {pool : snapshot.encode.Pools} {written : Usize}
    {declIdx : alloc.vec.Vec U32}
    {decls : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        snapshot.encode.Pools × alloc.vec.Vec U32)
      (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)}
    (hd : ∀ fm, decls.flat = some fm → FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.entries)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_decls_loop0.i2404407297.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w pool written declIdx decls).eval
      (Twin.Body.Kernel.snapshot.encode.write_decls_loop0.i2404407297.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w pool written declIdx decls).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ w' pool' di', res = .inl (w', pool', di') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_decls_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) pool written declIdx decls =
              .ok (.inl (writerOfSink w' s', pool', di')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_decls_loop0.i2404407297.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (alloc.vec.into_iter.IntoIter (U32 × storage.producer.SortedSource) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        snapshot.encode.Pools × Usize × alloc.vec.Vec U32 ×
        storage.Map U32 (alloc.sync.Arc env.Decl)) →
      Cursor pureSignature →
      _root_.Sum
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
          snapshot.encode.Pools × alloc.vec.Vec U32)
        (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      (∀ fm, p.2.2.2.2.2.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.entries) →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ w' pool' di', res0 = .inl (w', pool', di') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_decls_loop0
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
                  .ok (.inl (writerOfSink w' s', pool', di'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hd0 σ0 σ_e s0 hrel0 hs0 => by
      cases i; rcases p with ⟨it, w0, pl0, wr0, di0, ds0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' pl' di' heq => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_decls_loop0]; simp only [hnext, Std.bind_ok, Std.uncurry]⟩
      | some pr =>
        rcases pr with ⟨nm, src⟩
        obtain ⟨d, q1, hdRun, hrun1⟩ := bind_body_ok hrun1
        have hdSrc := storage.producer.Map.get_sorted_value_uncached_decls_src hd0
          (SimpleReplies.allLegal hrel0) hdRun
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hdRun
        obtain ⟨a0, ha0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨d1, hd1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨rec0, pl1⟩, hrec0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨wr1, hwr1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i0, hi0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨i1, hi1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨_, back⟩, hback, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q2, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2; cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, (fun p' hp' v hc => by cases Sum.inr.inj hp'; cases hc),
            (fun _ _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (it1, w1, pl1, wr1, back i0, ds0) q2 res0 rest0
            (MBody.evalWith_call_ok hrun1) hd0 σ2 σ_e s1 hrel2 hs1
          refine ⟨σ', hrel', herr, fun w' pl' di' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' pl' di' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_decls_loop0]
          simp only [hnext, hdSrc, ha0, hd1, hrec0, hwr1, hi0, hi1, hback, hsl,
            hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, pool, written, declIdx, decls) q res rest hrun hd σ σ_end s hrel hs

private theorem write_decls_loop1_loop0_writer_indep
    {W1 W2 : Type} (w1 : flat.writer.Writer W1) (w2 : flat.writer.Writer W2)
    (inp : parse.Input) (img : alloc.sync.Arc flat.Image) (pool : snapshot.encode.Pools)
    (tot wr : Usize) (di : alloc.vec.Vec U32) (bd : Slice U32) (bc : Usize)
    (ds : storage.Map U32 (alloc.sync.Arc env.Decl)) (loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl))
    (bi li i1 i2 : Usize) (i3 : flat.Image) (res : parse.Input × Usize)
    (h : snapshot.encode.write_decls_loop1_loop0 w1 inp img pool tot wr di bd bc ds loc bi li i1 i2 i3 = .ok res) :
    snapshot.encode.write_decls_loop1_loop0 w2 inp img pool tot wr di bd bc ds loc bi li i1 i2 i3 = .ok res := by
  let f2 := @snapshot.encode.write_decls_loop1_loop0 W2
  change f2 w2 inp img pool tot wr di bd bc ds loc bi li i1 i2 i3 = .ok res
  revert w1 inp img pool tot wr di bd bc ds loc bi li i1 i2 i3 res h
  partial_induct snapshot.encode.write_decls_loop1_loop0
  intro loop ih w1 inp img pool tot wr di bd bc ds loc bi li i1 i2 i3 res h
  beta_reduce at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  by_cases hlt : bi < bc
  · simp only [hlt, ↓reduceIte] at hs0
    obtain ⟨i4, hi4, hs0⟩ := bind_eq_ok hs0
    obtain ⟨i5, hi5, hs0⟩ := bind_eq_ok hs0
    obtain ⟨b, hb, hs0⟩ := bind_eq_ok hs0
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      cases Result.ok_injective hs0
      cases Result.ok_injective h
      dsimp only [f2]
      rw [snapshot.encode.write_decls_loop1_loop0]
      simp only [hlt, ↓reduceIte, hi4, hi5, hb, Bool.false_eq_true, Std.bind_ok]
    | true =>
      simp only [↓reduceIte] at hs0
      obtain ⟨bi1, hbi1, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      dsimp only [f2]
      rw [snapshot.encode.write_decls_loop1_loop0]
      simp only [hlt, ↓reduceIte, hi4, hi5, hb, hbi1, Std.bind_ok]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · simp only [hlt, ↓reduceIte] at hs0
    cases Result.ok_injective hs0
    cases Result.ok_injective h
    dsimp only [f2]
    rw [snapshot.encode.write_decls_loop1_loop0]
    simp only [hlt, ↓reduceIte, Std.bind_ok]

private theorem write_decls_loop1_base_step {own : Option InputId}
    {I : Type} {In Out : I → Type}
    {calls : ∀ i, In i → Core pureSignature (Out i)}
    {w0 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {pl0 : snapshot.encode.Pools} {wr0 : Usize} {di0 : alloc.vec.Vec U32}
    {bd0 : Slice U32} {bc0 : Usize} {loc0 : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)}
    {bi1 li0 : Usize} {σ0 σ_e : ReplyState} {s0 : Sink} {q0 q1 : Cursor pureSignature}
    {s1 : _root_.Sum Unit
      (_root_.Sum
        (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
          snapshot.encode.Pools × Usize × alloc.vec.Vec U32 × Usize × Usize))}
    (hrel0 : SimpleReplies pureClosures own σ0 q0 σ_e)
    (hs0 : σ0.staged = some s0)
    (hs1Run : MBody.evalWith calls
      (if _ : bi1 < bc0 then
        (MBody.lift (if li0 = loc0.len then Result.ok (Sum.inl ()) else do
          let i6 ← lift (Usize.wrapping_mul bi1 8#usize)
          let i7 ← Slice.index_usize bd0 i6
          let (i8, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × alloc.sync.Arc env.Decl)) loc0 li0
          if i7 < i8 then Result.ok (Sum.inl ()) else Result.ok (Sum.inr ()))).bind fun s2 =>
        Sum.casesOn s2
          (fun _ =>
            (MBody.lift (lift (Usize.wrapping_mul bi1 8#usize))).bind fun i6 =>
            (MBody.lift (lift (Usize.wrapping_mul bi1 8#usize))).bind fun i7 =>
            (MBody.lift (lift (Usize.wrapping_add i7 8#usize))).bind fun i8 =>
            (MBody.lift (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) bd0 { start := i6, «end» := i8 })).bind fun rec0 =>
            (MBody.lift (lift (Usize.wrapping_add wr0 1#usize))).bind fun wr1 =>
            (MBody.lift (snapshot.encode.narrow wr1)).bind fun i9 =>
            (MBody.lift (Slice.index_usize rec0 0#usize)).bind fun i10 =>
            (MBody.lift (lift (UScalar.cast .Usize i10))).bind fun i11 =>
            (MBody.lift (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) di0 i11)).bind fun a =>
            (MBody.ofBody (Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4 w0 flat.DECLS rec0)).bind fun a1 =>
            MBody.lift (match a1.1 with
              | .Ok _ => do
                let bi2 ← lift (Usize.wrapping_add bi1 1#usize)
                Result.ok (Sum.inr (Sum.inr (a1.2, pl0, wr1, a.2 i9, bi2, li0)))
              | .Err e => Result.ok (Sum.inr (Sum.inl (core.result.Result.Err e, a1.2, pl0)))))
          (fun _ => MBody.lift (Result.ok (Sum.inl ())))
      else MBody.lift (Result.ok (Sum.inl ())))
      (MBody.entry _) q0 = .ok (s1, q1)) :
    ∃ σ1, SimpleReplies pureClosures own σ1 q1 σ_e ∧
      (∀ p', s1 = .inr (.inl p') → ∀ v, p'.1 ≠ .Ok v) ∧
      (s1 = .inl () → σ1 = σ0 ∧
        (bi1 < bc0 →
          (if li0 = loc0.len then Result.ok (Sum.inl ()) else do
            let i6 ← lift (Usize.wrapping_mul bi1 8#usize)
            let i7 ← Slice.index_usize bd0 i6
            let (i8, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × alloc.sync.Arc env.Decl)) loc0 li0
            if i7 < i8 then Result.ok (Sum.inl ()) else Result.ok (Sum.inr ())) = Result.ok (Sum.inr ()))) ∧
      (∀ w1 pl1 wr1 di1 bi2 li1, s1 = .inr (.inr (w1, pl1, wr1, di1, bi2, li1)) →
        ∃ s1', σ1.staged = some s1' ∧ s0.pos ≤ s1'.pos ∧
          ∃ (_ : bi1 < bc0) (i6 i8 : Usize) (rec0 : Slice U32) (i9 i10 : U32) (i11 : Usize)
            (back : U32 → alloc.vec.Vec U32),
            (if li0 = loc0.len then Result.ok (Sum.inl ()) else do
              let i6 ← lift (Usize.wrapping_mul bi1 8#usize)
              let i7 ← Slice.index_usize bd0 i6
              let (i8, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × alloc.sync.Arc env.Decl)) loc0 li0
              if i7 < i8 then Result.ok (Sum.inl ()) else Result.ok (Sum.inr ())) = Result.ok (Sum.inl ()) ∧
            lift (Usize.wrapping_mul bi1 8#usize) = .ok i6 ∧
            lift (Usize.wrapping_add i6 8#usize) = .ok i8 ∧
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U32) bd0 { start := i6, «end» := i8 } = .ok rec0 ∧
            lift (Usize.wrapping_add wr0 1#usize) = .ok wr1 ∧
            snapshot.encode.narrow wr1 = .ok i9 ∧
            Slice.index_usize rec0 0#usize = .ok i10 ∧
            lift (UScalar.cast .Usize i10) = .ok i11 ∧
            (∃ v0, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) di0 i11 = .ok (v0, back)) ∧
            (∀ _hcap : s1'.pos ≤ U64.max,
              flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                (writerOfSink w0 s0) flat.DECLS rec0 = .ok (.Ok (), writerOfSink w1 s1')) ∧
            lift (Usize.wrapping_add bi1 1#usize) = .ok bi2 ∧
            pl1 = pl0 ∧ di1 = back i9 ∧ li1 = li0) := by
  by_cases hbi : bi1 < bc0
  · rw [evalWith_dite_pos hbi] at hs1Run
    obtain ⟨s2, hs2, hs1Run⟩ := bind_lift_ok hs1Run
    cases s2 with
    | inr _ =>
      obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
      rw [← hq] at hrel0; cases Result.ok_injective hfin
      exact ⟨σ0, hrel0, (fun _ h => by cases h),
        (fun _ => ⟨rfl, fun _ => hs2⟩), (fun _ _ _ _ _ _ h => by cases h)⟩
    | inl _ =>
      obtain ⟨i6, hi6, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨i7, hi7, hs1Run⟩ := bind_lift_ok hs1Run
      have hi7Eq : i7 = i6 := Result.ok_injective (hi7.symm.trans hi6)
      subst i7
      obtain ⟨i8, hi8, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨rec0, hrec0, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨wr1, hwr1, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨i9, hi9, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨i10, hi10, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨i11, hi11, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨⟨v0, back⟩, hback, hs1Run⟩ := bind_lift_ok hs1Run
      obtain ⟨⟨r, w1⟩, q1a, hu32, hs1Run⟩ := bind_body_ok hs1Run
      obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
      obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
      rw [← hq] at hrel1
      cases r with
      | Err e =>
        cases Result.ok_injective hfin
        exact ⟨σ1, hrel1, (fun p' hp' v hc => by cases Sum.inl.inj (Sum.inr.inj hp'); cases hc),
          (fun h => by cases h), (fun _ _ _ _ _ _ h => by cases h)⟩
      | Ok _ =>
        obtain ⟨bi2, hbi2, hfin⟩ := bind_eq_ok hfin
        cases Result.ok_injective hfin
        obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
        refine ⟨σ1, hrel1, (fun _ h => by cases h), (fun h => by cases h),
          fun w1' pl1' wr1' di1' bi2' li1' heq => ?_⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj heq))
        exact ⟨s1', hs1', hmono1, hbi, i6, i8, rec0, i9, i10, i11, back,
          hs2, hi6, hi8, hrec0, hwr1, hi9, hi10, hi11, ⟨v0, hback⟩, hu32Buf, hbi2, rfl, rfl, rfl⟩
  · rw [evalWith_dite_neg hbi] at hs1Run
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
    rw [← hq] at hrel0; cases Result.ok_injective hfin
    exact ⟨σ0, hrel0, (fun _ h => by cases h),
      (fun _ => ⟨rfl, fun hc => absurd hc hbi⟩), (fun _ _ _ _ _ _ h => by cases h)⟩

private theorem write_decls_loop1_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {img : alloc.sync.Arc flat.Image} {pool : snapshot.encode.Pools}
    {tot wr : Usize} {di : alloc.vec.Vec U32} {bd : Slice U32} {bc : Usize}
    {ds : storage.Map U32 (alloc.sync.Arc env.Decl)} {loc : alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl)}
    {bi li i1 i2 : Usize} {i3 : flat.Image}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        snapshot.encode.Pools × alloc.vec.Vec U32)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_decls_loop1.i3050025918.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp img pool tot wr di bd bc ds loc bi li i1 i2 i3).eval
      (Twin.Body.Kernel.snapshot.encode.write_decls_loop1.i3050025918.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp img pool tot wr di bd bc ds loc bi li i1 i2 i3).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ w' pool' di', res = .inr (w', pool', di') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_decls_loop1
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp img pool tot wr di bd bc ds loc bi li i1 i2 i3 =
              .ok (.inr (writerOfSink w' s', pool', di')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_decls_loop1.i3050025918.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × alloc.sync.Arc flat.Image × snapshot.encode.Pools ×
        Usize × Usize × alloc.vec.Vec U32 × Slice U32 × Usize ×
        storage.Map U32 (alloc.sync.Arc env.Decl) × alloc.vec.Vec (U32 × alloc.sync.Arc env.Decl) ×
        Usize × Usize × Usize × Usize × flat.Image) →
      Cursor pureSignature →
      _root_.Sum
        (core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools)
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
          snapshot.encode.Pools × alloc.vec.Vec U32) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ w' pool' di', res0 = .inr (w', pool', di') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_decls_loop1
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  (writerOfSink p.1 s0) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
                  p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 =
                  .ok (.inr (writerOfSink w' s', pool', di'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨w0, inp0, img0, pl0, tot0, wr0, di0, bd0, bc0, ds0, loc0, bi0, li0, j1, j2, j3⟩
      obtain ⟨sCond, hsCond, hrun1⟩ := bind_lift_ok hrun0
      cases sCond with
      | inr t =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        have hdone : ¬ (bi0 < bc0) ∧ ¬ (li0 < loc0.len) ∧ t = (w0, pl0, di0) := by
          by_cases h1 : bi0 < bc0
          · simp [h1] at hsCond
          · by_cases h2 : li0 < loc0.len
            · simp [h1, h2] at hsCond
            · simp only [h1, h2, ↓reduceIte, Result.ok.injEq, Sum.inr.injEq] at hsCond
              exact ⟨h1, h2, hsCond.symm⟩
        rcases hdone with ⟨hb1, hl1, rfl⟩
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' pl' di' heq => ?_⟩
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_decls_loop1.eq_1]
          simp only [hb1, hl1, ↓reduceIte, Std.bind_ok]⟩
      | inl _ =>
        have hcont : (if bi0 < bc0 then Result.ok (Sum.inl ())
            else if li0 < loc0.len then Result.ok (Sum.inl ())
            else Result.ok (Sum.inr (writerOfSink w0 s0, pl0, di0))) = Result.ok (Sum.inl ()) := by
          by_cases h1 : bi0 < bc0
          · simp [h1]
          · by_cases h2 : li0 < loc0.len
            · simp [h1, h2]
            · simp [h1, h2] at hsCond
        obtain ⟨⟨inp1, bi1⟩, hskip, hrun1⟩ := bind_lift_ok hrun1
        have hskipBuf := write_decls_loop1_loop0_writer_indep w0 (writerOfSink w0 s0)
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hskip
        obtain ⟨s1, q1, hs1Run, hrun1⟩ := MBody.evalWith_bind_ok hrun1
        obtain ⟨σ1, hrel1, hs1Err, hs1Inl, hs1Inr⟩ := write_decls_loop1_base_step hrel0 hs0 hs1Run
        obtain ⟨s2, q2, hs2Run, hrun1⟩ := MBody.evalWith_bind_ok hrun1
        cases s1 with
        | inr s1r =>
          obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hs2Run
          rw [← hq2] at hrel1
          have hs2Eq : s1r = s2 := Result.ok_injective hfin2
          subst hs2Eq
          obtain ⟨s3, hs3, hrun1⟩ := bind_lift_ok hrun1
          cases s1r with
          | inl p' =>
            cases Result.ok_injective hs3
            obtain ⟨hfin3, hq3⟩ := MBody.evalWith_lift_ok hrun1
            rw [← hq3] at hrel1; cases Result.ok_injective hfin3
            exact ⟨σ1, hrel1, (fun p'' hp'' v hc => by cases Sum.inl.inj hp''; exact hs1Err p' rfl v hc),
              (fun _ _ _ h => by cases h)⟩
          | inr t1 =>
            rcases t1 with ⟨w1, pl1, wr1, di1, bi2, li1⟩
            cases Result.ok_injective hs3
            obtain ⟨s1', hs1', hmono1, hbi, i6, i8, rec0, i9, i10, i11, back,
              hs2, hi6, hi8, hrec0, hwr1, hi9, hi10, hi11, ⟨v0, hback⟩, hu32Buf, hbi2, rfl, rfl, rfl⟩ :=
              hs1Inr w1 pl1 wr1 di1 bi2 li1 rfl
            obtain ⟨σ', hrel', herr, hrec⟩ := oracle ()
              (w1, inp1, img0, pl1, tot0, wr1, back i9, bd0, bc0, ds0, loc0, bi2, li1, j1, j2, j3)
              q2 res0 rest0 (MBody.evalWith_call_ok hrun1) σ1 σ_e s1' hrel1 hs1'
            refine ⟨σ', hrel', herr, fun w' pl' di' heq => ?_⟩
            obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' pl' di' heq
            refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
            rw [snapshot.encode.write_decls_loop1.eq_1]
            dsimp only
            rw [hcont, Std.bind_ok, hskipBuf, Std.bind_ok]
            dsimp only [Std.uncurry]
            simp only [hbi, ↓reduceIte]
            rw [hs2, Std.bind_ok]
            simp only [hi6, hi8, hrec0, hwr1, hi9, hi10, hi11,
              hback, hu32Buf (Nat.le_trans hmono2 hcap), hbi2, Std.bind_ok, Std.uncurry]
            exact hrecBuf hcap
        | inl _ =>
          obtain ⟨hσ1, hs1Skip⟩ := hs1Inl rfl
          subst hσ1
          by_cases hli : li0 < loc0.len
          · rw [evalWith_dite_pos hli] at hs2Run
            obtain ⟨⟨nm, d⟩, hloc, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨d1, hd1, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨⟨rec0, pl1⟩, hrec0, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨wr1, hwr1, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨i6, hi6, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨i7, hi7, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨⟨_, back⟩, hback, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨sl, hsl, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨⟨r, w1⟩, q2a, hu32, hs2Run⟩ := bind_body_ok hs2Run
            obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
            obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hs2Run
            rw [← hq2] at hrel2
            cases r with
            | Err e =>
              cases Result.ok_injective hfin2
              obtain ⟨s3, hs3, hrun1⟩ := bind_lift_ok hrun1
              cases Result.ok_injective hs3
              obtain ⟨hfin3, hq3⟩ := MBody.evalWith_lift_ok hrun1
              rw [← hq3] at hrel2; cases Result.ok_injective hfin3
              exact ⟨σ2, hrel2, (fun p' hp' v hc => by cases Sum.inl.inj hp'; cases hc),
                (fun _ _ _ h => by cases h)⟩
            | Ok _ =>
              obtain ⟨li1, hli1, hfin2⟩ := bind_eq_ok hfin2
              cases Result.ok_injective hfin2
              obtain ⟨s2', hs2', hmono2, hu32Buf⟩ := hu32Sim w1 rfl
              obtain ⟨s3, hs3, hrun1⟩ := bind_lift_ok hrun1
              cases Result.ok_injective hs3
              obtain ⟨σ', hrel', herr, hrec⟩ := oracle ()
                (w1, inp1, img0, pl1, tot0, wr1, back i6, bd0, bc0, ds0, loc0, bi1, li1, j1, j2, j3)
                q2 res0 rest0 (MBody.evalWith_call_ok hrun1) σ2 σ_e s2' hrel2 hs2'
              refine ⟨σ', hrel', herr, fun w' pl' di' heq => ?_⟩
              obtain ⟨s', hs', hmono3, hrecBuf⟩ := hrec w' pl' di' heq
              refine ⟨s', hs', Nat.le_trans hmono2 hmono3, fun hcap => ?_⟩
              rw [snapshot.encode.write_decls_loop1.eq_1]
              dsimp only
              rw [hcont, Std.bind_ok, hskipBuf, Std.bind_ok]
              dsimp only [Std.uncurry]
              by_cases hbi : bi1 < bc0
              · have hs2r := hs1Skip hbi
                simp only [hbi, ↓reduceIte]
                rw [hs2r, Std.bind_ok]
                simp only [hli, ↓reduceIte, hloc, hd1, hrec0, hwr1,
                  hi6, hi7, hback, hsl, hu32Buf (Nat.le_trans hmono3 hcap), hli1, Std.bind_ok, Std.uncurry]
                exact hrecBuf hcap
              · simp only [hbi, ↓reduceIte, hli, hloc, hd1, hrec0, hwr1,
                  hi6, hi7, hback, hsl, hu32Buf (Nat.le_trans hmono3 hcap), hli1, Std.bind_ok, Std.uncurry]
                exact hrecBuf hcap
          · rw [evalWith_dite_neg hli] at hs2Run
            obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hs2Run
            rw [← hq2] at hrel1; cases Result.ok_injective hfin2
            obtain ⟨s3, hs3, hrun1⟩ := bind_lift_ok hrun1
            cases Result.ok_injective hs3
            obtain ⟨σ', hrel', herr, hrec⟩ := oracle ()
              (w0, inp1, img0, pl0, tot0, wr0, di0, bd0, bc0, ds0, loc0, bi1, li0, j1, j2, j3)
              q2 res0 rest0 (MBody.evalWith_call_ok hrun1) σ1 σ_e s0 hrel1 hs0
            refine ⟨σ', hrel', herr, fun w' pl' di' heq => ?_⟩
            obtain ⟨s', hs', hmono3, hrecBuf⟩ := hrec w' pl' di' heq
            refine ⟨s', hs', hmono3, fun hcap => ?_⟩
            rw [snapshot.encode.write_decls_loop1.eq_1]
            dsimp only
            rw [hcont, Std.bind_ok, hskipBuf, Std.bind_ok]
            dsimp only [Std.uncurry]
            by_cases hbi : bi1 < bc0
            · have hs2r := hs1Skip hbi
              simp only [hbi, ↓reduceIte]
              rw [hs2r, Std.bind_ok]
              simp only [hli, ↓reduceIte, Std.bind_ok]
              exact hrecBuf hcap
            · simp only [hbi, ↓reduceIte, hli, Std.bind_ok]
              exact hrecBuf hcap)
    () (w, inp, img, pool, tot, wr, di, bd, bc, ds, loc, bi, li, i1, i2, i3) q res rest hrun σ σ_end s hrel hs

private theorem write_decls_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {baseImg : Option (alloc.sync.Arc flat.Image)}
    {pool : snapshot.encode.Pools} {totNames : Usize}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.vec.Vec U32) core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × snapshot.encode.Pools}
    (hd : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.entries)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_decls.i3254657093.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool totNames).eval
      (Twin.Body.Kernel.snapshot.encode.write_decls.i3254657093.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp baseImg pool totNames).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ di' w' pool', res = (.Ok di', w', pool') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_decls
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp baseImg pool totNames =
              .ok (.Ok di', writerOfSink w' s', pool') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_decls.i3254657093.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨di0, hdi0, hrun⟩ := body_bind_lift_ok hrun
  cases baseImg with
  | none =>
    obtain ⟨ds, hds, hrun⟩ := body_bind_lift_ok hrun
    have hdsEq : ds = inp.env.decls := (Result.ok_injective hds).symm
    obtain ⟨v, q1, hvRun, hrun⟩ := body_bind_ok hrun
    have hvSrc := storage.producer.Map.sorted_sources_uncached_decls_src (hdsEq ▸ hd)
      (SimpleReplies.allLegal hrel) hvRun
    have hrel1 := simpleReplies_after_stateless (by reads_within) hrel hvRun
    obtain ⟨it, hit, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q2, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hloopErr, hloopOk⟩ := write_decls_loop0_sim (hdsEq ▸ hd) hrel1 hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2
    cases lres with
    | inr p' =>
      cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun di' w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl di')⟩
    | inl t1 =>
      rcases t1 with ⟨w1, pl1, di1⟩
      cases Result.ok_injective hfin
      obtain ⟨s1, hs1, hmono1, hloopBuf⟩ := hloopOk w1 pl1 di1 rfl
      refine ⟨σ2, hrel2, fun di' w' pl' heq => ?_⟩
      obtain ⟨hr, heq2⟩ := Prod.mk.inj heq
      cases core.result.Result.Ok.inj hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
      unfold snapshot.encode.write_decls
      simp only [hdi0, hds, hvSrc, hit, hloopBuf hcap, Std.bind_ok, Std.uncurry]
  | some img =>
    obtain ⟨i0, hi0, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨bd, hbd, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨i1, hi1, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨bc, hbc, hrun⟩ := body_bind_lift_ok hrun
    have hi1Eq : i1 = i0 := Result.ok_injective (hi1.symm.trans hi0)
    subst hi1Eq
    obtain ⟨ds, hds, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨loc, hloc, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨lres, q1, hloop, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ1, hrel1, hloopErr, hloopOk⟩ := write_decls_loop1_sim hrel hs hloop
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1
    cases lres with
    | inl p' =>
      cases Result.ok_injective hfin
      exact ⟨σ1, hrel1, fun di' w' pl' heq => absurd (congrArg Prod.fst heq) (hloopErr res rfl di')⟩
    | inr t1 =>
      rcases t1 with ⟨w1, pl1, di1⟩
      cases Result.ok_injective hfin
      obtain ⟨s1, hs1, hmono1, hloopBuf⟩ := hloopOk w1 pl1 di1 rfl
      refine ⟨σ1, hrel1, fun di' w' pl' heq => ?_⟩
      obtain ⟨hr, heq2⟩ := Prod.mk.inj heq
      cases core.result.Result.Ok.inj hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
      unfold snapshot.encode.write_decls
      simp only [hdi0, hi0, hbd, hbc, hds, hloc, hloopBuf hcap, Std.bind_ok, Std.uncurry]

/-! ### Part C2. Hint writers and full `snapshot.encode.encode` simulation -/

private theorem stream_hint_table_fresh_loop_sim {own : Option InputId}
    {back : snapshot.encode.write_hints_fresh.closure_3 (alloc.io.buffered.bufwriter.BufWriter std.fs.File) → Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {bl : snapshot.encode.write_hints_fresh.closure_3 (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {buf : alloc.vec.Vec U32} {off : U32} {iter : core.ops.range.Range U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × Usize}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.i4055967501.LeapRefinement.Host.Twin.Bodies.L006_4
      back w bl buf off iter).eval
      (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.i4055967501.LeapRefinement.Host.Twin.Bodies.L006_4
      back w bl buf off iter).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ v w' b', res = (.Ok v, w', b') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              back (writerOfSink w s) bl buf off iter =
              .ok (.Ok v, writerOfSink w' s', b') := by
  rw [Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.i4055967501.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      ((snapshot.encode.write_hints_fresh.closure_3 (alloc.io.buffered.bufwriter.BufWriter std.fs.File) → Usize) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        snapshot.encode.write_hints_fresh.closure_3 (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        alloc.vec.Vec U32 × U32 × core.ops.range.Range U32) →
      Cursor pureSignature →
      core.result.Result U32 core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × Usize →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ v w' b', res0 = (.Ok v, w', b') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
                  .ok (.Ok v, writerOfSink w' s', b')
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨bk0, w0, ⟨st0, v0⟩, buf0, off0, it0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨buf1, hbuf1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q1, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel1
        cases r with
        | Err e =>
          cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun _ _ _ heq => by cases (Prod.mk.inj heq).1⟩
        | Ok _ =>
          cases Result.ok_injective hfin
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          refine ⟨σ1, hrel1, fun v w' b' heq => ?_⟩
          obtain ⟨hv, heq2⟩ := Prod.mk.inj heq
          cases core.result.Result.Ok.inj hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
          refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
          dsimp only
          rw [@snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.eq_1 ByteBuf
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            bk0 (writerOfSink w0 s0) (st0, v0) buf0 off0 it0]
          simp only [hnext, hbuf1, hu32Buf hcap, Std.bind_ok, Std.uncurry]
      | some nk =>
        obtain ⟨buf1, hbuf1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s1, q1, hs1Run, hrun1⟩ := MBody.evalWith_bind_ok hrun1
        have hs1Step : ∃ σ1, SimpleReplies pureClosures own σ1 q1 σ_e ∧
            (∀ r1 w1 i1 f1, s1 = .inr (r1, w1, i1, f1) → ∀ v, r1 ≠ .Ok v) ∧
            ∀ w1 buf2 it2, s1 = .inl (w1, buf2, it2) →
              ∃ s1', σ1.staged = some s1' ∧ s0.pos ≤ s1'.pos ∧
                ∀ _hcap : s1'.pos ≤ U64.max,
                  (if buf1.len = snapshot.encode.stream_hint_table.CHUNK then do
                    let (r, out1) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                      (ByteBuf.seekInst defaultIoErr) (writerOfSink w0 s0) flat.HINT_TABLE buf1.deref
                    match r with
                    | .Ok _ => do
                      let buf2 ← alloc.vec.Vec.clear alloc.alloc.Global buf1
                      Result.ok (Sum.inl (out1, buf2, it1))
                    | .Err e =>
                      Result.ok (Sum.inr (core.result.Result.Err e, out1, st0, fun i2 => bk0 (i2, v0)))
                  else Result.ok (Sum.inl (writerOfSink w0 s0, buf1, it1))) =
                  (Result.ok (Sum.inl (writerOfSink w1 s1', buf2, it2)) :
                    Result (_root_.Sum
                      (flat.writer.Writer ByteBuf × alloc.vec.Vec U32 × core.ops.range.Range U32)
                      (core.result.Result U32 core.io.error.Error × flat.writer.Writer ByteBuf ×
                        Usize × (Usize → Usize)))) := by
          by_cases hch : buf1.len = snapshot.encode.stream_hint_table.CHUNK
          · rw [evalWith_dite_pos hch] at hs1Run
            obtain ⟨⟨r, w1⟩, q1a, hu32, hs1Run⟩ := bind_body_ok hs1Run
            obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
            rw [← hq] at hrel1
            cases r with
            | Err e =>
              cases Result.ok_injective hfin
              exact ⟨σ1, hrel1, (fun _ _ _ _ heq _ hc => by cases (Prod.mk.inj (Sum.inr.inj heq)).1; cases hc),
                (fun _ _ _ h => by cases h)⟩
            | Ok _ =>
              obtain ⟨buf2, hbuf2, hfin⟩ := bind_eq_ok hfin
              cases Result.ok_injective hfin
              obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
              refine ⟨σ1, hrel1, (fun _ _ _ _ h => by cases h), fun w1' buf2' it2' heq => ?_⟩
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
              exact ⟨s1', hs1', hmono1, fun hcap => by
                simp only [hch, ↓reduceIte, hu32Buf hcap, hbuf2, Std.bind_ok, Std.uncurry]⟩
          · rw [evalWith_dite_neg hch] at hs1Run
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
            rw [← hq] at hrel0; cases Result.ok_injective hfin
            refine ⟨σ0, hrel0, (fun _ _ _ _ h => by cases h), fun w1' buf2' it2' heq => ?_⟩
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
            exact ⟨s0, hs0, Nat.le_refl _, fun _ => by simp only [hch, ↓reduceIte]⟩
        obtain ⟨σ1, hrel1, hs1Err, hs1Inl⟩ := hs1Step
        cases s1 with
        | inr t =>
          rcases t with ⟨r1, w1, i1, f1⟩
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1; cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun v _ _ heq => absurd (Prod.mk.inj heq).1 (hs1Err r1 w1 i1 f1 rfl v)⟩
        | inl t =>
          rcases t with ⟨w1, buf2, it2⟩
          obtain ⟨s1', hs1', hmono1, hs1Buf⟩ := hs1Inl w1 buf2 it2 rfl
          obtain ⟨⟨i2, bl1, cmBack⟩, hcm, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨o1, ho1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨off1, hoff1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨σ', hrel', hrec⟩ := oracle ()
            (fun c => let (i3, _) := cmBack c; bk0 (i3, v0), w1, bl1, buf2, off1, it2)
            q1 res0 rest0 (MBody.evalWith_call_ok hrun1) σ1 σ_e s1' hrel1 hs1'
          refine ⟨σ', hrel', fun v w' b' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec v w' b' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          have hcmSrc : snapshot.encode.write_hints_fresh.closure_3.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr) (st0, v0) nk =
              .ok (i2, bl1, cmBack) := hcm
          rw [@snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3_loop.eq_1 ByteBuf
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            bk0 (writerOfSink w0 s0) (st0, v0) buf0 off0 it0]
          simp only [hnext, hbuf1, Std.bind_ok, Std.uncurry]
          erw [hs1Buf (Nat.le_trans hmono2 hcap)]
          simp only [hcmSrc, ho1, hoff1, Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (back, w, bl, buf, off, iter) q res rest hrun σ σ_end s hrel hs

private theorem stream_hint_table_fresh_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {totKeys : U32}
    {bl : snapshot.encode.write_hints_fresh.closure_3 (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
      snapshot.encode.write_hints_fresh.closure_3 (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3.i1078272575.LeapRefinement.Host.Twin.Bodies.L006_4
      w totKeys bl).eval
      (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3.i1078272575.LeapRefinement.Host.Twin.Bodies.L006_4
      w totKeys bl).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ v w' c', res = (.Ok v, w', c') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) totKeys bl =
              .ok (.Ok v, writerOfSink w' s', c') := by
  rw [Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3.i1078272575.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  rcases bl with ⟨st0, v0⟩
  obtain ⟨⟨r, w1, b1⟩, q1, hloop, hrun⟩ := body_bind_ok hrun
  obtain ⟨σ1, hrel1, hloopSim⟩ := stream_hint_table_fresh_loop_sim hrel hs hloop
  obtain ⟨hfin, hq⟩ := body_lift_ok hrun
  rw [← hq] at hrel1; cases Result.ok_injective hfin
  refine ⟨σ1, hrel1, fun v w' c' heq => ?_⟩
  obtain ⟨hr, heq2⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
  obtain ⟨s', hs', hmono, hloopBuf⟩ := hloopSim v w1 b1 (by rw [hr])
  refine ⟨s', hs', hmono, fun hcap => ?_⟩
  unfold snapshot.encode.stream_hint_table0T0write_hints_freshclosure_3
  exact (congrArg (fun x => Std.bind x fun a => Result.ok (a.1, a.2.1, a.2.2, v0))
    (hloopBuf hcap)).trans (by simp only [Std.bind_ok]; rfl)

private theorem write_hints_fresh_loop1_sim {own : Option InputId}
    {iter : core.slice.iter.Iter (U32 × U64 × U32)}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {totKeys : U32}
    {entries : alloc.vec.Vec (U32 × U64 × U32)}
    {hbuf : alloc.vec.Vec U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hints_fresh_loop1.i461755398.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w totKeys entries hbuf).eval
      (Twin.Body.Kernel.snapshot.encode.write_hints_fresh_loop1.i461755398.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w totKeys entries hbuf).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hints_fresh_loop1
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) totKeys entries hbuf =
              .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hints_fresh_loop1.i461755398.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.slice.iter.Iter (U32 × U64 × U32) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        U32 × alloc.vec.Vec (U32 × U64 × U32) × alloc.vec.Vec U32) →
      Cursor pureSignature →
      core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ w', res0 = (.Ok (), w') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_hints_fresh_loop1
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
                  .ok (.Ok (), writerOfSink w' s')
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨it0, w0, tk0, ent0, hb0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨b, hb, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s1, q1, hs1Run, hrun1⟩ := MBody.evalWith_bind_ok hrun1
        have hs1Step : ∃ σ1, SimpleReplies pureClosures own σ1 q1 σ_e ∧
            (∀ p', s1 = .inr p' → p'.1 ≠ .Ok ()) ∧
            ∀ w1, s1 = .inl w1 →
              ∃ s1', σ1.staged = some s1' ∧ s0.pos ≤ s1'.pos ∧
                ∀ _hcap : s1'.pos ≤ U64.max,
                  (if b = true then Result.ok (Sum.inl (writerOfSink w0 s0))
                  else do
                    let (r, out1) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                      (ByteBuf.seekInst defaultIoErr) (writerOfSink w0 s0) flat.HINTS hb0.deref
                    match r with
                    | .Ok _ => Result.ok (Sum.inl out1)
                    | .Err _ => Result.ok (Sum.inr (r, out1))) =
                  (Result.ok (Sum.inl (writerOfSink w1 s1')) :
                    Result (_root_.Sum (flat.writer.Writer ByteBuf)
                      (core.result.Result Unit core.io.error.Error × flat.writer.Writer ByteBuf))) := by
          by_cases hbt : b = true
          · rw [evalWith_dite_pos hbt] at hs1Run
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
            rw [← hq] at hrel0; cases Result.ok_injective hfin
            refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w1 heq => ?_⟩
            cases Sum.inl.inj heq
            exact ⟨s0, hs0, Nat.le_refl _, fun _ => by simp only [hbt, ↓reduceIte]⟩
          · rw [evalWith_dite_neg hbt] at hs1Run
            obtain ⟨⟨r, w1⟩, q1a, hu32, hs1Run⟩ := bind_body_ok hs1Run
            obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
            rw [← hq] at hrel1
            cases r with
            | Err e =>
              cases Result.ok_injective hfin
              exact ⟨σ1, hrel1, (fun _ heq hc => by cases Sum.inr.inj heq; cases hc), (fun _ h => by cases h)⟩
            | Ok _ =>
              cases Result.ok_injective hfin
              obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
              refine ⟨σ1, hrel1, (fun _ h => by cases h), fun w1' heq => ?_⟩
              cases Sum.inl.inj heq
              refine ⟨s1', hs1', hmono1, fun hcap => ?_⟩
              simp only [hbt, Bool.false_eq_true, ↓reduceIte]
              rw [hu32Buf hcap]
              erw [Std.bind_ok]
              rfl
        obtain ⟨σ1, hrel1, hs1Err, hs1Inl⟩ := hs1Step
        cases s1 with
        | inr p' =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1; cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun _ heq => absurd (Prod.mk.inj heq).1 (hs1Err res0 rfl)⟩
        | inl w1 =>
          obtain ⟨s1', hs1', hmono1, hs1Buf⟩ := hs1Inl w1 rfl
          obtain ⟨⟨r, w2, c⟩, q2, hstr, hrun1⟩ := bind_body_ok hrun1
          obtain ⟨σ2, hrel2, hstrSim⟩ := stream_hint_table_fresh_sim hrel1 hs1' hstr
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2
          cases r with
          | Err e =>
            cases Result.ok_injective hfin
            exact ⟨σ2, hrel2, fun _ heq => by cases (Prod.mk.inj heq).1⟩
          | Ok val =>
            obtain ⟨s2, hs2, hmono2, hstrBuf⟩ := hstrSim val w2 c rfl
            refine ⟨σ2, hrel2, fun w' heq => ?_⟩
            obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
            refine ⟨s2, hs2, Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
            rw [snapshot.encode.write_hints_fresh_loop1.eq_1]
            dsimp only
            rw [hnext, Std.bind_ok]
            dsimp only [Std.uncurry]
            rw [hb, Std.bind_ok]
            erw [hs1Buf (Nat.le_trans hmono2 hcap)]
            rw [Std.bind_ok]
            dsimp only
            rw [hstrBuf hcap, Std.bind_ok]
            dsimp only [Std.uncurry]
            rcases c with ⟨ei, _⟩
            change (if ei = ent0.len then do
                let lv ← lift (UScalar.cast .Usize val)
                if lv = ent0.len then Result.ok (core.result.Result.Ok (), w2)
                else do let _ ← core.fmt.Arguments.from_str (toStr "hint directory total mismatch"); fail Error.panic
              else do let _ ← core.fmt.Arguments.from_str (toStr "a hinted node's key beyond the index"); fail Error.panic) =
              Result.ok res0 at hfin
            by_cases hei : ei = ent0.len
            · simp only [hei, ↓reduceIte] at hfin ⊢
              obtain ⟨lv, hlv, hfin⟩ := bind_eq_ok hfin
              rw [hlv, Std.bind_ok]
              by_cases hlvEq : lv = ent0.len
              · simp only [hlvEq, ↓reduceIte] at hfin ⊢
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
                rfl
              · simp only [hlvEq, ↓reduceIte] at hfin
                obtain ⟨_, _, hfail⟩ := bind_eq_ok hfin
                exact absurd hfail result_fail_ne_ok
            · simp only [hei, ↓reduceIte] at hfin
              obtain ⟨_, _, hfail⟩ := bind_eq_ok hfin
              exact absurd hfail result_fail_ne_ok
      | some t =>
        rcases t with ⟨_, hash, id⟩
        obtain ⟨i1, hi1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨hb1, hhb1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨hb2, hhb2, hrun1⟩ := bind_lift_ok hrun1
        by_cases hch : hb2.len = snapshot.encode.write_hints_fresh.HINT_CHUNK
        · rw [evalWith_dite_pos hch] at hrun1
          obtain ⟨⟨r, w1⟩, q1, hu32, hrun1⟩ := bind_body_ok hrun1
          obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
          cases r with
          | Err e =>
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
            rw [← hq] at hrel1; cases Result.ok_injective hfin
            exact ⟨σ1, hrel1, fun _ heq => by cases (Prod.mk.inj heq).1⟩
          | Ok _ =>
            obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
            obtain ⟨hb3, hhb3, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨σ', hrel', hrec⟩ := oracle () (it1, w1, tk0, ent0, hb3) q1 res0 rest0
              (MBody.evalWith_call_ok hrun1) σ1 σ_e s1 hrel1 hs1
            refine ⟨σ', hrel', fun w' heq => ?_⟩
            obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' heq
            refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
            rw [snapshot.encode.write_hints_fresh_loop1]
            simp only [hnext, hi1, hhb1, hhb2, hch, ↓reduceIte, hu32Buf (Nat.le_trans hmono2 hcap),
              hhb3, Std.bind_ok, Std.uncurry]
            exact hrecBuf hcap
        · rw [evalWith_dite_neg hch] at hrun1
          obtain ⟨σ', hrel', hrec⟩ := oracle () (it1, w0, tk0, ent0, hb2) q0 res0 rest0
            (MBody.evalWith_call_ok hrun1) σ0 σ_e s0 hrel0 hs0
          refine ⟨σ', hrel', fun w' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' heq
          refine ⟨s', hs', hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_hints_fresh_loop1]
          simp only [hnext, hi1, hhb1, hhb2, hch, ↓reduceIte, Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, totKeys, entries, hbuf) q res rest hrun σ σ_end s hrel hs

private theorem write_hints_fresh_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {nodeCount nameCount totKeys : U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hp : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base)
    (he : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base)
    (hla : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base)
    (hwm : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base)
    (hn : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base)
    (hst : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hints_fresh.i2132426460.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp nodeCount nameCount totKeys).eval
      (Twin.Body.Kernel.snapshot.encode.write_hints_fresh.i2132426460.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp nodeCount nameCount totKeys).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hints_fresh
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp nodeCount nameCount totKeys =
              .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hints_fresh.i2132426460.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨st0, hst0, hrun1⟩ := body_bind_lift_ok hrun
  obtain ⟨o0, ho0, hrun2⟩ := body_bind_lift_ok hrun1
  obtain ⟨ids0, hids0, hrun3⟩ := body_bind_lift_ok hrun2
  obtain ⟨st1, hst1, hrun⟩ := body_bind_lift_ok hrun3
  obtain ⟨it0, hit0, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨ids1, q2, hloop0, hrun⟩ := body_bind_ok hrun
  have hloop0Src := snapshot.encode.write_hints_fresh_loop0_src (SimpleReplies.allLegal hrel) hloop0
  have hrel2 := simpleReplies_after_stateless (by reads_within) hrel hloop0
  obtain ⟨ii, hii, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨m, hm, hrun⟩ := body_bind_lift_ok hrun
  have hmEq : m = { iter := ii, f := (inp, nodeCount, nameCount) } := (Result.ok_injective hm).symm
  obtain ⟨ent0, q3, hcol, hrun⟩ := body_bind_ok hrun
  obtain ⟨m1, q3a, hm1, hcol⟩ := body_bind_ok hcol
  obtain ⟨hm1', hq3a⟩ := body_lift_ok hm1
  rw [← hq3a] at hrel2
  have hm1Eq : m1 = m := (Result.ok_injective hm1').symm
  obtain ⟨lst, q3b, hlst, hcol⟩ := body_bind_ok hcol
  have hlstSrc := snapshot.encode.write_hints_fresh_iterToList_src
    (hm1Eq ▸ hmEq ▸ hp) (hm1Eq ▸ hmEq ▸ he) (hm1Eq ▸ hmEq ▸ hla)
    (hm1Eq ▸ hmEq ▸ hwm) (hm1Eq ▸ hmEq ▸ hn) (hm1Eq ▸ hmEq ▸ hst)
    (SimpleReplies.allLegal hrel2) hlst
  have hrel3 := simpleReplies_after_stateless (by reads_within) hrel2 hlst
  obtain ⟨hent0, hq3b⟩ := body_lift_ok hcol
  rw [← hq3b] at hrel3
  have hcolSrc : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorVecIntoIter U32)
        (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
          (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)))
      (core.iter.traits.collect.FromIteratorVec (U32 × U64 × U32))
      (m : core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter U32)
        (snapshot.encode.write_hints_fresh.closure_1 ByteBuf)) = .ok ent0 := by
    rw [hm1Eq] at hlstSrc
    let mBuf : core.iter.adapters.map.Map (alloc.vec.into_iter.IntoIter U32)
        (snapshot.encode.write_hints_fresh.closure_1 ByteBuf) := m
    change core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorVecIntoIter U32)
        (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
          (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)))
      (core.iter.traits.collect.FromIteratorVec (U32 × U64 × U32)) mBuf = .ok ent0
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter
    dsimp only [core.iter.traits.collect.IntoIterator.Blanket]
    unfold core.iter.traits.collect.IntoIterator.Blanket.into_iter
    rw [Std.bind_ok]
    rw [show alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorVecIntoIter U32)
          (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr))) mBuf List.nil =
        alloc.vec.FromIteratorVec.iterToList
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorVecIntoIter U32)
            (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
              (alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoWriteWrite std.fs.File.Insts.CoreIoWriteWrite)
              (alloc.io.buffered.bufwriter.BufWriter.Insts.CoreIoSeekSeek
                std.fs.File.Insts.CoreIoWriteWrite std.fs.File.Insts.CoreIoSeekSeek))) m List.nil from rfl]
    rw [hlstSrc, Std.bind_ok]
    exact hent0
  obtain ⟨⟨s2, back⟩, hdm, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨s3, hsort, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨it1, hit1, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨σ', hrel', hloop1Sim⟩ := write_hints_fresh_loop1_sim hrel3 hs hrun
  refine ⟨σ', hrel', fun w' heq => ?_⟩
  obtain ⟨s', hs', hmono, hloop1Buf⟩ := hloop1Sim w' heq
  refine ⟨s', hs', hmono, fun hcap => ?_⟩
  unfold snapshot.encode.write_hints_fresh
  have hids0Src : core.option.Option.map_or_else
      (alloc.vec.Vec.new.Insts.CoreOpsFunctionFnOnceTupleVec U32)
      (snapshot.encode.write_hints_fresh.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcHintIndexVecU32
        (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)) o0 () () = .ok ids0 := hids0
  have hmSrc : core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorVecIntoIter U32)
      (snapshot.encode.write_hints_fresh.closure_1.Insts.CoreOpsFunctionFnMutTupleU32TupleU32U64U32
        (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr))
      ii (inp, nodeCount, nameCount) = .ok m := hm
  have hsortSrc : core.slice.Slice.sort_unstable_by_key
      (snapshot.encode.write_hints_fresh.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0TupleU32U64U32TupleU32U32U64ReverseU32
        (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr))
      (TupleWVUT.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32 core.cmp.OrdU64
        (core.cmp.Reverse.Insts.CoreCmpOrd core.cmp.OrdU32)) s2 () = .ok s3 := hsort
  rw [hst0, Std.bind_ok, ho0, Std.bind_ok, hids0Src, Std.bind_ok, Std.bind_ok,
    show st0 = st1 from Result.ok_injective (hst0.symm.trans hst1),
    hit0, Std.bind_ok, hloop0Src, Std.bind_ok, hii, Std.bind_ok, hmSrc]
  erw [Std.bind_ok]
  rw [hcolSrc, Std.bind_ok, hdm, Std.bind_ok]
  dsimp only [Std.uncurry]
  rw [hsortSrc, Std.bind_ok, hit1, Std.bind_ok]
  exact hloop1Buf hcap

private theorem stream_hint_table_extending_loop_sim {own : Option InputId}
    {back : snapshot.encode.write_hints_extending.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File) → Usize}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {bl : snapshot.encode.write_hints_extending.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {buf : alloc.vec.Vec U32} {off : U32} {iter : core.ops.range.Range U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × Usize}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.i2437807173.LeapRefinement.Host.Twin.Bodies.L006_4
      back w bl buf off iter).eval
      (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.i2437807173.LeapRefinement.Host.Twin.Bodies.L006_4
      back w bl buf off iter).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ v w' b', res = (.Ok v, w', b') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              back (writerOfSink w s) bl buf off iter =
              .ok (.Ok v, writerOfSink w' s', b') := by
  rw [Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.i2437807173.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      ((snapshot.encode.write_hints_extending.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File) → Usize) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        snapshot.encode.write_hints_extending.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        alloc.vec.Vec U32 × U32 × core.ops.range.Range U32) →
      Cursor pureSignature →
      core.result.Result U32 core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × Usize →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ v w' b', res0 = (.Ok v, w', b') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 =
                  .ok (.Ok v, writerOfSink w' s', b')
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨bk0, w0, ⟨c0, c1, c2, c3, cs, st0, v0⟩, buf0, off0, it0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨buf1, hbuf1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q1, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel1
        cases r with
        | Err e =>
          cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun _ _ _ heq => by cases (Prod.mk.inj heq).1⟩
        | Ok _ =>
          cases Result.ok_injective hfin
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          refine ⟨σ1, hrel1, fun v w' b' heq => ?_⟩
          obtain ⟨hv, heq2⟩ := Prod.mk.inj heq
          cases core.result.Result.Ok.inj hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
          refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
          dsimp only
          rw [@snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.eq_1 ByteBuf
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            bk0 (writerOfSink w0 s0) (c0, c1, c2, c3, cs, st0, v0) buf0 off0 it0]
          simp only [hnext, hbuf1, hu32Buf hcap, Std.bind_ok, Std.uncurry]
      | some nk =>
        obtain ⟨buf1, hbuf1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s1, q1, hs1Run, hrun1⟩ := MBody.evalWith_bind_ok hrun1
        have hs1Step : ∃ σ1, SimpleReplies pureClosures own σ1 q1 σ_e ∧
            (∀ r1 w1 i1 f1, s1 = .inr (r1, w1, i1, f1) → ∀ v, r1 ≠ .Ok v) ∧
            ∀ w1 buf2 it2, s1 = .inl (w1, buf2, it2) →
              ∃ s1', σ1.staged = some s1' ∧ s0.pos ≤ s1'.pos ∧
                ∀ _hcap : s1'.pos ≤ U64.max,
                  (if buf1.len = snapshot.encode.stream_hint_table.CHUNK then do
                    let (r, out1) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                      (ByteBuf.seekInst defaultIoErr) (writerOfSink w0 s0) flat.HINT_TABLE buf1.deref
                    match r with
                    | .Ok _ => do
                      let buf2 ← alloc.vec.Vec.clear alloc.alloc.Global buf1
                      Result.ok (Sum.inl (out1, buf2, it1))
                    | .Err e =>
                      Result.ok (Sum.inr (core.result.Result.Err e, out1, st0,
                        fun i6 => bk0 (c0, c1, c2, c3, cs, i6, v0)))
                  else Result.ok (Sum.inl (writerOfSink w0 s0, buf1, it1))) =
                  (Result.ok (Sum.inl (writerOfSink w1 s1', buf2, it2)) :
                    Result (_root_.Sum
                      (flat.writer.Writer ByteBuf × alloc.vec.Vec U32 × core.ops.range.Range U32)
                      (core.result.Result U32 core.io.error.Error × flat.writer.Writer ByteBuf ×
                        Usize × (Usize → Usize)))) := by
          by_cases hch : buf1.len = snapshot.encode.stream_hint_table.CHUNK
          · rw [evalWith_dite_pos hch] at hs1Run
            obtain ⟨⟨r, w1⟩, q1a, hu32, hs1Run⟩ := bind_body_ok hs1Run
            obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
            rw [← hq] at hrel1
            cases r with
            | Err e =>
              cases Result.ok_injective hfin
              exact ⟨σ1, hrel1, (fun _ _ _ _ heq _ hc => by cases (Prod.mk.inj (Sum.inr.inj heq)).1; cases hc),
                (fun _ _ _ h => by cases h)⟩
            | Ok _ =>
              obtain ⟨buf2, hbuf2, hfin⟩ := bind_eq_ok hfin
              cases Result.ok_injective hfin
              obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
              refine ⟨σ1, hrel1, (fun _ _ _ _ h => by cases h), fun w1' buf2' it2' heq => ?_⟩
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
              exact ⟨s1', hs1', hmono1, fun hcap => by
                simp only [hch, ↓reduceIte, hu32Buf hcap, hbuf2, Std.bind_ok, Std.uncurry]⟩
          · rw [evalWith_dite_neg hch] at hs1Run
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
            rw [← hq] at hrel0; cases Result.ok_injective hfin
            refine ⟨σ0, hrel0, (fun _ _ _ _ h => by cases h), fun w1' buf2' it2' heq => ?_⟩
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
            exact ⟨s0, hs0, Nat.le_refl _, fun _ => by simp only [hch, ↓reduceIte]⟩
        obtain ⟨σ1, hrel1, hs1Err, hs1Inl⟩ := hs1Step
        cases s1 with
        | inr t =>
          rcases t with ⟨r1, w1, i1, f1⟩
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1; cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun v _ _ heq => absurd (Prod.mk.inj heq).1 (hs1Err r1 w1 i1 f1 rfl v)⟩
        | inl t =>
          rcases t with ⟨w1, buf2, it2⟩
          obtain ⟨s1', hs1', hmono1, hs1Buf⟩ := hs1Inl w1 buf2 it2 rfl
          obtain ⟨⟨i2, bl1, cmBack⟩, hcm, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨o1, ho1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨off1, hoff1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨σ', hrel', hrec⟩ := oracle ()
            (fun c => let (_, _, _, _, _, i7, _) := cmBack c; bk0 (c0, c1, c2, c3, cs, i7, v0),
              w1, bl1, buf2, off1, it2)
            q1 res0 rest0 (MBody.evalWith_call_ok hrun1) σ1 σ_e s1' hrel1 hs1'
          refine ⟨σ', hrel', fun v w' b' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec v w' b' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          have hcmSrc : snapshot.encode.write_hints_extending.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (c0, c1, c2, c3, cs, st0, v0) nk = .ok (i2, bl1, cmBack) := hcm
          rw [@snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1_loop.eq_1 ByteBuf
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            bk0 (writerOfSink w0 s0) (c0, c1, c2, c3, cs, st0, v0) buf0 off0 it0]
          simp only [hnext, hbuf1, Std.bind_ok, Std.uncurry]
          erw [hs1Buf (Nat.le_trans hmono2 hcap)]
          simp only [hcmSrc, ho1, hoff1, Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (back, w, bl, buf, off, iter) q res rest hrun σ σ_end s hrel hs

private theorem stream_hint_table_extending_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {totKeys : U32}
    {bl : snapshot.encode.write_hints_extending.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
      snapshot.encode.write_hints_extending.closure_1 (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1.i655172188.LeapRefinement.Host.Twin.Bodies.L006_4
      w totKeys bl).eval
      (Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1.i655172188.LeapRefinement.Host.Twin.Bodies.L006_4
      w totKeys bl).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ v w' c', res = (.Ok v, w', c') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) totKeys bl =
              .ok (.Ok v, writerOfSink w' s', c') := by
  rw [Twin.Body.Kernel.snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1.i655172188.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  rcases bl with ⟨c0, c1, c2, c3, cs, st0, v0⟩
  obtain ⟨⟨r, w1, b1⟩, q1, hloop, hrun⟩ := body_bind_ok hrun
  obtain ⟨σ1, hrel1, hloopSim⟩ := stream_hint_table_extending_loop_sim hrel hs hloop
  obtain ⟨hfin, hq⟩ := body_lift_ok hrun
  rw [← hq] at hrel1; cases Result.ok_injective hfin
  refine ⟨σ1, hrel1, fun v w' c' heq => ?_⟩
  obtain ⟨hr, heq2⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
  obtain ⟨s', hs', hmono, hloopBuf⟩ := hloopSim v w1 b1 (by rw [hr])
  refine ⟨s', hs', hmono, fun hcap => ?_⟩
  unfold snapshot.encode.stream_hint_table0T0write_hints_extendingclosure_1
  exact (congrArg (fun x => Std.bind x fun a => Result.ok (a.1, a.2.1, c0, c1, c2, c3, cs, a.2.2, v0))
    (hloopBuf hcap)).trans (by simp only [Std.bind_ok]; rfl)

private theorem write_hint_bucket_loop0_sim {own : Option InputId}
    {new : Slice (U32 × U32)}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {written : U32}
    {iter : core.slice.iter.Iter (U32 × U32)}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop0.i18365474.LeapRefinement.Host.Twin.Bodies.L006_4
      new w inp written iter).eval
      (Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop0.i18365474.LeapRefinement.Host.Twin.Bodies.L006_4
      new w inp written iter).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ v w', res = (.Ok v, w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hint_bucket_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              new (writerOfSink w s) inp written iter =
              .ok (.Ok v, writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop0.i18365474.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (Slice (U32 × U32) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × U32 × core.slice.iter.Iter (U32 × U32)) →
      Cursor pureSignature →
      core.result.Result U32 core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ v w', res0 = (.Ok v, w') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_hint_bucket_loop0
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
                  .ok (.Ok v, writerOfSink w' s')
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨new0, w0, inp0, wr0, it0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      obtain ⟨s1, q1, hs1Run, hrun1⟩ := MBody.evalWith_bind_ok hrun1
      cases o with
      | none =>
        obtain ⟨hfin0, hq0⟩ := MBody.evalWith_lift_ok hs1Run
        rw [← hq0] at hrel0
        obtain ⟨i1, hi1, hfin0⟩ := bind_eq_ok hfin0
        obtain ⟨o1, ho1, hfin0⟩ := bind_eq_ok hfin0
        obtain ⟨i2, hi2, hfin0⟩ := bind_eq_ok hfin0
        cases Result.ok_injective hfin0
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, fun v w' heq => ?_⟩
        obtain ⟨hv, rfl⟩ := Prod.mk.inj heq
        cases core.result.Result.Ok.inj hv
        refine ⟨s0, hs0, Nat.le_refl _, fun _ => ?_⟩
        rw [snapshot.encode.write_hint_bucket_loop0]
        simp only [hnext, hi1, ho1, hi2, Std.bind_ok, Std.uncurry]
      | some t =>
        rcases t with ⟨low, id⟩
        obtain ⟨sl, hsl, hs1Run⟩ := bind_lift_ok hs1Run
        obtain ⟨⟨r, w1⟩, q1a, hu32, hs1Run⟩ := bind_body_ok hs1Run
        obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
        obtain ⟨hfin0, hq0⟩ := MBody.evalWith_lift_ok hs1Run
        rw [← hq0] at hrel1
        cases r with
        | Err e =>
          cases Result.ok_injective hfin0
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1; cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun _ _ heq => by cases (Prod.mk.inj heq).1⟩
        | Ok _ =>
          cases Result.ok_injective hfin0
          obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨σ', hrel', hrec⟩ := oracle () (new0, w1, inp0, wr0, it1) q1 res0 rest0
            (MBody.evalWith_call_ok hrun1) σ1 σ_e s1' hrel1 hs1'
          refine ⟨σ', hrel', fun v w' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec v w' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_hint_bucket_loop0]
          simp only [hnext, hsl, hu32Buf (Nat.le_trans hmono2 hcap), Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (new, w, inp, written, iter) q res rest hrun σ σ_end s hrel hs

private theorem write_hint_bucket_loop1_loop0_sim {own : Option InputId}
    {new : Slice (U32 × U32)}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {written : U32} {oldPairs oi nj : Usize}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (core.result.Result U32 core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × U32)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop1_loop0.i2864770329.LeapRefinement.Host.Twin.Bodies.L006_4
      new w inp written oldPairs oi nj).eval
      (Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop1_loop0.i2864770329.LeapRefinement.Host.Twin.Bodies.L006_4
      new w inp written oldPairs oi nj).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ w' wr', res = .inr (w', wr') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hint_bucket_loop1_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              new (writerOfSink w s) inp written oldPairs oi nj =
              .ok (.inr (writerOfSink w' s', wr')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop1_loop0.i2864770329.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (Slice (U32 × U32) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × U32 × Usize × Usize × Usize) →
      Cursor pureSignature →
      _root_.Sum
        (core.result.Result U32 core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × U32) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ w' wr', res0 = .inr (w', wr') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_hint_bucket_loop1_loop0
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 =
                  .ok (.inr (writerOfSink w' s', wr'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨new, w0, inp0, wr0, op0, oi0, nj0⟩
      by_cases hlt : nj0 < new.len
      · rw [evalWith_dite_pos hlt] at hrun0
        obtain ⟨⟨nh, a2⟩, hnh, hrun1⟩ := bind_lift_ok hrun0
        obtain ⟨⟨_, nid⟩, hnid, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sl, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r, w1⟩, q1, hu32, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel0 hs0 hu32
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1; cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, (fun p' hp' _ hc => by cases Sum.inl.inj hp'; cases hc), (fun _ _ h => by cases h)⟩
        | Ok _ =>
          obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
          obtain ⟨nj1, hnj1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨o1, ho1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨wr1, hwr1, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (new, w1, inp0, wr1, op0, oi0, nj1) q1 res0 rest0
            (MBody.evalWith_call_ok hrun1) σ1 σ_e s1 hrel1 hs1
          refine ⟨σ', hrel', herr, fun w' wr' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' wr' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          have hnidEq : a2 = nid := by
            have := Result.ok_injective (hnid.symm.trans hnh)
            exact (Prod.mk.inj this).2.symm
          rw [snapshot.encode.write_hint_bucket_loop1_loop0.eq_1]
          dsimp only
          simp only [hlt, ↓reduceIte]
          rw [hnh, Std.bind_ok]; dsimp only [Std.uncurry]
          rw [hnidEq]
          simp only [hsl, hu32Buf (Nat.le_trans hmono2 hcap), hnj1, ho1, hwr1, Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap
      · rw [evalWith_dite_neg hlt] at hrun0
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun0
        rw [← hq] at hrel0; cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, (fun _ h => by cases h), fun w' wr' heq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
        exact ⟨s0, hs0, Nat.le_refl _, fun _ => by
          rw [snapshot.encode.write_hint_bucket_loop1_loop0]; simp only [hlt, ↓reduceIte]⟩)
    () (new, w, inp, written, oldPairs, oi, nj) q res rest hrun σ σ_end s hrel hs

private theorem write_hint_bucket_loop1_sim {own : Option InputId}
    {oldBucket : Slice U32} {new : Slice (U32 × U32)}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {written : U32} {oldPairs oi nj : Usize}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (core.result.Result U32 core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (U32 × flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hp : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base)
    (he : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base)
    (hla : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base)
    (hwm : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base)
    (hn : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base)
    (hst : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop1.i2020814951.LeapRefinement.Host.Twin.Bodies.L006_4
      oldBucket new w inp written oldPairs oi nj).eval
      (Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop1.i2020814951.LeapRefinement.Host.Twin.Bodies.L006_4
      oldBucket new w inp written oldPairs oi nj).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
      ∀ wr' w', res = .inr (wr', w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hint_bucket_loop1
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              oldBucket new (writerOfSink w s) inp written oldPairs oi nj =
              .ok (.inr (wr', writerOfSink w' s')) := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hint_bucket_loop1.i2020814951.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (Slice U32 × Slice (U32 × U32) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × U32 × Usize × Usize × Usize) →
      Cursor pureSignature →
      _root_.Sum
        (core.result.Result U32 core.io.error.Error ×
          flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (U32 × flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK PageRecordKind.PackedNode.record p.2.2.2.1.t.scope.packed.base →
      FlatBaseOK PageRecordKind.ArrayU322.record p.2.2.2.1.t.scope.extra.base →
      FlatBaseOK PageRecordKind.U32.record p.2.2.2.1.t.scope.level_args.base →
      FlatBaseOK PageRecordKind.U64.record p.2.2.2.1.t.scope.wide_masks.base →
      FlatBaseOK PageRecordKind.ArcBigUint.record p.2.2.2.1.t.scope.nats.base →
      FlatBaseOK PageRecordKind.ArcString.record p.2.2.2.1.t.scope.strs.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
          ∀ wr' w', res0 = .inr (wr', w') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_hint_bucket_loop1
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 p.2.1 (writerOfSink p.2.2.1 s0) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 =
                  .ok (.inr (wr', writerOfSink w' s'))
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hp0 he0 hla0 hwm0 hn0 hst0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨oldBucket, new, w0, inp0, wr0, op0, oi0, nj0⟩
      obtain ⟨sA, q1, hsARun, hrun1⟩ := MBody.evalWith_bind_ok hrun0
      -- Case split on whether the merge loop continues (oi0 < op0 ∧ nj0 < new.len) or exits to tail flush.
      have finishTail : sA = .inl () →
          ¬ (oi0 < op0 ∧ nj0 < new.len) →
          SimpleReplies pureClosures own σ0 q1 σ_e →
          ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
            (∀ p', res0 = .inl p' → ∀ v, p'.1 ≠ .Ok v) ∧
            ∀ wr' w', res0 = .inr (wr', w') →
              ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
                ∀ _hcap : s'.pos ≤ U64.max,
                  snapshot.encode.write_hint_bucket_loop1
                    (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                    oldBucket new (writerOfSink w0 s0) inp0 wr0 op0 oi0 nj0 =
                    .ok (.inr (wr', writerOfSink w' s')) := by
        intro hsAEq hnotBoth hrelA
        subst hsAEq
        obtain ⟨s1, q2, hs1Run, hrun2⟩ := MBody.evalWith_bind_ok hrun1
        obtain ⟨s2, q2a, hs2Run, hs1Run⟩ := MBody.evalWith_bind_ok hs1Run
        have hs2Step : ∃ σ2, SimpleReplies pureClosures own σ2 q2a σ_e ∧
            (∀ p', s2 = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
            ∀ w1 wr1, s2 = .inl (w1, wr1) →
              ∃ s2', σ2.staged = some s2' ∧ s0.pos ≤ s2'.pos ∧
                ∀ _hcap : s2'.pos ≤ U64.max,
                  (if oi0 < op0 then do
                    let i ← lift (Usize.wrapping_mul oi0 2#usize)
                    let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32)
                      oldBucket { start := i }
                    let (r, out1) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                      (ByteBuf.seekInst defaultIoErr) (writerOfSink w0 s0) flat.HINTS s3
                    match r with
                    | .Ok _ => do
                      let i1 ← lift (Usize.wrapping_sub op0 oi0)
                      let i2 ← lift (UScalar.cast .U32 i1)
                      let o ← lift (U32.checked_add wr0 i2)
                      let wr1 ← core.option.Option.expect o (toStr "hint index exhausted")
                      Result.ok (Sum.inl (out1, wr1))
                    | .Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))
                  else Result.ok (Sum.inl (writerOfSink w0 s0, wr0))) =
                  (Result.ok (Sum.inl (writerOfSink w1 s2', wr1)) :
                    Result (_root_.Sum (flat.writer.Writer ByteBuf × U32)
                      (core.result.Result U32 core.io.error.Error × flat.writer.Writer ByteBuf))) := by
          by_cases hoi : oi0 < op0
          · rw [evalWith_dite_pos hoi] at hs2Run
            obtain ⟨i1, hi1, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨s3, hs3, hs2Run⟩ := bind_lift_ok hs2Run
            obtain ⟨⟨r, w1⟩, q2b, hu32, hs2Run⟩ := bind_body_ok hs2Run
            obtain ⟨σ2, hrel2, hu32Sim⟩ := writer_u32s_sim hrelA hs0 hu32
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs2Run
            rw [← hq] at hrel2
            cases r with
            | Err e =>
              cases Result.ok_injective hfin
              exact ⟨σ2, hrel2, (fun p' hp' _ hc => by cases Sum.inr.inj hp'; cases hc), (fun _ _ h => by cases h)⟩
            | Ok _ =>
              obtain ⟨j1, hj1, hfin⟩ := bind_eq_ok hfin
              obtain ⟨j2, hj2, hfin⟩ := bind_eq_ok hfin
              obtain ⟨o1, ho1, hfin⟩ := bind_eq_ok hfin
              obtain ⟨wr1, hwr1, hfin⟩ := bind_eq_ok hfin
              cases Result.ok_injective hfin
              obtain ⟨s2', hs2', hmono2, hu32Buf⟩ := hu32Sim w1 rfl
              refine ⟨σ2, hrel2, (fun _ h => by cases h), fun w1' wr1' heq => ?_⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
              exact ⟨s2', hs2', hmono2, fun hcap => by
                simp only [hoi, ↓reduceIte, hi1, hs3, hu32Buf hcap, hj1, hj2, ho1, hwr1,
                  Std.bind_ok, Std.uncurry]⟩
          · rw [evalWith_dite_neg hoi] at hs2Run
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs2Run
            rw [← hq] at hrelA; cases Result.ok_injective hfin
            refine ⟨σ0, hrelA, (fun _ h => by cases h), fun w1' wr1' heq => ?_⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
            exact ⟨s0, hs0, Nat.le_refl _, fun _ => by simp only [hoi, ↓reduceIte]⟩
        obtain ⟨σ2, hrel2, hs2Err, hs2Inl⟩ := hs2Step
        cases s2 with
        | inr p' =>
          obtain ⟨hfin1, hq1⟩ := MBody.evalWith_lift_ok hs1Run
          rw [← hq1] at hrel2; cases Result.ok_injective hfin1
          obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hrun2
          rw [← hq2] at hrel2; cases Result.ok_injective hfin2
          exact ⟨σ2, hrel2, (fun p'' hp'' v hc => by cases Sum.inl.inj hp''; exact hs2Err p' rfl v hc),
            (fun _ _ h => by cases h)⟩
        | inl p1 =>
          rcases p1 with ⟨w1, wr1⟩
          obtain ⟨s2', hs2', hmono2, hs2Buf⟩ := hs2Inl w1 wr1 rfl
          obtain ⟨s3, q2b, hl0, hs1Run⟩ := bind_body_ok hs1Run
          obtain ⟨σ3, hrel3, hl0Err, hl0Inr⟩ := write_hint_bucket_loop1_loop0_sim hrel2 hs2' hl0
          obtain ⟨hfin1, hq1⟩ := MBody.evalWith_lift_ok hs1Run
          rw [← hq1] at hrel3
          cases s3 with
          | inl p' =>
            cases Result.ok_injective hfin1
            obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hrun2
            rw [← hq2] at hrel3; cases Result.ok_injective hfin2
            exact ⟨σ3, hrel3, (fun p'' hp'' v hc => by cases Sum.inl.inj hp''; exact hl0Err p' rfl v hc),
              (fun _ _ h => by cases h)⟩
          | inr p2 =>
            rcases p2 with ⟨w2, wr2⟩
            cases Result.ok_injective hfin1
            obtain ⟨s3', hs3', hmono3, hl0Buf⟩ := hl0Inr w2 wr2 rfl
            obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hrun2
            rw [← hq2] at hrel3; cases Result.ok_injective hfin2
            refine ⟨σ3, hrel3, (fun _ h => by cases h), fun wr' w' heq => ?_⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
            refine ⟨s3', hs3', Nat.le_trans hmono2 hmono3, fun hcap => ?_⟩
            rw [snapshot.encode.write_hint_bucket_loop1]
            dsimp only
            by_cases hoi : oi0 < op0
            · have hnj : ¬ (nj0 < new.len) := fun h => hnotBoth ⟨hoi, h⟩
              have hs2b := hs2Buf (Nat.le_trans hmono3 hcap)
              simp only [hoi, ↓reduceIte] at hs2b
              simp only [hoi, hnj, ↓reduceIte, Std.bind_ok]
              erw [hs2b]
              rw [Std.bind_ok]
              dsimp only [Std.uncurry]
              rw [hl0Buf hcap, Std.bind_ok]
              simp only [Std.bind_ok]
            · have hs2b := hs2Buf (Nat.le_trans hmono3 hcap)
              simp only [hoi, ↓reduceIte] at hs2b
              have hs2Pair := Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs2b))
              have hl0b := hl0Buf hcap
              dsimp only at hl0b
              simp only [hoi, ↓reduceIte, Std.bind_ok, hs2Pair.1, hs2Pair.2]
              dsimp only [Std.uncurry]
              rw [hl0b, Std.bind_ok]
              simp only [Std.bind_ok]
      by_cases hoi : oi0 < op0
      · rw [evalWith_dite_pos hoi] at hsARun
        by_cases hnj : nj0 < new.len
        · rw [evalWith_dite_pos hnj] at hsARun
          obtain ⟨i1, hi1, hsARun⟩ := bind_lift_ok hsARun
          obtain ⟨oldLow, holdLow, hsARun⟩ := bind_lift_ok hsARun
          obtain ⟨i2, hi2, hsARun⟩ := bind_lift_ok hsARun
          have hi2Eq : i2 = i1 := Result.ok_injective (hi2.symm.trans hi1)
          subst i2
          obtain ⟨i3, hi3, hsARun⟩ := bind_lift_ok hsARun
          obtain ⟨oldId, holdId, hsARun⟩ := bind_lift_ok hsARun
          obtain ⟨⟨newLow, u2⟩, hnh, hsARun⟩ := bind_lift_ok hsARun
          obtain ⟨⟨_, nid⟩, hnid, hsARun⟩ := bind_lift_ok hsARun
          have hu2Eq : u2 = nid := congrArg Prod.snd (Result.ok_injective (hnh.symm.trans hnid))
          obtain ⟨ord, hord, hsARun⟩ := bind_lift_ok hsARun
          obtain ⟨takeOld, q1a, htoRun, hsARun⟩ := MBody.evalWith_bind_ok hsARun
          have htoStep : SimpleReplies pureClosures own σ0 q1a σ_e ∧
              (match ord with
              | .lt => Result.ok true
              | .eq => do
                let s1 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp0.t
                let n ← scope_backend.Storage.unpack_uncached s1 oldId
                let oldHash ← verified_node_eq.fingerprint n
                let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref inp0.t
                let n2 ← scope_backend.Storage.unpack_uncached s2 nid
                let nh ← verified_node_eq.fingerprint n2
                Pair.Insts.CoreCmpPartialOrdPair.le core.cmp.PartialOrdU64
                  (core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse core.cmp.PartialOrdU32)
                  (oldHash, oldId) (nh, nid)
              | .gt => Result.ok false) = .ok takeOld := by
            cases ord with
            | lt =>
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok htoRun
              rw [← hq] at hrel0; exact ⟨hrel0, hfin⟩
            | gt =>
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok htoRun
              rw [← hq] at hrel0; exact ⟨hrel0, hfin⟩
            | eq =>
              obtain ⟨st1, hst1, htoRun⟩ := bind_lift_ok htoRun
              have hst1Eq : st1 = inp0.t.scope := by
                simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hst1
                exact (Result.ok_injective hst1).symm
              obtain ⟨nd, q1b, hunp, htoRun⟩ := bind_body_ok htoRun
              have hunpSrc := scope_backend.Storage.unpack_uncached_src
                (hst1Eq ▸ hp0) (hst1Eq ▸ he0) (hst1Eq ▸ hla0) (hst1Eq ▸ hwm0) (hst1Eq ▸ hn0) (hst1Eq ▸ hst0)
                (SimpleReplies.allLegal hrel0) hunp
              have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hunp
              obtain ⟨oh, hoh, htoRun⟩ := bind_lift_ok htoRun
              obtain ⟨st2, hst2, htoRun⟩ := bind_lift_ok htoRun
              have hst2Eq : st2 = inp0.t.scope := by
                simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hst2
                exact (Result.ok_injective hst2).symm
              obtain ⟨nd2, q1c, hunp2, htoRun⟩ := bind_body_ok htoRun
              have hunp2Src := scope_backend.Storage.unpack_uncached_src
                (hst2Eq ▸ hp0) (hst2Eq ▸ he0) (hst2Eq ▸ hla0) (hst2Eq ▸ hwm0) (hst2Eq ▸ hn0) (hst2Eq ▸ hst0)
                (SimpleReplies.allLegal hrel1) hunp2
              have hrel2 := simpleReplies_after_stateless (by reads_within) hrel1 hunp2
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok htoRun
              rw [← hq] at hrel2
              obtain ⟨nh, hnh', hltp⟩ := bind_eq_ok hfin
              have hstEq := Result.ok_injective (hst2.symm.trans hst1)
              rw [hstEq] at hunp2Src
              exact ⟨hrel2, by simp only [hst1, hunpSrc, hoh, hunp2Src, hnh', hltp, Std.bind_ok]⟩
          obtain ⟨hrel1, htoSrc⟩ := htoStep
          obtain ⟨s1, q1b, hs1Run, hsARun⟩ := MBody.evalWith_bind_ok hsARun
          have hs1Step : ∃ σ1, SimpleReplies pureClosures own σ1 q1b σ_e ∧
              (∀ p', s1 = .inr p' → ∀ v, p'.1 ≠ .Ok v) ∧
              ∀ w1 oi1 nj1, s1 = .inl (w1, oi1, nj1) →
                ∃ s1', σ1.staged = some s1' ∧ s0.pos ≤ s1'.pos ∧
                  ∀ _hcap : s1'.pos ≤ U64.max,
                    (if takeOld = true then do
                      let s2 ← lift (Array.to_slice (Array.make 2#usize ([oldLow, oldId])))
                      let (r, out1) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                        (ByteBuf.seekInst defaultIoErr) (writerOfSink w0 s0) flat.HINTS s2
                      match r with
                      | .Ok _ => do
                        let oi1 ← lift (Usize.wrapping_add oi0 1#usize)
                        Result.ok (Sum.inl (out1, oi1, nj0))
                      | .Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))
                    else do
                      let s2 ← lift (Array.to_slice (Array.make 2#usize ([newLow, nid])))
                      let (r, out1) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                        (ByteBuf.seekInst defaultIoErr) (writerOfSink w0 s0) flat.HINTS s2
                      match r with
                      | .Ok _ => do
                        let nj1 ← lift (Usize.wrapping_add nj0 1#usize)
                        Result.ok (Sum.inl (out1, oi0, nj1))
                      | .Err e => Result.ok (Sum.inr (core.result.Result.Err e, out1))) =
                    (Result.ok (Sum.inl (writerOfSink w1 s1', oi1, nj1)) :
                      Result (_root_.Sum (flat.writer.Writer ByteBuf × Usize × Usize)
                        (core.result.Result U32 core.io.error.Error × flat.writer.Writer ByteBuf))) := by
            by_cases htk : takeOld = true
            · rw [evalWith_dite_pos htk] at hs1Run
              obtain ⟨sl, hsl, hs1Run⟩ := bind_lift_ok hs1Run
              obtain ⟨⟨r, w1⟩, q1c, hu32, hs1Run⟩ := bind_body_ok hs1Run
              obtain ⟨σ1, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
              rw [← hq] at hrel2
              cases r with
              | Err e =>
                cases Result.ok_injective hfin
                exact ⟨σ1, hrel2, (fun p' hp' _ hc => by cases Sum.inr.inj hp'; cases hc), (fun _ _ _ h => by cases h)⟩
              | Ok _ =>
                obtain ⟨oi1, hoi1, hfin⟩ := bind_eq_ok hfin
                cases Result.ok_injective hfin
                obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
                refine ⟨σ1, hrel2, (fun _ h => by cases h), fun w1' oi1' nj1' heq => ?_⟩
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
                exact ⟨s1', hs1', hmono1, fun hcap => by
                  simp only [htk, ↓reduceIte, hsl, hu32Buf hcap, hoi1, Std.bind_ok, Std.uncurry]⟩
            · rw [evalWith_dite_neg htk] at hs1Run
              obtain ⟨sl, hsl, hs1Run⟩ := bind_lift_ok hs1Run
              obtain ⟨⟨r, w1⟩, q1c, hu32, hs1Run⟩ := bind_body_ok hs1Run
              obtain ⟨σ1, hrel2, hu32Sim⟩ := writer_u32s_sim hrel1 hs0 hu32
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs1Run
              rw [← hq] at hrel2
              cases r with
              | Err e =>
                cases Result.ok_injective hfin
                exact ⟨σ1, hrel2, (fun p' hp' _ hc => by cases Sum.inr.inj hp'; cases hc), (fun _ _ _ h => by cases h)⟩
              | Ok _ =>
                obtain ⟨nj1, hnj1, hfin⟩ := bind_eq_ok hfin
                cases Result.ok_injective hfin
                obtain ⟨s1', hs1', hmono1, hu32Buf⟩ := hu32Sim w1 rfl
                refine ⟨σ1, hrel2, (fun _ h => by cases h), fun w1' oi1' nj1' heq => ?_⟩
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
                exact ⟨s1', hs1', hmono1, fun hcap => by
                  simp only [htk, Bool.false_eq_true, ↓reduceIte, hsl, hu32Buf hcap, hnj1, Std.bind_ok, Std.uncurry]⟩
          obtain ⟨σ1, hrel2, hs1Err, hs1Inl⟩ := hs1Step
          obtain ⟨hfinA0, hqA⟩ := MBody.evalWith_lift_ok hsARun
          obtain ⟨s2, hs2, hfinA⟩ := bind_eq_ok hfinA0
          rw [← hqA] at hrel2
          cases s1 with
          | inr p' =>
            cases Result.ok_injective hs2
            cases Result.ok_injective hfinA
            obtain ⟨sB, q2, hsBRun, hrun1⟩ := MBody.evalWith_bind_ok hrun1
            obtain ⟨hfinB, hqB⟩ := MBody.evalWith_lift_ok hsBRun
            rw [← hqB] at hrel2; cases Result.ok_injective hfinB
            obtain ⟨hfinC, hqC⟩ := MBody.evalWith_lift_ok hrun1
            rw [← hqC] at hrel2; cases Result.ok_injective hfinC
            exact ⟨σ1, hrel2, (fun p'' hp'' v hc => by cases Sum.inl.inj hp''; exact hs1Err p' rfl v hc),
              (fun _ _ h => by cases h)⟩
          | inl t1 =>
            rcases t1 with ⟨w1, oi1, nj1⟩
            obtain ⟨o1, ho1, hs2⟩ := bind_eq_ok hs2
            obtain ⟨wr1, hwr1, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            cases Result.ok_injective hfinA
            obtain ⟨s1', hs1', hmono1, hs1Buf⟩ := hs1Inl w1 oi1 nj1 rfl
            obtain ⟨sB, q2, hsBRun, hrun1⟩ := MBody.evalWith_bind_ok hrun1
            obtain ⟨hfinB, hqB⟩ := MBody.evalWith_lift_ok hsBRun
            rw [← hqB] at hrel2; cases Result.ok_injective hfinB
            obtain ⟨σ', hrel', herr, hrec⟩ := oracle () (oldBucket, new, w1, inp0, wr1, op0, oi1, nj1) q2 res0 rest0
              (MBody.evalWith_call_ok hrun1) hp0 he0 hla0 hwm0 hn0 hst0 σ1 σ_e s1' hrel2 hs1'
            refine ⟨σ', hrel', herr, fun wr' w' heq => ?_⟩
            obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec wr' w' heq
            refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
            rw [snapshot.encode.write_hint_bucket_loop1]
            dsimp only
            simp only [hoi, hnj, ↓reduceIte]
            rw [hi1, Std.bind_ok, holdLow, Std.bind_ok, Std.bind_ok, hi3, Std.bind_ok,
              holdId, Std.bind_ok, hnh, Std.bind_ok]
            dsimp only [Std.uncurry]
            rw [Std.bind_ok]
            dsimp only [Std.uncurry]
            rw [hu2Eq]
            rw [hord, Std.bind_ok]
            refine Eq.trans (congrArg (fun m => Std.bind (Std.bind m _) _)
              (by cases ord <;> exact htoSrc : _ = Result.ok takeOld)) ?_
            rw [Std.bind_ok]
            refine Eq.trans (congrArg (fun m => Std.bind (Std.bind m _) _)
              (?_ : _ = (Result.ok (Sum.inl (writerOfSink w1 s1', oi1, nj1)) :
                Result (_root_.Sum (flat.writer.Writer ByteBuf × Usize × Usize)
                  (core.result.Result U32 core.io.error.Error × flat.writer.Writer ByteBuf))))) ?_
            · refine Eq.trans ?_ (hs1Buf (Nat.le_trans hmono2 hcap))
              split <;> (apply congrArg (Std.bind _); funext _; apply congrArg (Std.bind _); funext ⟨r, _⟩; cases r <;> rfl)
            rw [Std.bind_ok]
            dsimp only [Std.uncurry]
            simp only [ho1, hwr1, Std.bind_ok]
            exact hrecBuf hcap
        · rw [evalWith_dite_neg hnj] at hsARun
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hsARun
          rw [← hq] at hrel0
          exact finishTail (Result.ok_injective hfin).symm (fun h => hnj h.2) hrel0
      · rw [evalWith_dite_neg hoi] at hsARun
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hsARun
        rw [← hq] at hrel0
        exact finishTail (Result.ok_injective hfin).symm (fun h => hoi h.1) hrel0)
    () (oldBucket, new, w, inp, written, oldPairs, oi, nj) q res rest hrun hp he hla hwm hn hst σ σ_end s hrel hs

private theorem write_hint_bucket_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {oldBucket : Slice U32} {new : Slice (U32 × U32)} {written : U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hp : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base)
    (he : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base)
    (hla : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base)
    (hwm : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base)
    (hn : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base)
    (hst : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hint_bucket.i3920175751.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp oldBucket new written).eval
      (Twin.Body.Kernel.snapshot.encode.write_hint_bucket.i3920175751.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp oldBucket new written).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ v w', res = (.Ok v, w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hint_bucket
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp oldBucket new written =
              .ok (.Ok v, writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hint_bucket.i3920175751.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨b, hb, hrun⟩ := body_bind_lift_ok hrun
  by_cases hbt : b = true
  · rw [body_dite_pos hbt] at hrun
    obtain ⟨b1, hb1, hrun⟩ := body_bind_lift_ok hrun
    by_cases hb1t : b1 = true
    · rw [body_dite_pos hb1t] at hrun
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun
      rw [← hq] at hrel; cases Result.ok_injective hfin
      refine ⟨σ, hrel, fun v w' heq => ?_⟩
      obtain ⟨hv, rfl⟩ := Prod.mk.inj heq
      cases core.result.Result.Ok.inj hv
      exact ⟨s, hs, Nat.le_refl _, fun _ => by
        unfold snapshot.encode.write_hint_bucket
        simp only [hb, hbt, hb1, hb1t, ↓reduceIte, Std.bind_ok]⟩
    · rw [body_dite_neg hb1t] at hrun
      obtain ⟨⟨r, w1⟩, q1, hu32, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ1, hrel1, hu32Sim⟩ := writer_u32s_sim hrel hs hu32
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun
      rw [← hq] at hrel1
      cases r with
      | Err e =>
        cases Result.ok_injective hfin
        exact ⟨σ1, hrel1, fun _ _ heq => by cases (Prod.mk.inj heq).1⟩
      | Ok _ =>
        obtain ⟨i1, hi1, hfin⟩ := bind_eq_ok hfin
        obtain ⟨i2, hi2, hfin⟩ := bind_eq_ok hfin
        obtain ⟨o1, ho1, hfin⟩ := bind_eq_ok hfin
        obtain ⟨wr1, hwr1, hfin⟩ := bind_eq_ok hfin
        cases Result.ok_injective hfin
        obtain ⟨s1, hs1, hmono1, hu32Buf⟩ := hu32Sim w1 rfl
        refine ⟨σ1, hrel1, fun v w' heq => ?_⟩
        obtain ⟨hv, rfl⟩ := Prod.mk.inj heq
        cases core.result.Result.Ok.inj hv
        refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
        unfold snapshot.encode.write_hint_bucket
        dsimp only
        simp only [hb, hbt, hb1, hb1t, Bool.false_eq_true, ↓reduceIte, hu32Buf hcap, hi1, hi2, ho1, hwr1,
          Std.bind_ok, Std.uncurry]
  · rw [body_dite_neg hbt] at hrun
    obtain ⟨b1, hb1, hrun⟩ := body_bind_lift_ok hrun
    by_cases hb1t : b1 = true
    · rw [body_dite_pos hb1t] at hrun
      obtain ⟨it0, hit0, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨σ', hrel', hl0Sim⟩ := write_hint_bucket_loop0_sim hrel hs hrun
      refine ⟨σ', hrel', fun v w' heq => ?_⟩
      obtain ⟨s', hs', hmono, hl0Buf⟩ := hl0Sim v w' heq
      refine ⟨s', hs', hmono, fun hcap => ?_⟩
      unfold snapshot.encode.write_hint_bucket
      dsimp only
      simp only [hb, hbt, hb1, hb1t, Bool.false_eq_true, ↓reduceIte, hit0, hl0Buf hcap, Std.bind_ok]
    · rw [body_dite_neg hb1t] at hrun
      obtain ⟨op, hop, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨lres, q1, hl1, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ1, hrel1, hl1Err, hl1Inr⟩ := write_hint_bucket_loop1_sim hp he hla hwm hn hst hrel hs hl1
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun
      rw [← hq] at hrel1
      cases lres with
      | inl p' =>
        cases Result.ok_injective hfin
        exact ⟨σ1, hrel1, fun v _ heq => absurd (Prod.mk.inj heq).1 (hl1Err res rfl v)⟩
      | inr p1 =>
        rcases p1 with ⟨wr1, w1⟩
        cases Result.ok_injective hfin
        obtain ⟨s1, hs1, hmono1, hl1Buf⟩ := hl1Inr wr1 w1 rfl
        refine ⟨σ1, hrel1, fun v w' heq => ?_⟩
        obtain ⟨hv, rfl⟩ := Prod.mk.inj heq
        cases core.result.Result.Ok.inj hv
        refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
        unfold snapshot.encode.write_hint_bucket
        dsimp only
        simp only [hb, hbt, hb1, hb1t, Bool.false_eq_true, ↓reduceIte, hop, hl1Buf hcap, Std.bind_ok]
        rfl

private theorem write_hints_extending_loop0_loop0_writer_indep
    {W1 W2 : Type} (w1 : flat.writer.Writer W1) (w2 : flat.writer.Writer W2)
    (inp : parse.Input) (img : flat.Image) (nc nmc tk onc onmc : U32)
    (odir ohints : Slice U32) (nent : alloc.vec.Vec (U32 × U32))
    (wh : U32) (ni : Usize) (nk : U32) (it : core.ops.range.Range U32)
    (nk1 : U32) (ob : Slice U32) (ni1 i1 i2 i3 i4 : Usize)
    (res : Usize)
    (h : snapshot.encode.write_hints_extending_loop0_loop0 w1 inp img nc nmc tk onc onmc
      odir ohints nent wh ni nk it nk1 ob ni1 i1 i2 i3 i4 = .ok res) :
    snapshot.encode.write_hints_extending_loop0_loop0 w2 inp img nc nmc tk onc onmc
      odir ohints nent wh ni nk it nk1 ob ni1 i1 i2 i3 i4 = .ok res := by
  let f2 := @snapshot.encode.write_hints_extending_loop0_loop0 W2
  change f2 w2 inp img nc nmc tk onc onmc
    odir ohints nent wh ni nk it nk1 ob ni1 i1 i2 i3 i4 = .ok res
  revert w1 inp img nc nmc tk onc onmc odir ohints nent wh ni nk it nk1 ob ni1 i1 i2 i3 i4 res h
  partial_induct snapshot.encode.write_hints_extending_loop0_loop0
  intro loop ih w1 inp img nc nmc tk onc onmc odir ohints nent wh ni nk it nk1 ob ni1 i1 i2 i3 i4 res h
  beta_reduce at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  by_cases hlt : ni1 < nent.len
  · simp only [hlt, ↓reduceIte] at hs0
    obtain ⟨⟨i6, _⟩, hidx, hs0⟩ := bind_eq_ok hs0
    change (if i6 = nk1 then _ else _) = _ at hs0
    by_cases heq : i6 = nk1
    · simp only [heq, ↓reduceIte] at hs0
      obtain ⟨niEnd, hniEnd, hs0⟩ := bind_eq_ok hs0
      cases Result.ok_injective hs0
      have hrec := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      dsimp only [f2]
      rw [snapshot.encode.write_hints_extending_loop0_loop0.eq_1]
      simp only [hlt, ↓reduceIte, hidx, heq, hniEnd, Std.bind_ok, Std.uncurry]
      exact hrec
    · simp only [heq, ↓reduceIte] at hs0
      cases Result.ok_injective hs0
      cases Result.ok_injective h
      dsimp only [f2]
      rw [snapshot.encode.write_hints_extending_loop0_loop0.eq_1]
      simp only [hlt, ↓reduceIte, hidx, heq, Std.bind_ok, Std.uncurry]
  · simp only [hlt, ↓reduceIte] at hs0
    cases Result.ok_injective hs0
    cases Result.ok_injective h
    dsimp only [f2]
    rw [snapshot.encode.write_hints_extending_loop0_loop0]
    simp only [hlt, ↓reduceIte, Std.bind_ok]

private theorem write_hints_extending_loop0_sim {own : Option InputId}
    {iter : core.ops.range.Range U32}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {img : flat.Image} {nc nmc tk onc onmc : U32}
    {odir ohints : Slice U32} {nent : alloc.vec.Vec (U32 × U32)}
    {wh : U32} {ni i1 i2 i3 i4 : Usize}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hp : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base)
    (he : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base)
    (hla : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base)
    (hwm : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base)
    (hn : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base)
    (hst : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hints_extending_loop0.i2734486883.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp img nc nmc tk onc onmc odir ohints nent wh ni i1 i2 i3 i4).eval
      (Twin.Body.Kernel.snapshot.encode.write_hints_extending_loop0.i2734486883.LeapRefinement.Host.Twin.Bodies.L006_4
      iter w inp img nc nmc tk onc onmc odir ohints nent wh ni i1 i2 i3 i4).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hints_extending_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink w s) inp img nc nmc tk onc onmc odir ohints nent wh ni i1 i2 i3 i4 =
              .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hints_extending_loop0.i2734486883.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.ops.range.Range U32 ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × flat.Image × U32 × U32 × U32 × U32 × U32 ×
        Slice U32 × Slice U32 × alloc.vec.Vec (U32 × U32) ×
        U32 × Usize × Usize × Usize × Usize × Usize) →
      Cursor pureSignature →
      core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) →
      Cursor pureSignature → Prop :=
    fun _ p q0 res0 rest0 =>
      FlatBaseOK PageRecordKind.PackedNode.record p.2.2.1.t.scope.packed.base →
      FlatBaseOK PageRecordKind.ArrayU322.record p.2.2.1.t.scope.extra.base →
      FlatBaseOK PageRecordKind.U32.record p.2.2.1.t.scope.level_args.base →
      FlatBaseOK PageRecordKind.U64.record p.2.2.1.t.scope.wide_masks.base →
      FlatBaseOK PageRecordKind.ArcBigUint.record p.2.2.1.t.scope.nats.base →
      FlatBaseOK PageRecordKind.ArcString.record p.2.2.1.t.scope.strs.base →
      ∀ σ0 σ_e s0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some s0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ w', res0 = (.Ok (), w') →
            ∃ s', σ'.staged = some s' ∧ s0.pos ≤ s'.pos ∧
              ∀ _hcap : s'.pos ≤ U64.max,
                snapshot.encode.write_hints_extending_loop0
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  p.1 (writerOfSink p.2.1 s0) p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
                  p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 =
                  .ok (.Ok (), writerOfSink w' s')
  exact Body.mutual_spec (spec := P) _
    (fun i p calls oracle q0 res0 rest0 hrun0 hp0 he0 hla0 hwm0 hn0 hst0 σ0 σ_e s0 hrel0 hs0 => by
      cases i
      rcases p with ⟨it0, w0, inp0, img0, nc0, nmc0, tk0, onc0, onmc0, odir0, oh0, nent0, wh0, ni0, j1, j2, j3, j4⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        by_cases hni : ni0 = nent0.len
        · rw [evalWith_dite_pos hni] at hrun1
          obtain ⟨⟨r, w1, c⟩, q1, hstr, hrun1⟩ := bind_body_ok hrun1
          obtain ⟨σ1, hrel1, hstrSim⟩ := stream_hint_table_extending_sim hrel0 hs0 hstr
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1
          cases r with
          | Err e =>
            cases Result.ok_injective hfin
            exact ⟨σ1, hrel1, fun _ heq => by cases (Prod.mk.inj heq).1⟩
          | Ok val =>
            obtain ⟨s1, hs1, hmono1, hstrBuf⟩ := hstrSim val w1 c rfl
            refine ⟨σ1, hrel1, fun w' heq => ?_⟩
            obtain ⟨hr, rfl⟩ := Prod.mk.inj heq
            refine ⟨s1, hs1, hmono1, fun hcap => ?_⟩
            rw [snapshot.encode.write_hints_extending_loop0.eq_1]
            dsimp only
            rw [hnext, Std.bind_ok]
            dsimp only [Std.uncurry]
            simp only [hni, ↓reduceIte]
            rw [hstrBuf hcap, Std.bind_ok]
            dsimp only [Std.uncurry]
            dsimp only at hfin
            rcases c with ⟨_, _, _, _, _, dirNi, _⟩
            change (if dirNi = nent0.len then
                if val = wh0 then Result.ok (core.result.Result.Ok (), w1)
                else do let _ ← core.fmt.Arguments.from_str (toStr "hint directory total mismatch"); fail Error.panic
              else do let _ ← core.fmt.Arguments.from_str (toStr "a hinted node's key beyond the index"); fail Error.panic) =
              Result.ok res0 at hfin
            by_cases hdn : dirNi = nent0.len
            · simp only [hdn, ↓reduceIte] at hfin ⊢
              by_cases hvw : val = wh0
              · simp only [hvw, ↓reduceIte] at hfin ⊢
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
                rfl
              · simp only [hvw, ↓reduceIte] at hfin
                obtain ⟨_, _, hfail⟩ := bind_eq_ok hfin
                exact absurd hfail result_fail_ne_ok
            · simp only [hdn, ↓reduceIte] at hfin
              obtain ⟨_, _, hfail⟩ := bind_eq_ok hfin
              exact absurd hfail result_fail_ne_ok
        · rw [evalWith_dite_neg hni] at hrun1
          obtain ⟨hfail, _⟩ := MBody.evalWith_lift_ok hrun1
          obtain ⟨_, _, hfail'⟩ := bind_eq_ok hfail
          exact absurd hfail' result_fail_ne_ok
      | some nk =>
        obtain ⟨o1, ho1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨ob, hob, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨niEnd, hskip, hrun1⟩ := bind_lift_ok hrun1
        have hskipBuf := write_hints_extending_loop0_loop0_writer_indep w0 (writerOfSink w0 s0)
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hskip
        obtain ⟨⟨sl, back⟩, hsl, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨sorted, qsort, hsort, hrun1⟩ := bind_body_ok hrun1
        have hsorted := snapshot.encode.order_hint_bucket_src hp0 he0 hla0 hwm0 hn0 hst0
          (SimpleReplies.allLegal hrel0) hsort
        have hrelSort := simpleReplies_after_stateless (by reads_within) hrel0 hsort
        obtain ⟨⟨r, w1⟩, q1, hbk, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ1, hrel1, hbkSim⟩ := write_hint_bucket_sim hp0 he0 hla0 hwm0 hn0 hst0 hrelSort hs0 hbk
        cases r with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel1; cases Result.ok_injective hfin
          exact ⟨σ1, hrel1, fun _ heq => by cases (Prod.mk.inj heq).1⟩
        | Ok val =>
          obtain ⟨restored, hfill, hrun1⟩ := bind_lift_ok hrun1
          obtain ⟨s1, hs1, hmono1, hbkBuf⟩ := hbkSim val w1 rfl
          obtain ⟨σ', hrel', hrec⟩ := oracle ()
            (it1, w1, inp0, img0, nc0, nmc0, tk0, onc0, onmc0, odir0, oh0, back restored, val, niEnd, j1, j2, j3, j4)
            q1 res0 rest0 (MBody.evalWith_call_ok hrun1) hp0 he0 hla0 hwm0 hn0 hst0 σ1 σ_e s1 hrel1 hs1
          refine ⟨σ', hrel', fun w' heq => ?_⟩
          obtain ⟨s', hs', hmono2, hrecBuf⟩ := hrec w' heq
          refine ⟨s', hs', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
          rw [snapshot.encode.write_hints_extending_loop0]
          simp only [hnext, ho1, hob, hskipBuf, hsl, hsorted, hbkBuf (Nat.le_trans hmono2 hcap), hfill,
            Std.bind_ok, Std.uncurry]
          exact hrecBuf hcap)
    () (iter, w, inp, img, nc, nmc, tk, onc, onmc, odir, ohints, nent, wh, ni, i1, i2, i3, i4)
    q res rest hrun hp he hla hwm hn hst σ σ_end s hrel hs

private theorem write_hints_extending_sim {own : Option InputId}
    {w : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {img : flat.Image} {nodeCount nameCount totKeys : U32}
    {σ σ_end : ReplyState} {s : Sink}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hp : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base)
    (he : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base)
    (hla : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base)
    (hwm : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base)
    (hn : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base)
    (hst : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s)
    (hrun : (Twin.Body.Kernel.snapshot.encode.write_hints_extending.i3134905329.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp img nodeCount nameCount totKeys).eval
      (Twin.Body.Kernel.snapshot.encode.write_hints_extending.i3134905329.LeapRefinement.Host.Twin.Bodies.L006_4
      w inp img nodeCount nameCount totKeys).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ s', σ'.staged = some s' ∧ s.pos ≤ s'.pos ∧
          ∀ _hcap : s'.pos ≤ U64.max,
            snapshot.encode.write_hints_extending
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink w s) inp img nodeCount nameCount totKeys =
              .ok (.Ok (), writerOfSink w' s') := by
  rw [Twin.Body.Kernel.snapshot.encode.write_hints_extending.i3134905329.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨i0, hi0, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨on0, hon0, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨i1, hi1, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨onm0, honm0, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨odir, hodir, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨ohints, hohints, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨nent, q2, hentries, hrun⟩ := body_bind_ok hrun
  have hrel2 := simpleReplies_after_stateless (by reads_within) hrel hentries
  rw [Twin.Body.Kernel.snapshot.encode.new_hint_entries.eq_body] at hentries
  obtain ⟨st0, hst0, hentries⟩ := body_bind_lift_ok hentries
  obtain ⟨it0, hit0, hl0⟩ := body_bind_lift_ok hentries
  have hl0Src := snapshot.encode.new_hint_entries_loop0_src hp
    (SimpleReplies.allLegal hrel) hl0
  obtain ⟨⟨s1, back⟩, hdm, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨s2, hsort, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨σ', hrel', hl1Sim⟩ := write_hints_extending_loop0_sim hp he hla hwm hn hst hrel2 hs hrun
  refine ⟨σ', hrel', fun w' heq => ?_⟩
  obtain ⟨s', hs', hmono, hl1Buf⟩ := hl1Sim w' heq
  refine ⟨s', hs', hmono, fun hcap => ?_⟩
  unfold snapshot.encode.write_hints_extending
  have hsortSrc : core.slice.Slice.sort_unstable_by_key
      (snapshot.encode.write_hints_extending.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32U32U32
        (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr))
      core.cmp.OrdU32 s1 () = .ok s2 := hsort
  simp only [hi0, hon0, hi1, honm0, hodir, hohints, snapshot.encode.new_hint_entries, hst0, hit0, hl0Src, hdm, hsortSrc,
    Std.bind_ok, Std.uncurry]
  exact hl1Buf hcap

private noncomputable abbrev encodeBaseWordsBody
    (baseImg : Option (alloc.sync.Arc flat.Image))
    (w9 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
    (pl4 : snapshot.encode.Pools) :
    Body pureSignature (_root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        Option (alloc.sync.Arc flat.Image) × snapshot.encode.Pools)
      (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error)) :=
  Option.casesOn baseImg
    (Body.lift (Result.ok (Sum.inl (w9, none, pl4))))
    fun img =>
      (Body.lift (lift (alloc.sync.Arc.deref img))).bind fun i =>
      (Body.lift (flat.Image.section_bytes i flat.WORDS)).bind fun s1 =>
      (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
        w9 flat.WORDS s1).bind fun a =>
      Body.lift (let (r10, val14) := a; match r10 with
        | .Ok _ => Result.ok (Sum.inl (val14, some img, pl4))
        | .Err e => Result.ok (Sum.inr (core.result.Result.Err e)))

private theorem encode_base_words_step {own : Option InputId}
    {baseImg : Option (alloc.sync.Arc flat.Image)}
    {w9 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {pl4 : snapshot.encode.Pools}
    {σ10 σ_end : ReplyState} {s10 : Sink} {q10 q11 : Cursor pureSignature}
    {sW : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        Option (alloc.sync.Arc flat.Image) × snapshot.encode.Pools)
      (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error)}
    (hrel10 : SimpleReplies pureClosures own σ10 q10 σ_end)
    (hs10 : σ10.staged = some s10)
    (hsWRun : (encodeBaseWordsBody baseImg w9 pl4).eval (encodeBaseWordsBody baseImg w9 pl4).entry q10 = .ok (sW, q11)) :
    ∃ σ11, SimpleReplies pureClosures own σ11 q11 σ_end ∧
      (∀ e, sW = .inr e → ∀ bw', e ≠ .Ok bw') ∧
      ∀ w10 bi1 pl5, sW = .inl (w10, bi1, pl5) →
        ∃ s11, σ11.staged = some s11 ∧ s10.pos ≤ s11.pos ∧
          ∀ _hcap : s11.pos ≤ U64.max,
            (match baseImg with
            | none => Result.ok (Sum.inl (writerOfSink w9 s10, none, pl4))
            | some img => do
              let i ← lift (alloc.sync.Arc.deref img)
              let s1 ← flat.Image.section_bytes i flat.WORDS
              let (r10, val14) ← flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr)
                (ByteBuf.seekInst defaultIoErr) (writerOfSink w9 s10) flat.WORDS s1
              match r10 with
              | .Ok _ => Result.ok (Sum.inl (val14, some img, pl4))
              | .Err e => Result.ok (Sum.inr (core.result.Result.Err e))) =
            (Result.ok (Sum.inl (writerOfSink w10 s11, bi1, pl5)) :
              Result (_root_.Sum
                (flat.writer.Writer ByteBuf × Option (alloc.sync.Arc flat.Image) × snapshot.encode.Pools)
                (core.result.Result ByteBuf core.io.error.Error))) := by
  cases baseImg with
  | none =>
    dsimp only [encodeBaseWordsBody] at hsWRun
    obtain ⟨hfin, hq⟩ := body_lift_ok hsWRun
    rw [← hq] at hrel10; cases Result.ok_injective hfin
    refine ⟨σ10, hrel10, (fun _ h => by cases h), fun w10 bi1 pl5 heq => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
    exact ⟨s10, hs10, Nat.le_refl _, fun _ => rfl⟩
  | some img =>
    obtain ⟨i0, hi0, hsWRun⟩ := body_bind_lift_ok hsWRun
    obtain ⟨sl, hsl, hsWRun⟩ := body_bind_lift_ok hsWRun
    obtain ⟨⟨r10, w10⟩, q11a, hput, hsWRun⟩ := body_bind_ok hsWRun
    obtain ⟨σ11, hrel11, hputSim⟩ := writer_put_sim hrel10 hs10 hput
    obtain ⟨hfin, hq⟩ := body_lift_ok hsWRun
    rw [← hq] at hrel11
    cases r10 with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ11, hrel11, (fun _ hp' _ hc => by cases Sum.inr.inj hp'; cases hc),
        (fun _ _ _ h => by cases h)⟩
    | Ok _ =>
      cases Result.ok_injective hfin
      obtain ⟨s11, hs11, hmono11, hputBuf⟩ := hputSim w10 rfl
      refine ⟨σ11, hrel11, (fun _ h => by cases h), fun w10' bi1' pl5' heq => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
      exact ⟨s11, hs11, hmono11, fun hcap => by
        simp only [hi0, hsl, hputBuf hcap, Std.bind_ok, Std.uncurry]⟩

private noncomputable abbrev encodeBaseBytesBody
    (bi1 : Option (alloc.sync.Arc flat.Image))
    (w11 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) :
    Body pureSignature (_root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        Option (alloc.sync.Arc flat.Image))
      (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error)) :=
  Option.casesOn bi1
    (Body.lift (Result.ok (Sum.inl (w11, none))))
    fun img =>
      (Body.lift (lift (alloc.sync.Arc.deref img))).bind fun i =>
      (Body.lift (flat.Image.section_bytes i flat.BYTES)).bind fun s3 =>
      (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
        w11 flat.BYTES s3).bind fun a =>
      Body.lift (let (r11, out2) := a; match r11 with
        | .Ok _ => Result.ok (Sum.inl (out2, some img))
        | .Err e => Result.ok (Sum.inr (core.result.Result.Err e)))

private theorem encode_base_bytes_step {own : Option InputId}
    {bi1 : Option (alloc.sync.Arc flat.Image)}
    {w11 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {σ12 σ_end : ReplyState} {s12 : Sink} {q12 q13 : Cursor pureSignature}
    {sB : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        Option (alloc.sync.Arc flat.Image))
      (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error)}
    (hrel12 : SimpleReplies pureClosures own σ12 q12 σ_end)
    (hs12 : σ12.staged = some s12)
    (hsBRun : (encodeBaseBytesBody bi1 w11).eval (encodeBaseBytesBody bi1 w11).entry q12 = .ok (sB, q13)) :
    ∃ σ13, SimpleReplies pureClosures own σ13 q13 σ_end ∧
      (∀ e, sB = .inr e → ∀ bw', e ≠ .Ok bw') ∧
      ∀ w12 bi2, sB = .inl (w12, bi2) →
        ∃ s13, σ13.staged = some s13 ∧ s12.pos ≤ s13.pos ∧
          ∀ _hcap : s13.pos ≤ U64.max,
            (match bi1 with
            | none => Result.ok (Sum.inl (writerOfSink w11 s12, none))
            | some img => do
              let i ← lift (alloc.sync.Arc.deref img)
              let s3 ← flat.Image.section_bytes i flat.BYTES
              let (r11, out2) ← flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr)
                (ByteBuf.seekInst defaultIoErr) (writerOfSink w11 s12) flat.BYTES s3
              match r11 with
              | .Ok _ => Result.ok (Sum.inl (out2, some img))
              | .Err e => Result.ok (Sum.inr (core.result.Result.Err e))) =
            (Result.ok (Sum.inl (writerOfSink w12 s13, bi2)) :
              Result (_root_.Sum
                (flat.writer.Writer ByteBuf × Option (alloc.sync.Arc flat.Image))
                (core.result.Result ByteBuf core.io.error.Error))) := by
  cases bi1 with
  | none =>
    dsimp only [encodeBaseBytesBody] at hsBRun
    obtain ⟨hfin, hq⟩ := body_lift_ok hsBRun
    rw [← hq] at hrel12; cases Result.ok_injective hfin
    refine ⟨σ12, hrel12, (fun _ h => by cases h), fun w12 bi2 heq => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
    exact ⟨s12, hs12, Nat.le_refl _, fun _ => rfl⟩
  | some img =>
    obtain ⟨i0, hi0, hsBRun⟩ := body_bind_lift_ok hsBRun
    obtain ⟨sl, hsl, hsBRun⟩ := body_bind_lift_ok hsBRun
    obtain ⟨⟨r11, w12⟩, q13a, hput, hsBRun⟩ := body_bind_ok hsBRun
    obtain ⟨σ13, hrel13, hputSim⟩ := writer_put_sim hrel12 hs12 hput
    obtain ⟨hfin, hq⟩ := body_lift_ok hsBRun
    rw [← hq] at hrel13
    cases r11 with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ13, hrel13, (fun _ hp' _ hc => by cases Sum.inr.inj hp'; cases hc),
        (fun _ _ h => by cases h)⟩
    | Ok _ =>
      cases Result.ok_injective hfin
      obtain ⟨s13, hs13, hmono13, hputBuf⟩ := hputSim w12 rfl
      refine ⟨σ13, hrel13, (fun _ h => by cases h), fun w12' bi2' heq => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
      exact ⟨s13, hs13, hmono13, fun hcap => by
        simp only [hi0, hsl, hputBuf hcap, Std.bind_ok, Std.uncurry]⟩

private noncomputable abbrev encodeHintsBody
    (inp : parse.Input) (bi2 : Option (alloc.sync.Arc flat.Image))
    (w13 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
    (ncH nmcH tkH : U32) :
    Body pureSignature (_root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error)) :=
  Option.casesOn bi2
    ((Twin.Body.Kernel.snapshot.encode.write_hints_fresh.i2132426460.LeapRefinement.Host.Twin.Bodies.L006_4
        w13 inp ncH nmcH tkH).bind fun a =>
      Body.lift (let (r12, out4) := a; match r12 with
        | .Ok _ => Result.ok (Sum.inl out4)
        | .Err e => Result.ok (Sum.inr (core.result.Result.Err e))))
    fun img =>
      (Body.lift (lift (alloc.sync.Arc.deref img))).bind fun i2 =>
      (Twin.Body.Kernel.snapshot.encode.write_hints_extending.i3134905329.LeapRefinement.Host.Twin.Bodies.L006_4
        w13 inp i2 ncH nmcH tkH).bind fun a =>
      Body.lift (let (r12, out4) := a; match r12 with
        | .Ok _ => Result.ok (Sum.inl out4)
        | .Err e => Result.ok (Sum.inr (core.result.Result.Err e)))

private theorem encode_hints_step {own : Option InputId}
    {inp : parse.Input} {bi2 : Option (alloc.sync.Arc flat.Image)}
    {w13 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {ncH nmcH tkH : U32}
    {σ14 σ_end : ReplyState} {s14 : Sink} {q14 q15 : Cursor pureSignature}
    {sH : _root_.Sum
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error)}
    (hpB : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base)
    (heB : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base)
    (hlaB : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base)
    (hwmB : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base)
    (hnB : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base)
    (hstB : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base)
    (hrel14 : SimpleReplies pureClosures own σ14 q14 σ_end)
    (hs14 : σ14.staged = some s14)
    (hsHRun : (encodeHintsBody inp bi2 w13 ncH nmcH tkH).eval (encodeHintsBody inp bi2 w13 ncH nmcH tkH).entry q14 = .ok (sH, q15)) :
    ∃ σ15, SimpleReplies pureClosures own σ15 q15 σ_end ∧
      (∀ e, sH = .inr e → ∀ bw', e ≠ .Ok bw') ∧
      ∀ w14, sH = .inl w14 →
        ∃ s15, σ15.staged = some s15 ∧ s14.pos ≤ s15.pos ∧
          ∀ _hcap : s15.pos ≤ U64.max,
            (match bi2 with
            | none => do
              let (r12, out4) ← snapshot.encode.write_hints_fresh
                (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                (writerOfSink w13 s14) inp ncH nmcH tkH
              match r12 with
              | .Ok _ => Result.ok (Sum.inl out4)
              | .Err e => Result.ok (Sum.inr (core.result.Result.Err e))
            | some img => do
              let i2 ← lift (alloc.sync.Arc.deref img)
              let (r12, out4) ← snapshot.encode.write_hints_extending
                (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                (writerOfSink w13 s14) inp i2 ncH nmcH tkH
              match r12 with
              | .Ok _ => Result.ok (Sum.inl out4)
              | .Err e => Result.ok (Sum.inr (core.result.Result.Err e))) =
            (Result.ok (Sum.inl (writerOfSink w14 s15)) :
              Result (_root_.Sum (flat.writer.Writer ByteBuf)
                (core.result.Result ByteBuf core.io.error.Error))) := by
  cases bi2 with
  | none =>
    obtain ⟨⟨r12, w14⟩, q15a, hwf, hsHRun⟩ := body_bind_ok hsHRun
    obtain ⟨σ15, hrel15, hwfSim⟩ := write_hints_fresh_sim
      hpB heB hlaB hwmB hnB hstB hrel14 hs14 hwf
    obtain ⟨hfin, hq⟩ := body_lift_ok hsHRun
    rw [← hq] at hrel15
    cases r12 with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ15, hrel15, (fun _ hp' _ hc => by cases Sum.inr.inj hp'; cases hc),
        (fun _ h => by cases h)⟩
    | Ok _ =>
      cases Result.ok_injective hfin
      obtain ⟨s15, hs15, hmono15, hwfBuf⟩ := hwfSim w14 rfl
      refine ⟨σ15, hrel15, (fun _ h => by cases h), fun w14' heq => ?_⟩
      cases Sum.inl.inj heq
      exact ⟨s15, hs15, hmono15, fun hcap => by
        simp only [hwfBuf hcap, Std.bind_ok, Std.uncurry]⟩
  | some img =>
    obtain ⟨i2, hi2, hsHRun⟩ := body_bind_lift_ok hsHRun
    obtain ⟨⟨r12, w14⟩, q15a, hwe, hsHRun⟩ := body_bind_ok hsHRun
    obtain ⟨σ15, hrel15, hweSim⟩ := write_hints_extending_sim
      hpB heB hlaB hwmB hnB hstB hrel14 hs14 hwe
    obtain ⟨hfin, hq⟩ := body_lift_ok hsHRun
    rw [← hq] at hrel15
    cases r12 with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ15, hrel15, (fun _ hp' _ hc => by cases Sum.inr.inj hp'; cases hc),
        (fun _ h => by cases h)⟩
    | Ok _ =>
      cases Result.ok_injective hfin
      obtain ⟨s15, hs15, hmono15, hweBuf⟩ := hweSim w14 rfl
      refine ⟨σ15, hrel15, (fun _ h => by cases h), fun w14' heq => ?_⟩
      cases Sum.inl.inj heq
      exact ⟨s15, hs15, hmono15, fun hcap => by
        simp only [hi2, hweBuf hcap, Std.bind_ok, Std.uncurry]⟩

private theorem stream_direct_flush_buf_sim {own : Option InputId}
    {I : Type} {In Out : I → Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    {out0 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {buf0 : alloc.vec.Vec U8} {b : Bool}
    {σ0 σ_e : ReplyState} {sk0 : Sink} {q0 q1a : Cursor pureSignature}
    {s4 : _root_.Sum (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × alloc.vec.Vec U8)
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))}
    (hrel0 : SimpleReplies pureClosures own σ0 q0 σ_e)
    (hs0 : σ0.staged = some sk0)
    (hs4Run : (if _ : b = true then
        (MBody.lift (I := I) (In := In) (Out := Out) (Result.ok (Sum.inl (out0, buf0))))
      else (MBody.ofBody (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
        out0 flat.BOOTSTRAP (alloc.vec.Vec.deref buf0))).bind fun a =>
        MBody.lift (let (r, out1) := a; match r with
          | .Ok _ => do
            let buf1 ← alloc.vec.Vec.clear alloc.alloc.Global buf0
            Result.ok (Sum.inl (out1, buf1))
          | .Err _ => Result.ok (Sum.inr (r, out1)))).evalWith cc
      (if _ : b = true then
        (MBody.lift (I := I) (In := In) (Out := Out) (Result.ok (Sum.inl (out0, buf0))))
      else (MBody.ofBody (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
        out0 flat.BOOTSTRAP (alloc.vec.Vec.deref buf0))).bind fun a =>
        MBody.lift (let (r, out1) := a; match r with
          | .Ok _ => do
            let buf1 ← alloc.vec.Vec.clear alloc.alloc.Global buf0
            Result.ok (Sum.inl (out1, buf1))
          | .Err _ => Result.ok (Sum.inr (r, out1)))).entry q0 = .ok (s4, q1a)) :
    ∃ σ1a, SimpleReplies pureClosures own σ1a q1a σ_e ∧
      (∀ p', s4 = .inr p' → p'.1 ≠ .Ok ()) ∧
      ∀ out1 buf1, s4 = .inl (out1, buf1) →
        ∃ sk1a, σ1a.staged = some sk1a ∧ sk0.pos ≤ sk1a.pos ∧
          ∀ _hcap : sk1a.pos ≤ U64.max,
            (b = true ∧ out1 = out0 ∧ buf1 = buf0 ∧ sk1a = sk0) ∨
            (b = false ∧
              flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                (writerOfSink out0 sk0) flat.BOOTSTRAP (alloc.vec.Vec.deref buf0) =
                .ok (.Ok (), writerOfSink out1 sk1a) ∧
              alloc.vec.Vec.clear alloc.alloc.Global buf0 = .ok buf1) := by
  by_cases hbt : b = true
  · rw [evalWith_dite_pos hbt] at hs4Run
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs4Run
    rw [← hq] at hrel0
    cases Result.ok_injective hfin
    refine ⟨σ0, hrel0, (fun _ h => by cases h), fun out1 buf1 heq => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
    exact ⟨sk0, hs0, le_rfl, fun _ => .inl ⟨hbt, rfl, rfl, rfl⟩⟩
  · have hbf : b = false := Bool.eq_false_iff.mpr hbt
    rw [evalWith_dite_neg hbt] at hs4Run
    obtain ⟨⟨r, out1⟩, q1b, hput, hs4Run⟩ := bind_body_ok hs4Run
    obtain ⟨σ1b, hrel1b, hputSim⟩ := writer_put_sim hrel0 hs0 hput
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs4Run
    rw [← hq] at hrel1b
    cases r with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ1b, hrel1b, (fun p' hp' hc => by cases Sum.inr.inj hp'; cases hc),
        (fun _ _ h => by cases h)⟩
    | Ok _ =>
      obtain ⟨buf1, hclr, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      obtain ⟨sk1b, hsk1b, hmono1b, hputBuf⟩ := hputSim out1 rfl
      refine ⟨σ1b, hrel1b, (fun _ h => by cases h), fun out1' buf1' heq => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
      exact ⟨sk1b, hsk1b, hmono1b, fun hcap => .inr ⟨hbf, hputBuf hcap, hclr⟩⟩

private theorem stream_direct_none_eq {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out0 out1 out2 : flat.writer.Writer W} {inp0 : parse.Input}
    {buf0 buf1 : alloc.vec.Vec U8} {m0 m1 : U32} {a0 : Array U8 32#usize}
    {it0 : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {inst0 : alloc.sync.Arc parse.artifact.Installed} {nm0 : Slice U8} {nl0 dl0 : U32}
    {i10 : parse.artifact.Installed} {it10 it11 : core.slice.iter.Iter U32}
    {s0s : Str} {i20 i30 : Usize} {s10 : Str} {a10 : alloc.sync.Arc Str}
    {a20 a30 : Array U8 32#usize} {p0 : parse.artifact.manifest.Provenance}
    {v0 : alloc.vec.Vec U32} {ir0 : parse.artifact.InstalledRows} {s20 : Str}
    {b : Bool} {i4 : parse.artifact.Installed} {s5 : Slice U8}
    (hnext : core.slice.iter.IteratorSliceIter.next it10 = .ok (none, it11))
    (hb : alloc.vec.Vec.is_empty alloc.alloc.Global buf0 = .ok b)
    (hs4 : (b = true ∧ out1 = out0 ∧ buf1 = buf0) ∨
      (b = false ∧
        flat.writer.Writer.put wi si out0 flat.BOOTSTRAP (alloc.vec.Vec.deref buf0) = .ok (.Ok (), out1) ∧
        alloc.vec.Vec.clear alloc.alloc.Global buf0 = .ok buf1))
    (hi4 : lift (alloc.sync.Arc.deref inst0) = .ok i4)
    (hs5 : storage.packed.MappedArtifactRows.encoded_tables i4.rows = .ok s5)
    (hput2 : flat.writer.Writer.put wi si out1 flat.BOOTSTRAP s5 = .ok (.Ok (), out2)) :
    parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si
      out0 inp0 buf0 m0 a0 it0 m1 inst0 nm0 nl0 dl0 i10 it10
      s0s i20 i30 s10 a10 a20 a30 p0 v0 ir0 s20 =
      .ok (.inr (out2, inp0, buf1)) := by
  rw [parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0.eq_def]
  rcases hs4 with ⟨hbt, rfl, rfl⟩ | ⟨hbf, hput1, hclr⟩
  · simp only [hnext, hb, hbt, ↓reduceIte, hi4, hs5, hput2, Std.bind_ok, Std.uncurry]
  · simp only [hnext, hb, hbf, Bool.false_eq_true, ↓reduceIte, hput1, hclr, hi4, hs5, hput2,
      Std.bind_ok, Std.uncurry]

private theorem stream_direct_some_ge_eq {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out0 out1 : flat.writer.Writer W} {inp0 : parse.Input}
    {buf0 buf1 buf2 : alloc.vec.Vec U8} {m0 m1 : U32} {a0 : Array U8 32#usize}
    {it0 : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {inst0 : alloc.sync.Arc parse.artifact.Installed} {nm0 : Slice U8} {nl0 dl0 : U32}
    {i10 : parse.artifact.Installed} {it10 it11 : core.slice.iter.Iter U32}
    {s0s : Str} {i20 i30 : Usize} {s10 : Str} {a10 : alloc.sync.Arc Str}
    {a20 a30 : Array U8 32#usize} {p0 : parse.artifact.manifest.Provenance}
    {v0 : alloc.vec.Vec U32} {ir0 : parse.artifact.InstalledRows} {s20 : Str}
    {id : U32} {a4 : Array U8 4#usize} {s4 : Slice U8} {i5 : Usize}
    {res : _root_.Sum (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)
      (flat.writer.Writer W × parse.Input × alloc.vec.Vec U8)}
    (hnext : core.slice.iter.IteratorSliceIter.next it10 = .ok (some id, it11))
    (ha4 : lift (core.num.U32.to_le_bytes id) = .ok a4)
    (hs4 : lift (Array.to_slice a4) = .ok s4)
    (hbuf1 : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf0 s4 = .ok buf1)
    (hi5 : parse.artifact.io.bootstrap.stream_bootstrap_modules.CHUNK = .ok i5)
    (hge : buf1.len ≥ i5)
    (hput : flat.writer.Writer.put wi si out0 flat.BOOTSTRAP (alloc.vec.Vec.deref buf1) = .ok (.Ok (), out1))
    (hclr : alloc.vec.Vec.clear alloc.alloc.Global buf1 = .ok buf2)
    (hrec : parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si
      out1 inp0 buf2 m0 a0 it0 m1 inst0 nm0 nl0 dl0 i10 it11
      s0s i20 i30 s10 a10 a20 a30 p0 v0 ir0 s20 = .ok res) :
    parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si
      out0 inp0 buf0 m0 a0 it0 m1 inst0 nm0 nl0 dl0 i10 it10
      s0s i20 i30 s10 a10 a20 a30 p0 v0 ir0 s20 = .ok res := by
  rw [parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0.eq_def]
  simp only [hnext, ha4, hs4, hbuf1, hi5, hge, ↓reduceIte, Std.bind_ok, Std.uncurry]
  rw [hput, Std.bind_ok]
  simp only [Std.uncurry, hclr, Std.bind_ok]
  exact hrec

private theorem stream_direct_some_lt_eq {W : Type}
    {wi : core.io.write.Write W} {si : core.io.seek.Seek W}
    {out0 : flat.writer.Writer W} {inp0 : parse.Input}
    {buf0 buf1 : alloc.vec.Vec U8} {m0 m1 : U32} {a0 : Array U8 32#usize}
    {it0 : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {inst0 : alloc.sync.Arc parse.artifact.Installed} {nm0 : Slice U8} {nl0 dl0 : U32}
    {i10 : parse.artifact.Installed} {it10 it11 : core.slice.iter.Iter U32}
    {s0s : Str} {i20 i30 : Usize} {s10 : Str} {a10 : alloc.sync.Arc Str}
    {a20 a30 : Array U8 32#usize} {p0 : parse.artifact.manifest.Provenance}
    {v0 : alloc.vec.Vec U32} {ir0 : parse.artifact.InstalledRows} {s20 : Str}
    {id : U32} {a4 : Array U8 4#usize} {s4 : Slice U8} {i5 : Usize}
    {res : _root_.Sum (core.result.Result Unit core.io.error.Error × flat.writer.Writer W)
      (flat.writer.Writer W × parse.Input × alloc.vec.Vec U8)}
    (hnext : core.slice.iter.IteratorSliceIter.next it10 = .ok (some id, it11))
    (ha4 : lift (core.num.U32.to_le_bytes id) = .ok a4)
    (hs4 : lift (Array.to_slice a4) = .ok s4)
    (hbuf1 : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf0 s4 = .ok buf1)
    (hi5 : parse.artifact.io.bootstrap.stream_bootstrap_modules.CHUNK = .ok i5)
    (hge : ¬ buf1.len ≥ i5)
    (hrec : parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si
      out0 inp0 buf1 m0 a0 it0 m1 inst0 nm0 nl0 dl0 i10 it11
      s0s i20 i30 s10 a10 a20 a30 p0 v0 ir0 s20 = .ok res) :
    parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0 wi si
      out0 inp0 buf0 m0 a0 it0 m1 inst0 nm0 nl0 dl0 i10 it10
      s0s i20 i30 s10 a10 a20 a30 p0 v0 ir0 s20 = .ok res := by
  rw [parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0.eq_def]
  simp only [hnext, ha4, hs4, hbuf1, hi5, hge, ↓reduceIte, Std.bind_ok, Std.uncurry]
  exact hrec

private theorem stream_direct_none_step {own : Option InputId}
    {I : Type} {In Out : I → Type} {T : Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    {out0 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp0 : parse.Input} {buf0 : alloc.vec.Vec U8}
    {inst0 : alloc.sync.Arc parse.artifact.Installed}
    {σ0 σ_e : ReplyState} {sk0 : Sink} {q0 q1 : Cursor pureSignature}
    {s3 : _root_.Sum (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (_root_.Sum T (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × alloc.vec.Vec U8))}
    (hrel0 : SimpleReplies pureClosures own σ0 q0 σ_e)
    (hs0 : σ0.staged = some sk0)
    (hs3Run :
      let body : MBody pureSignature I In Out
          (_root_.Sum (core.result.Result Unit core.io.error.Error ×
              flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
            (_root_.Sum T (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
              parse.Input × alloc.vec.Vec U8))) :=
        (MBody.lift (alloc.vec.Vec.is_empty alloc.alloc.Global buf0)).bind fun b =>
          (if _ : b = true then MBody.lift (Result.ok (Sum.inl (out0, buf0)))
           else (MBody.ofBody (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
             out0 flat.BOOTSTRAP (alloc.vec.Vec.deref buf0))).bind fun a =>
             MBody.lift (let (r, out1) := a; match r with
               | .Ok _ => do
                 let buf1 ← alloc.vec.Vec.clear alloc.alloc.Global buf0
                 Result.ok (Sum.inl (out1, buf1))
               | .Err _ => Result.ok (Sum.inr (r, out1)))).bind fun s4 =>
          Sum.casesOn s4
            (fun val =>
              (MBody.lift (lift inst0.deref)).bind fun i4 =>
              (MBody.lift (storage.packed.MappedArtifactRows.encoded_tables i4.rows)).bind fun s5 =>
              (MBody.ofBody (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
                val.1 flat.BOOTSTRAP s5)).bind fun a =>
              MBody.lift (let (r, out2) := a; match r with
                | .Ok _ => Result.ok (Sum.inr (Sum.inr (out2, inp0, val.2)))
                | .Err _ => Result.ok (Sum.inl (r, out2))))
            (fun val => MBody.lift (Result.ok (Sum.inl val)))
      body.evalWith cc body.entry q0 = .ok (s3, q1)) :
    ∃ σ1, SimpleReplies pureClosures own σ1 q1 σ_e ∧
      (∀ p', s3 = .inl p' → p'.1 ≠ .Ok ()) ∧
      (∀ t : T, s3 = .inr (.inl t) → False) ∧
      ∀ out2 inp2 buf2, s3 = .inr (.inr (out2, inp2, buf2)) →
        inp2 = inp0 ∧ ∃ sk1, σ1.staged = some sk1 ∧ sk0.pos ≤ sk1.pos ∧
          ∃ b i4 s5 out1,
            alloc.vec.Vec.is_empty alloc.alloc.Global buf0 = .ok b ∧
            lift (alloc.sync.Arc.deref inst0) = .ok i4 ∧
            storage.packed.MappedArtifactRows.encoded_tables i4.rows = .ok s5 ∧
            ∀ _hcap : sk1.pos ≤ U64.max,
              ((b = true ∧ out1 = writerOfSink out0 sk0 ∧ buf2 = buf0) ∨
               (b = false ∧
                 flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                   (writerOfSink out0 sk0) flat.BOOTSTRAP (alloc.vec.Vec.deref buf0) = .ok (.Ok (), out1) ∧
                 alloc.vec.Vec.clear alloc.alloc.Global buf0 = .ok buf2)) ∧
              flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                out1 flat.BOOTSTRAP s5 = .ok (.Ok (), writerOfSink out2 sk1) := by
  dsimp only at hs3Run
  obtain ⟨b, hb, hs3Run⟩ := bind_lift_ok hs3Run
  obtain ⟨s4, q1a, hs4Run, hs3Run⟩ := MBody.evalWith_bind_ok hs3Run
  obtain ⟨σ1a, hrel1a, hs4Err, hs4Ok⟩ := stream_direct_flush_buf_sim hrel0 hs0 hs4Run
  cases s4 with
  | inr p1 =>
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs3Run
    rw [← hq] at hrel1a
    cases Result.ok_injective hfin
    exact ⟨σ1a, hrel1a, (fun p' hp' => by cases Sum.inl.inj hp'; exact hs4Err p1 rfl),
      (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | inl ob1 =>
    rcases ob1 with ⟨out1, buf1⟩
    obtain ⟨sk1a, hsk1a, hmono1a, hs4Buf⟩ := hs4Ok out1 buf1 rfl
    obtain ⟨i4, hi4, hs3Run⟩ := bind_lift_ok hs3Run
    obtain ⟨s5, hs5, hs3Run⟩ := bind_lift_ok hs3Run
    obtain ⟨⟨r2, out2⟩, q1c, hput2, hs3Run⟩ := bind_body_ok hs3Run
    obtain ⟨σ1c, hrel1c, hput2Sim⟩ := writer_put_sim hrel1a hsk1a hput2
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs3Run
    rw [← hq] at hrel1c
    cases r2 with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ1c, hrel1c, (fun p' hp' hc => by cases Sum.inl.inj hp'; cases hc),
        (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    | Ok _ =>
      cases Result.ok_injective hfin
      obtain ⟨sk1c, hsk1c, hmono1c, hput2Buf⟩ := hput2Sim out2 rfl
      refine ⟨σ1c, hrel1c, (fun _ h => by cases h), (fun _ h => by cases h), fun out2' inp2' buf2' heq => ?_⟩
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj heq))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      refine ⟨rfl, sk1c, hsk1c, Nat.le_trans hmono1a hmono1c, b, i4, s5, writerOfSink out1 sk1a, hb, hi4, hs5, fun hcap => ?_⟩
      refine ⟨?_, hput2Buf hcap⟩
      rcases hs4Buf (Nat.le_trans hmono1c hcap) with ⟨hbt, ho, hb', hs⟩ | ⟨hbf, hput1, hclr⟩
      · exact .inl ⟨hbt, by rw [ho, hs], hb'⟩
      · exact .inr ⟨hbf, hput1, hclr⟩

private abbrev StreamDirectState :=
  flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × parse.Input ×
    alloc.vec.Vec U8 × U32 × Array U8 32#usize ×
    core.slice.iter.Iter (U32 × Array U8 32#usize) × U32 ×
    alloc.sync.Arc parse.artifact.Installed × Slice U8 × U32 × U32 ×
    parse.artifact.Installed × core.slice.iter.Iter U32 × Str × Usize × Usize × Str ×
    alloc.sync.Arc Str × Array U8 32#usize × Array U8 32#usize ×
    parse.artifact.manifest.Provenance × alloc.vec.Vec U32 × parse.artifact.InstalledRows × Str

private theorem stream_direct_some_step {own : Option InputId}
    {I : Type} {In Out : I → Type} {U : Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)}
    {out0 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp0 : parse.Input} {buf0 : alloc.vec.Vec U8} {m0 m1 : U32} {a0 : Array U8 32#usize}
    {it0 : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {inst0 : alloc.sync.Arc parse.artifact.Installed} {nm0 : Slice U8} {nl0 dl0 : U32}
    {i10 : parse.artifact.Installed} {it10 it11 : core.slice.iter.Iter U32}
    {s0s : Str} {i20 i30 : Usize} {s10 : Str} {a10 : alloc.sync.Arc Str}
    {a20 a30 : Array U8 32#usize} {p0 : parse.artifact.manifest.Provenance}
    {v0 : alloc.vec.Vec U32} {ir0 : parse.artifact.InstalledRows} {s20 : Str}
    {id : U32}
    {σ0 σ_e : ReplyState} {sk0 : Sink} {q0 q1 : Cursor pureSignature}
    {s3 : _root_.Sum (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (_root_.Sum StreamDirectState U)}
    (hnext : core.slice.iter.IteratorSliceIter.next it10 = .ok (some id, it11))
    (hrel0 : SimpleReplies pureClosures own σ0 q0 σ_e)
    (hs0 : σ0.staged = some sk0)
    (hs3Run :
      let body : MBody pureSignature I In Out
          (_root_.Sum (core.result.Result Unit core.io.error.Error ×
              flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
            (_root_.Sum StreamDirectState U)) :=
        (MBody.lift (lift (core.num.U32.to_le_bytes id))).bind fun a4 =>
        (MBody.lift (lift a4.to_slice)).bind fun s4 =>
        (MBody.lift (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf0 s4)).bind fun buf1 =>
        (MBody.lift parse.artifact.io.bootstrap.stream_bootstrap_modules.CHUNK).bind fun i5 =>
        if _ : buf1.len ≥ i5 then
          (MBody.ofBody (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
            out0 flat.BOOTSTRAP buf1.deref)).bind fun a_1 =>
          MBody.lift (let (r, out1) := a_1; match r with
            | .Ok _ => do
              let buf2 ← alloc.vec.Vec.clear alloc.alloc.Global buf1
              Result.ok (Sum.inr (Sum.inl (out1, inp0, buf2, m0, a0, it0, m1, inst0, nm0, nl0, dl0, i10, it11,
                s0s, i20, i30, s10, a10, a20, a30, p0, v0, ir0, s20)))
            | .Err _ => Result.ok (Sum.inl (r, out1)))
        else
          MBody.lift (Result.ok (Sum.inr (Sum.inl (out0, inp0, buf1, m0, a0, it0, m1, inst0, nm0, nl0, dl0, i10, it11,
            s0s, i20, i30, s10, a10, a20, a30, p0, v0, ir0, s20))))
      body.evalWith cc body.entry q0 = .ok (s3, q1)) :
    ∃ σ1, SimpleReplies pureClosures own σ1 q1 σ_e ∧
      (∀ p', s3 = .inl p' → p'.1 ≠ .Ok ()) ∧
      (∀ u : U, s3 = .inr (.inr u) → False) ∧
      ∀ st', s3 = .inr (.inl st') →
        ∃ sk1, σ1.staged = some sk1 ∧ sk0.pos ≤ sk1.pos ∧
          ∀ {res} (_hcap : sk1.pos ≤ U64.max),
            parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink st'.1 sk1) st'.2.1 st'.2.2.1 st'.2.2.2.1 st'.2.2.2.2.1
              st'.2.2.2.2.2.1 st'.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 =
              .ok res →
            parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink out0 sk0) inp0 buf0 m0 a0 it0 m1 inst0 nm0 nl0 dl0 i10 it10
              s0s i20 i30 s10 a10 a20 a30 p0 v0 ir0 s20 = .ok res := by
  dsimp only at hs3Run
  obtain ⟨a4, ha4, hs3Run⟩ := bind_lift_ok hs3Run
  obtain ⟨s4, hs4, hs3Run⟩ := bind_lift_ok hs3Run
  obtain ⟨buf1, hbuf1, hs3Run⟩ := bind_lift_ok hs3Run
  obtain ⟨i5, hi5, hs3Run⟩ := bind_lift_ok hs3Run
  by_cases hge : buf1.len ≥ i5
  · rw [evalWith_dite_pos hge] at hs3Run
    obtain ⟨⟨r, out1⟩, q1b, hput, hs3Run⟩ := bind_body_ok hs3Run
    obtain ⟨σ1b, hrel1b, hputSim⟩ := writer_put_sim hrel0 hs0 hput
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs3Run
    rw [← hq] at hrel1b
    cases r with
    | Err e =>
      cases Result.ok_injective hfin
      exact ⟨σ1b, hrel1b, (fun p' hp' hc => by cases Sum.inl.inj hp'; cases hc),
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | Ok _ =>
      obtain ⟨buf2, hclr, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      obtain ⟨sk1b, hsk1b, hmono1b, hputBuf⟩ := hputSim out1 rfl
      refine ⟨σ1b, hrel1b, (fun _ h => by cases h), (fun _ h => by cases h), fun st' hst' => ?_⟩
      cases Sum.inl.inj (Sum.inr.inj hst')
      refine ⟨sk1b, hsk1b, hmono1b, fun hcap hrec => ?_⟩
      dsimp only at hrec
      exact stream_direct_some_ge_eq hnext ha4 hs4 hbuf1 hi5 hge (hputBuf hcap) hclr hrec
  · rw [evalWith_dite_neg hge] at hs3Run
    obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hs3Run
    rw [← hq] at hrel0
    cases Result.ok_injective hfin
    refine ⟨σ0, hrel0, (fun _ h => by cases h), (fun _ h => by cases h), fun st' hst' => ?_⟩
    cases Sum.inl.inj (Sum.inr.inj hst')
    refine ⟨sk0, hs0, le_rfl, fun _ hrec => ?_⟩
    dsimp only at hrec
    exact stream_direct_some_lt_eq hnext ha4 hs4 hbuf1 hi5 hge hrec

private theorem stream_bootstrap_modules_loop0_loop0_sim {own : Option InputId}
    {out : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {buf : alloc.vec.Vec U8}
    {module : U32} {a : Array U8 32#usize}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)} {module1 : U32}
    {installed : alloc.sync.Arc parse.artifact.Installed}
    {nm : Slice U8} {name_len direct_len : U32} {i1 : parse.artifact.Installed}
    {iter1 : core.slice.iter.Iter U32} {s : Str} {i2 i3 : Usize} {s1 : Str}
    {a1 : alloc.sync.Arc Str} {a2 a3 : Array U8 32#usize}
    {p : parse.artifact.manifest.Provenance} {v : alloc.vec.Vec U32}
    {ir : parse.artifact.InstalledRows} {s2 : Str}
    {σ σ_end : ReplyState} {sk : Sink} {q rest : Cursor pureSignature}
    {res : _root_.Sum (core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × alloc.vec.Vec U8)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some sk)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0.i1220068017.LeapRefinement.Host.Twin.Bodies.L006_4
      out inp buf module a iter module1 installed nm name_len direct_len i1 iter1 s i2 i3 s1 a1 a2 a3 p v ir s2).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0.i1220068017.LeapRefinement.Host.Twin.Bodies.L006_4
      out inp buf module a iter module1 installed nm name_len direct_len i1 iter1 s i2 i3 s1 a1 a2 a3 p v ir s2).entry q =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (∀ p', res = .inl p' → p'.1 ≠ .Ok ()) ∧
      ∀ w' inp' buf', res = .inr (w', inp', buf') →
        ∃ sk', σ'.staged = some sk' ∧ sk.pos ≤ sk'.pos ∧
          ∀ _hcap : sk'.pos ≤ U64.max,
            parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink out sk) inp buf module a iter module1 installed nm name_len direct_len
              i1 iter1 s i2 i3 s1 a1 a2 a3 p v ir s2 =
              .ok (.inr (writerOfSink w' sk', inp', buf')) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0.i1220068017.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) × parse.Input ×
        alloc.vec.Vec U8 × U32 × Array U8 32#usize ×
        core.slice.iter.Iter (U32 × Array U8 32#usize) × U32 ×
        alloc.sync.Arc parse.artifact.Installed × Slice U8 × U32 × U32 ×
        parse.artifact.Installed × core.slice.iter.Iter U32 × Str × Usize × Usize × Str ×
        alloc.sync.Arc Str × Array U8 32#usize × Array U8 32#usize ×
        parse.artifact.manifest.Provenance × alloc.vec.Vec U32 × parse.artifact.InstalledRows × Str) →
      Cursor pureSignature →
      _root_.Sum (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
        (flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
          parse.Input × alloc.vec.Vec U8) →
      Cursor pureSignature → Prop :=
    fun _ st q0 res0 rest0 =>
      ∀ σ0 σ_e sk0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some sk0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          (∀ p', res0 = .inl p' → p'.1 ≠ .Ok ()) ∧
          ∀ w' inp' buf', res0 = .inr (w', inp', buf') →
            ∃ sk', σ'.staged = some sk' ∧ sk0.pos ≤ sk'.pos ∧
              ∀ _hcap : sk'.pos ≤ U64.max,
                parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0_loop0
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  (writerOfSink st.1 sk0) st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1
                  st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 =
                  .ok (.inr (writerOfSink w' sk', inp', buf'))
  exact Body.mutual_spec (spec := P) _
    (fun i st calls oracle q0 res0 rest0 hrun0 σ0 σ_e sk0 hrel0 hs0 => by
      cases i
      rcases st with ⟨out0, inp0, buf0, m0, a0, it0, m1, inst0, nm0, nl0, dl0, i10, it10,
        s0s, i20, i30, s10, a10, a20, a30, p0, v0, ir0, s20⟩
      obtain ⟨⟨o, it11⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      clear hrun0
      obtain ⟨s3, q1, hs3Run, hrun2⟩ := MBody.evalWith_bind_ok hrun1
      clear hrun1
      cases o with
      | none =>
        obtain ⟨σ1, hrel1, hs3Err, hs3Mid, hs3Done⟩ := stream_direct_none_step hrel0 hs0 hs3Run
        clear hs3Run
        cases s3 with
        | inl p1 =>
          obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hrun2
          clear hrun2
          rw [← hq2] at hrel1
          have hresEq := Result.ok_injective hfin2
          clear hfin2
          exact ⟨σ1, hrel1,
            (fun p' hp' => by rw [← hresEq] at hp'; cases Sum.inl.inj hp'; exact hs3Err p1 rfl),
            (fun _ _ _ h => by rw [← hresEq] at h; cases h)⟩
        | inr s4 =>
          cases s4 with
          | inl t => exact (hs3Mid t rfl).elim
          | inr t =>
            rcases t with ⟨out2, inp2, buf2⟩
            obtain ⟨hinp2, sk1, hsk1, hmono1, b, i4, s5, out1, hb, hi4, hs5, hbufs⟩ := hs3Done out2 inp2 buf2 rfl
            obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hrun2
            clear hrun2
            rw [← hq2] at hrel1
            have hresEq := Result.ok_injective hfin2
            clear hfin2
            refine ⟨σ1, hrel1, (fun _ h => by rw [← hresEq] at h; cases h), fun w' inp' buf' heq => ?_⟩
            rw [← hresEq] at heq
            rcases Prod.mk.inj (Sum.inr.inj heq) with ⟨hw', h2⟩
            rcases Prod.mk.inj h2 with ⟨hinp', hbuf'⟩
            refine ⟨sk1, hsk1, hmono1, fun hcap => ?_⟩
            rw [← hw', ← hinp', ← hbuf', hinp2]
            obtain ⟨hs4', hput2'⟩ := hbufs hcap
            exact stream_direct_none_eq hnext hb hs4' hi4 hs5 hput2'
      | some id =>
        obtain ⟨σ1, hrel1, hs3Err, hs3Done, hs3Next⟩ := stream_direct_some_step hnext hrel0 hs0 hs3Run
        clear hs3Run
        cases s3 with
        | inl p1 =>
          obtain ⟨hfin2, hq2⟩ := MBody.evalWith_lift_ok hrun2
          clear hrun2
          rw [← hq2] at hrel1
          have hresEq := Result.ok_injective hfin2
          clear hfin2
          exact ⟨σ1, hrel1,
            (fun p' hp' => by rw [← hresEq] at hp'; cases Sum.inl.inj hp'; exact hs3Err p1 rfl),
            (fun _ _ _ h => by rw [← hresEq] at h; cases h)⟩
        | inr s4 =>
          cases s4 with
          | inr u => exact (hs3Done u rfl).elim
          | inl st' =>
            obtain ⟨sk1, hsk1, hmono1, hstep⟩ := hs3Next st' rfl
            have hcall := MBody.evalWith_call_ok hrun2
            clear hrun2
            obtain ⟨σ', hrel', hne, hrec⟩ := oracle () _ q1 res0 rest0 hcall σ1 σ_e sk1 hrel1 hsk1
            refine ⟨σ', hrel', hne, fun w' inp' buf' heq => ?_⟩
            obtain ⟨sk', hsk', hmono2, hrecBuf⟩ := hrec w' inp' buf' heq
            refine ⟨sk', hsk', Nat.le_trans hmono1 hmono2, fun hcap => ?_⟩
            dsimp only at hrecBuf
            exact hstep (Nat.le_trans hmono2 hcap) (hrecBuf hcap))
    () (out, inp, buf, module, a, iter, module1, installed, nm, name_len, direct_len,
      i1, iter1, s, i2, i3, s1, a1, a2, a3, p, v, ir, s2) q res rest hrun σ σ_end sk hrel hs

private theorem stream_bootstrap_modules_loop0_sim {own : Option InputId}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {out : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {buf : alloc.vec.Vec U8}
    {σ σ_end : ReplyState} {sk : Sink} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some sk)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0.i2164871905.LeapRefinement.Host.Twin.Bodies.L006_4
      iter out inp buf).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0.i2164871905.LeapRefinement.Host.Twin.Bodies.L006_4
      iter out inp buf).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ sk', σ'.staged = some sk' ∧ sk.pos ≤ sk'.pos ∧
          ∀ _hcap : sk'.pos ≤ U64.max,
            parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              iter (writerOfSink out sk) inp buf =
              .ok (.Ok (), writerOfSink w' sk') := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0.i2164871905.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  let P : Unit →
      (core.slice.iter.Iter (U32 × Array U8 32#usize) ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File) ×
        parse.Input × alloc.vec.Vec U8) →
      Cursor pureSignature →
      (core.result.Result Unit core.io.error.Error ×
        flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)) →
      Cursor pureSignature → Prop :=
    fun _ st q0 res0 rest0 =>
      ∀ σ0 σ_e sk0, SimpleReplies pureClosures own σ0 q0 σ_e → σ0.staged = some sk0 →
        ∃ σ', SimpleReplies pureClosures own σ' rest0 σ_e ∧
          ∀ w', res0 = (.Ok (), w') →
            ∃ sk', σ'.staged = some sk' ∧ sk0.pos ≤ sk'.pos ∧
              ∀ _hcap : sk'.pos ≤ U64.max,
                parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0
                  (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                  st.1 (writerOfSink st.2.1 sk0) st.2.2.1 st.2.2.2 =
                  .ok (.Ok (), writerOfSink w' sk')
  exact Body.mutual_spec (spec := P) _
    (fun i st calls oracle q0 res0 rest0 hrun0 σ0 σ_e sk0 hrel0 hs0 => by
      cases i
      rcases st with ⟨it0, out0, inp0, buf0⟩
      obtain ⟨⟨o, it1⟩, hnext, hrun1⟩ := bind_lift_ok hrun0
      cases o with
      | none =>
        obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
        rw [← hq] at hrel0
        cases Result.ok_injective hfin
        refine ⟨σ0, hrel0, fun w' hw' => ?_⟩
        obtain ⟨-, rfl⟩ := Prod.mk.inj hw'
        refine ⟨sk0, hs0, le_rfl, fun _ => ?_⟩
        rw [parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0.eq_def]
        simp only [hnext, Std.bind_ok, Std.uncurry]
      | some p =>
        rcases p with ⟨modId, hash⟩
        obtain ⟨installed, q1, hmap, hrun1⟩ := bind_body_ok hrun1
        have hmapSrc := storage.Map.index_L000_5_PairU32ArcInstalled_src
          (SimpleReplies.allLegal hrel0) hmap
        have hrel1 := simpleReplies_after_stateless (by reads_within) hrel0 hmap
        obtain ⟨i0, hi0, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s0, hs0s, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨nm, hnm, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨rNm, hrNm, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨nameLen, hnameLen, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨a1, ha1, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨s1, hs1s, hrun1⟩ := bind_lift_ok hrun1
        obtain ⟨⟨r1, out1⟩, q2, hput1, hrun1⟩ := bind_body_ok hrun1
        obtain ⟨σ2, hrel2, hput1Sim⟩ := writer_put_sim hrel1 hs0 hput1
        cases r1 with
        | Err e =>
          obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
          rw [← hq] at hrel2
          cases Result.ok_injective hfin
          exact ⟨σ2, hrel2, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨sk2, hsk2, hmono2, hput1Buf⟩ := hput1Sim out1 rfl
          obtain ⟨⟨r2, out2⟩, q3, hput2, hrun1⟩ := bind_body_ok hrun1
          obtain ⟨σ3, hrel3, hput2Sim⟩ := writer_put_sim hrel2 hsk2 hput2
          cases r2 with
          | Err e =>
            obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
            rw [← hq] at hrel3
            cases Result.ok_injective hfin
            exact ⟨σ3, hrel3, fun _ h => by cases h⟩
          | Ok _ =>
            obtain ⟨sk3, hsk3, hmono3, hput2Buf⟩ := hput2Sim out2 rfl
            obtain ⟨i2, hi2, hrun1⟩ := bind_lift_ok hrun1
            cases Result.ok_injective (hi0.symm.trans hi2)
            obtain ⟨r3, hr3, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨directLen, hdirectLen, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨a2, ha2, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨s2, hs2s, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨buf1, hbuf1, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨i4, hi4, hrun1⟩ := bind_lift_ok hrun1
            cases Result.ok_injective (hi0.symm.trans hi4)
            obtain ⟨iter2, hiter2, hrun1⟩ := bind_lift_ok hrun1
            obtain ⟨s3, q4, hinner, hrun1⟩ := bind_body_ok hrun1
            obtain ⟨σ4, hrel4, hinnerNe, hinnerSim⟩ := stream_bootstrap_modules_loop0_loop0_sim hrel3 hsk3 hinner
            cases s3 with
            | inl p1 =>
              obtain ⟨hfin, hq⟩ := MBody.evalWith_lift_ok hrun1
              rw [← hq] at hrel4
              cases Result.ok_injective hfin
              exact ⟨σ4, hrel4, fun w' hw' => absurd (congrArg Prod.fst hw') (hinnerNe res0 rfl)⟩
            | inr t =>
              rcases t with ⟨w3, inp3, buf3⟩
              obtain ⟨sk4, hsk4, hmono4, hinnerBuf⟩ := hinnerSim w3 inp3 buf3 rfl
              have hcall := MBody.evalWith_call_ok hrun1
              obtain ⟨σ', hrel', hrec⟩ := oracle () (it1, w3, inp3, buf3) q4 res0 rest0 hcall σ4 σ_e sk4 hrel4 hsk4
              refine ⟨σ', hrel', fun w' hw' => ?_⟩
              obtain ⟨sk', hsk', hmono5, hrecBuf⟩ := hrec w' hw'
              have hmono25 := Nat.le_trans hmono2 (Nat.le_trans hmono3 (Nat.le_trans hmono4 hmono5))
              refine ⟨sk', hsk', hmono25, fun hcap => ?_⟩
              have hcap4 := Nat.le_trans hmono5 hcap
              have hcap3 := Nat.le_trans hmono4 hcap4
              have hcap2 := Nat.le_trans hmono3 hcap3
              rw [parse.artifact.io.bootstrap.stream_bootstrap_modules_loop0.eq_def]
              simp only [hnext, hmapSrc, hi0, hs0s, hnm, hrNm, hnameLen, ha1, hs1s,
                hput1Buf hcap2, hput2Buf hcap3, hr3, hdirectLen, ha2, hs2s, hbuf1,
                hiter2, hinnerBuf hcap4, Std.bind_ok, Std.uncurry]
              dsimp only at hrecBuf
              exact hrecBuf hcap)
    () (iter, out, inp, buf) q res rest hrun σ σ_end sk hrel hs

private theorem stream_bootstrap_modules_sim {own : Option InputId}
    {out : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {inp : parse.Input} {sections : Slice (U32 × Array U8 32#usize)}
    {σ σ_end : ReplyState} {sk : Sink} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit core.io.error.Error ×
      flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some sk)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules.i2127379957.LeapRefinement.Host.Twin.Bodies.L006_4
      out inp sections).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules.i2127379957.LeapRefinement.Host.Twin.Bodies.L006_4
      out inp sections).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ w', res = (.Ok (), w') →
        ∃ sk', σ'.staged = some sk' ∧ sk.pos ≤ sk'.pos ∧
          ∀ _hcap : sk'.pos ≤ U64.max,
            parse.artifact.io.bootstrap.stream_bootstrap_modules
              (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
              (writerOfSink out sk) inp sections =
              .ok (.Ok (), writerOfSink w' sk') := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules.i2127379957.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨iter, hiter, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨σ', hrel', hloopSim⟩ := stream_bootstrap_modules_loop0_sim hrel hs hrun
  refine ⟨σ', hrel', fun w' hw' => ?_⟩
  obtain ⟨sk', hsk', hmono, hloopBuf⟩ := hloopSim w' hw'
  refine ⟨sk', hsk', hmono, fun hcap => ?_⟩
  unfold parse.artifact.io.bootstrap.stream_bootstrap_modules
  rw [hiter, Std.bind_ok]
  exact hloopBuf hcap

private noncomputable abbrev encodeTailBody
    (inp : parse.Input)
    (w14 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File))
    (lvHashes nmHashes dispHashes : alloc.vec.Vec U32)
    (declIdx fn fb : alloc.vec.Vec U32)
    (bootstrap : Slice U8) (sections : Slice (U32 × Array U8 32#usize))
    (count : Usize) (source : U64 × U64) :
    Body pureSignature (core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error) :=
  (Body.lift (storage.table (alloc.vec.Vec.deref lvHashes))).bind fun v =>
  (Twin.Body.Kernel.flat.writer.Writer.u64s.i1130280834.LeapRefinement.Host.Twin.Bodies.L006_4
    w14 flat.LEVEL_TABLE (alloc.vec.Vec.deref v)).bind fun a =>
  core.result.Result.casesOn a.1
    (fun _ =>
      (Body.lift (core.mem.drop lvHashes)).bind fun _ =>
      (Body.lift (storage.table (alloc.vec.Vec.deref nmHashes))).bind fun v1 =>
      (Twin.Body.Kernel.flat.writer.Writer.u64s.i1130280834.LeapRefinement.Host.Twin.Bodies.L006_4
        a.2 flat.NAME_TABLE (alloc.vec.Vec.deref v1)).bind fun a1 =>
      core.result.Result.casesOn a1.1
        (fun _ =>
          (Body.lift (core.mem.drop nmHashes)).bind fun _ =>
          (Body.lift (storage.table (alloc.vec.Vec.deref dispHashes))).bind fun v2 =>
          (Twin.Body.Kernel.flat.writer.Writer.u64s.i1130280834.LeapRefinement.Host.Twin.Bodies.L006_4
            a1.2 flat.DISPLAY_TABLE (alloc.vec.Vec.deref v2)).bind fun a2 =>
          core.result.Result.casesOn a2.1
            (fun _ =>
              (Body.lift (core.mem.drop dispHashes)).bind fun _ =>
              (Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4
                a2.2 flat.DECL_INDEX (alloc.vec.Vec.deref declIdx)).bind fun a3 =>
              core.result.Result.casesOn a3.1
                (fun _ =>
                  (Body.lift (core.mem.drop declIdx)).bind fun _ =>
                  (Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4
                    a3.2 flat.FREE_NAMES (alloc.vec.Vec.deref fn)).bind fun a4 =>
                  core.result.Result.casesOn a4.1
                    (fun _ =>
                      (Body.lift (core.mem.drop fn)).bind fun _ =>
                      (Twin.Body.Kernel.flat.writer.Writer.u32s.i861605426.LeapRefinement.Host.Twin.Bodies.L006_4
                        a4.2 flat.FREE_BOUNDS (alloc.vec.Vec.deref fb)).bind fun a5 =>
                      core.result.Result.casesOn a5.1
                        (fun _ =>
                          (Body.lift (core.mem.drop fb)).bind fun _ =>
                          (Twin.Body.Kernel.flat.writer.Writer.put.i3854880547.LeapRefinement.Host.Twin.Bodies.L006_4
                            a5.2 flat.BOOTSTRAP bootstrap).bind fun a6 =>
                          core.result.Result.casesOn a6.1
                            (fun _ =>
                              (Twin.Body.Kernel.parse.artifact.io.bootstrap.stream_bootstrap_modules.i2127379957.LeapRefinement.Host.Twin.Bodies.L006_4
                                a6.2 inp sections).bind fun a7 =>
                              core.result.Result.casesOn a7.1
                                (fun _ =>
                                  Twin.Body.Kernel.flat.writer.Writer.finish.i3707535569.LeapRefinement.Host.Twin.Bodies.L006_4
                                    a7.2 count source)
                                (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
                            (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
                        (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
                    (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
                (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
            (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
        (fun e => Body.lift (Result.ok (core.result.Result.Err e))))
    (fun e => Body.lift (Result.ok (core.result.Result.Err e)))

private theorem encode_tail_step {own : Option InputId}
    {inp : parse.Input}
    {w14 : flat.writer.Writer (alloc.io.buffered.bufwriter.BufWriter std.fs.File)}
    {lvHashes nmHashes dispHashes : alloc.vec.Vec U32}
    {declIdx fn fb : alloc.vec.Vec U32}
    {bootstrap : Slice U8} {sections : Slice (U32 × Array U8 32#usize)}
    {count : Usize} {source : U64 × U64}
    {σ15 σ_end : ReplyState} {s15 : Sink} {q15 rest : Cursor pureSignature}
    {res : core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error}
    (hrel15 : SimpleReplies pureClosures own σ15 q15 σ_end)
    (hs15 : σ15.staged = some s15)
    (hrun : (encodeTailBody inp w14 lvHashes nmHashes dispHashes declIdx fn fb bootstrap sections count source).eval
      (encodeTailBody inp w14 lvHashes nmHashes dispHashes declIdx fn fb bootstrap sections count source).entry q15 =
      .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ bw', res = .Ok bw' →
        ∃ s_end, σ'.staged = some s_end ∧ s15.pos ≤ U64.max ∧
          (do
            let v ← storage.table (alloc.vec.Vec.deref lvHashes)
            let (r12, out5) ← flat.writer.Writer.u64s (ByteBuf.writeInst defaultIoErr)
              (ByteBuf.seekInst defaultIoErr) (writerOfSink w14 s15) flat.LEVEL_TABLE (alloc.vec.Vec.deref v)
            match r12 with
            | .Ok _ =>
              core.mem.drop lvHashes
              let v1 ← storage.table (alloc.vec.Vec.deref nmHashes)
              let (r13, out6) ← flat.writer.Writer.u64s (ByteBuf.writeInst defaultIoErr)
                (ByteBuf.seekInst defaultIoErr) out5 flat.NAME_TABLE (alloc.vec.Vec.deref v1)
              match r13 with
              | .Ok _ =>
                core.mem.drop nmHashes
                let v2 ← storage.table (alloc.vec.Vec.deref dispHashes)
                let (r14, out7) ← flat.writer.Writer.u64s (ByteBuf.writeInst defaultIoErr)
                  (ByteBuf.seekInst defaultIoErr) out6 flat.DISPLAY_TABLE (alloc.vec.Vec.deref v2)
                match r14 with
                | .Ok _ =>
                  core.mem.drop dispHashes
                  let (r15, out8) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                    (ByteBuf.seekInst defaultIoErr) out7 flat.DECL_INDEX (alloc.vec.Vec.deref declIdx)
                  match r15 with
                  | .Ok _ =>
                    core.mem.drop declIdx
                    let (r16, out9) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                      (ByteBuf.seekInst defaultIoErr) out8 flat.FREE_NAMES (alloc.vec.Vec.deref fn)
                    match r16 with
                    | .Ok _ =>
                      core.mem.drop fn
                      let (r17, out10) ← flat.writer.Writer.u32s (ByteBuf.writeInst defaultIoErr)
                        (ByteBuf.seekInst defaultIoErr) out9 flat.FREE_BOUNDS (alloc.vec.Vec.deref fb)
                      match r17 with
                      | .Ok _ =>
                        core.mem.drop fb
                        let (r18, out11) ← flat.writer.Writer.put (ByteBuf.writeInst defaultIoErr)
                          (ByteBuf.seekInst defaultIoErr) out10 flat.BOOTSTRAP bootstrap
                        match r18 with
                        | .Ok _ =>
                          let (r19, out12) ← parse.artifact.io.bootstrap.stream_bootstrap_modules
                            (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
                            out11 inp sections
                          match r19 with
                          | .Ok _ =>
                            flat.writer.Writer.finish (ByteBuf.writeInst defaultIoErr)
                              (ByteBuf.seekInst defaultIoErr) out12 count source
                          | .Err e => Result.ok (core.result.Result.Err e)
                        | .Err e => Result.ok (core.result.Result.Err e)
                      | .Err e => Result.ok (core.result.Result.Err e)
                    | .Err e => Result.ok (core.result.Result.Err e)
                  | .Err e => Result.ok (core.result.Result.Err e)
                | .Err e => Result.ok (core.result.Result.Err e)
              | .Err e => Result.ok (core.result.Result.Err e)
            | .Err e => Result.ok (core.result.Result.Err e)) =
          Result.ok (core.result.Result.Ok (byteBufOfSink s_end)) := by
  obtain ⟨vLT, hvLT, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨⟨r12, w15⟩, q16, hwLT, hrun⟩ := body_bind_ok hrun
  obtain ⟨σ16, hrel16, hwLTSim⟩ := writer_u64s_sim hrel15 hs15 hwLT
  cases r12 with
  | Err e =>
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel16; cases Result.ok_injective hfin
    exact ⟨σ16, hrel16, fun _ h => by cases h⟩
  | Ok _ =>
    obtain ⟨s16, hs16, hmono16, hwLTBuf⟩ := hwLTSim w15 rfl
    obtain ⟨_, hdropLv, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨vNT, hvNT, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨⟨r13, w16⟩, q17, hwNT, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ17, hrel17, hwNTSim⟩ := writer_u64s_sim hrel16 hs16 hwNT
    cases r13 with
    | Err e =>
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel17; cases Result.ok_injective hfin
      exact ⟨σ17, hrel17, fun _ h => by cases h⟩
    | Ok _ =>
      obtain ⟨s17, hs17, hmono17, hwNTBuf⟩ := hwNTSim w16 rfl
      obtain ⟨_, hdropNm, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨vDT, hvDT, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨⟨r14, w17⟩, q18, hwDT, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ18, hrel18, hwDTSim⟩ := writer_u64s_sim hrel17 hs17 hwDT
      cases r14 with
      | Err e =>
        obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel18; cases Result.ok_injective hfin
        exact ⟨σ18, hrel18, fun _ h => by cases h⟩
      | Ok _ =>
        obtain ⟨s18, hs18, hmono18, hwDTBuf⟩ := hwDTSim w17 rfl
        obtain ⟨_, hdropDp, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨⟨r15, w18⟩, q19, hwDI, hrun⟩ := body_bind_ok hrun
        obtain ⟨σ19, hrel19, hwDISim⟩ := writer_u32s_sim hrel18 hs18 hwDI
        cases r15 with
        | Err e =>
          obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel19; cases Result.ok_injective hfin
          exact ⟨σ19, hrel19, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨s19, hs19, hmono19, hwDIBuf⟩ := hwDISim w18 rfl
          obtain ⟨_, hdropDI, hrun⟩ := body_bind_lift_ok hrun
          obtain ⟨⟨r16, w19⟩, q20, hwFN, hrun⟩ := body_bind_ok hrun
          obtain ⟨σ20, hrel20, hwFNSim⟩ := writer_u32s_sim hrel19 hs19 hwFN
          cases r16 with
          | Err e =>
            obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel20; cases Result.ok_injective hfin
            exact ⟨σ20, hrel20, fun _ h => by cases h⟩
          | Ok _ =>
            obtain ⟨s20, hs20, hmono20, hwFNBuf⟩ := hwFNSim w19 rfl
            obtain ⟨_, hdropFN, hrun⟩ := body_bind_lift_ok hrun
            obtain ⟨⟨r17, w20⟩, q21, hwFB, hrun⟩ := body_bind_ok hrun
            obtain ⟨σ21, hrel21, hwFBSim⟩ := writer_u32s_sim hrel20 hs20 hwFB
            cases r17 with
            | Err e =>
              obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel21; cases Result.ok_injective hfin
              exact ⟨σ21, hrel21, fun _ h => by cases h⟩
            | Ok _ =>
              obtain ⟨s21, hs21, hmono21, hwFBBuf⟩ := hwFBSim w20 rfl
              obtain ⟨_, hdropFB, hrun⟩ := body_bind_lift_ok hrun
              obtain ⟨⟨r18, w21⟩, q22, hwBoot, hrun⟩ := body_bind_ok hrun
              obtain ⟨σ22, hrel22, hwBootSim⟩ := writer_put_sim hrel21 hs21 hwBoot
              cases r18 with
              | Err e =>
                obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel22; cases Result.ok_injective hfin
                exact ⟨σ22, hrel22, fun _ h => by cases h⟩
              | Ok _ =>
                obtain ⟨s22, hs22, hmono22, hwBootBuf⟩ := hwBootSim w21 rfl
                obtain ⟨⟨r19, w22⟩, q23, hwStream, hrun⟩ := body_bind_ok hrun
                obtain ⟨σ23, hrel23, hwStreamSim⟩ := stream_bootstrap_modules_sim hrel22 hs22 hwStream
                cases r19 with
                | Err e =>
                  obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel23; cases Result.ok_injective hfin
                  exact ⟨σ23, hrel23, fun _ h => by cases h⟩
                | Ok _ =>
                  obtain ⟨s23, hs23, hmono23, hwStreamBuf⟩ := hwStreamSim w22 rfl
                  obtain ⟨σ', hrel', hfinSim⟩ := writer_finish_sim hrel23 hs23 hrun
                  refine ⟨σ', hrel', fun bw' heq => ?_⟩
                  obtain ⟨s_end, hsEnd, hcap23, hfinBuf⟩ := hfinSim bw' heq
                  have hcap22 := Nat.le_trans hmono23 hcap23
                  have hcap21 := Nat.le_trans hmono22 hcap22
                  have hcap20 := Nat.le_trans hmono21 hcap21
                  have hcap19 := Nat.le_trans hmono20 hcap20
                  have hcap18 := Nat.le_trans hmono19 hcap19
                  have hcap17 := Nat.le_trans hmono18 hcap18
                  have hcap16 := Nat.le_trans hmono17 hcap17
                  have hcap15 := Nat.le_trans hmono16 hcap16
                  refine ⟨s_end, hsEnd, hcap15, ?_⟩
                  rw [hvLT, Std.bind_ok, hwLTBuf hcap16, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hdropLv, Std.bind_ok, hvNT, Std.bind_ok, hwNTBuf hcap17, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hdropNm, Std.bind_ok, hvDT, Std.bind_ok, hwDTBuf hcap18, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hdropDp, Std.bind_ok, hwDIBuf hcap19, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hdropDI, Std.bind_ok, hwFNBuf hcap20, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hdropFN, Std.bind_ok, hwFBBuf hcap21, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hdropFB, Std.bind_ok, hwBootBuf hcap22, Std.bind_ok]; dsimp only [Std.uncurry]
                  rw [hwStreamBuf hcap23, Std.bind_ok]; dsimp only [Std.uncurry]
                  exact hfinBuf

private theorem encode_sim {own : Option InputId}
    {inp : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {bootstrap : Slice U8} {sections : Slice (U32 × Array U8 32#usize)} {source : U64 × U64}
    {bw : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    {σ σ_end : ReplyState}
    {q rest : Cursor pureSignature}
    {res : core.result.Result (alloc.io.buffered.bufwriter.BufWriter std.fs.File) core.io.error.Error}
    (hrep : RepM inp k g ctr)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some ⟨[], 0⟩)
    (hrun : (Twin.Body.Kernel.snapshot.encode.encode'.i599124919.LeapRefinement.Host.Twin.Bodies.L006_4
      inp bootstrap sections source bw).eval
      (Twin.Body.Kernel.snapshot.encode.encode'.i599124919.LeapRefinement.Host.Twin.Bodies.L006_4
      inp bootstrap sections source bw).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ bw', res = .Ok bw' →
        ∃ (s_end : Sink) (r : PtrEqReplies),
          σ'.staged = some s_end ∧
          Layered.Check.encodeReply r (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            inp bootstrap sections source ByteBuf.empty = .ok (.Ok (byteBufOfSink s_end)) := by
  have hpWF : ArenaWF inp.t.scope.packed := hrep.packed.terms.phys.store.terms.store.packed
  have hfbWF : ArenaWF inp.t.scope.free_bounds := hrep.packed.terms.phys.store.terms.store.free_bounds
  have hpB : FlatBaseOK PageRecordKind.PackedNode.record inp.t.scope.packed.base := hrep.packed.packedNodesBase
  have heB : FlatBaseOK PageRecordKind.ArrayU322.record inp.t.scope.extra.base := hrep.packed.extraBase
  have hlaB : FlatBaseOK PageRecordKind.U32.record inp.t.scope.level_args.base := hrep.packed.levelArgsBase
  have hwmB : FlatBaseOK PageRecordKind.U64.record inp.t.scope.wide_masks.base := hrep.packed.wideMasksBase
  have hnB : FlatBaseOK PageRecordKind.ArcBigUint.record inp.t.scope.nats.base := hrep.packed.natsBase
  have hstB : FlatBaseOK PageRecordKind.ArcString.record inp.t.scope.strs.base := hrep.packed.strsBase
  have hlB : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base := hrep.packed.levelsBase
  have hnmB : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base := hrep.packed.namesBase
  have hnkB : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base := hrep.packed.nameKeysBase
  have hdB : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.entries :=
    fun fm hfm => (hrep.packed.declsFlat.flatOK fm hfm).1
  rw [Twin.Body.Kernel.snapshot.encode.encode'.i599124919.LeapRefinement.Host.Twin.Bodies.L006_4.eq_body] at hrun
  obtain ⟨r0, q0, hnew, hrun⟩ := body_bind_ok hrun
  obtain ⟨σ0, hrel0, hnewSim⟩ := writer_new_sim hrel hs hnew
  cases r0 with
  | Err e =>
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel0; cases Result.ok_injective hfin
    exact ⟨σ0, hrel0, fun _ h => by cases h⟩
  | Ok w0 =>
    obtain ⟨s0, hs0, hnewBuf⟩ := hnewSim w0 rfl
    obtain ⟨baseImg, q1, hbase, hrun⟩ := body_bind_ok hrun
    obtain ⟨⟨rPtr, hbaseReply⟩, hrel1⟩ := shared_base_image_reply hrel0 hbase
    obtain ⟨pool0, hpool0, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨⟨r1, w1⟩, q2, hpn, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2, hpnSim⟩ := write_packed_nodes_sim hpWF hfbWF hrel1 hs0 hpn
    cases r1 with
    | Err e =>
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2; cases Result.ok_injective hfin
      exact ⟨σ2, hrel2, fun _ h => by cases h⟩
    | Ok p1 =>
      rcases p1 with ⟨fn, fb⟩
      obtain ⟨s2, hs2, hmono2, hpnBuf⟩ := hpnSim fn fb w1 rfl
      obtain ⟨⟨r2, w2⟩, q3, hex, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ3, hrel3, hexSim⟩ := write_extra_sim heB hrel2 hs2 hex
      cases r2 with
      | Err e =>
        obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel3; cases Result.ok_injective hfin
        exact ⟨σ3, hrel3, fun _ h => by cases h⟩
      | Ok _ =>
        obtain ⟨s3, hs3, hmono3, hexBuf⟩ := hexSim w2 rfl
        obtain ⟨⟨r3, w3⟩, q4, hla, hrun⟩ := body_bind_ok hrun
        obtain ⟨σ4, hrel4, hlaSim⟩ := write_level_args_sim hlaB hrel3 hs3 hla
        cases r3 with
        | Err e =>
          obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel4; cases Result.ok_injective hfin
          exact ⟨σ4, hrel4, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨s4, hs4, hmono4, hlaBuf⟩ := hlaSim w3 rfl
          obtain ⟨⟨r4, w4⟩, q5, hwm, hrun⟩ := body_bind_ok hrun
          obtain ⟨σ5, hrel5, hwmSim⟩ := write_wide_masks_sim hwmB hrel4 hs4 hwm
          cases r4 with
          | Err e =>
            obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel5; cases Result.ok_injective hfin
            exact ⟨σ5, hrel5, fun _ h => by cases h⟩
          | Ok _ =>
            obtain ⟨s5, hs5, hmono5, hwmBuf⟩ := hwmSim w4 rfl
            obtain ⟨⟨r5, w5, pl1⟩, q6, hnat, hrun⟩ := body_bind_ok hrun
            obtain ⟨σ6, hrel6, hnatSim⟩ := write_nats_sim hnB hrel5 hs5 hnat
            cases r5 with
            | Err e =>
              obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel6; cases Result.ok_injective hfin
              exact ⟨σ6, hrel6, fun _ h => by cases h⟩
            | Ok _ =>
              obtain ⟨s6, hs6, hmono6, hnatBuf⟩ := hnatSim w5 pl1 rfl
              obtain ⟨⟨r6, w6, pl2⟩, q7, hstr, hrun⟩ := body_bind_ok hrun
              obtain ⟨σ7, hrel7, hstrSim⟩ := write_strs_sim hstB hrel6 hs6 hstr
              cases r6 with
              | Err e =>
                obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel7; cases Result.ok_injective hfin
                exact ⟨σ7, hrel7, fun _ h => by cases h⟩
              | Ok _ =>
                obtain ⟨s7, hs7, hmono7, hstrBuf⟩ := hstrSim w6 pl2 rfl
                obtain ⟨⟨r7, w7⟩, q8, hlv, hrun⟩ := body_bind_ok hrun
                obtain ⟨σ8, hrel8, hlvSim⟩ := write_levels_sim hlB hrel7 hs7 hlv
                cases r7 with
                | Err e =>
                  obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel8; cases Result.ok_injective hfin
                  exact ⟨σ8, hrel8, fun _ h => by cases h⟩
                | Ok lvHashes =>
                  obtain ⟨s8, hs8, hmono8, hlvBuf⟩ := hlvSim lvHashes w7 rfl
                  obtain ⟨nmA, hnmA, hrun⟩ := body_bind_lift_ok hrun
                  obtain ⟨totNames, htotNames, hrun⟩ := body_bind_lift_ok hrun
                  obtain ⟨⟨r8, w8, pl3⟩, q9, hnm, hrun⟩ := body_bind_ok hrun
                  obtain ⟨σ9, hrel9, hnmSim⟩ := write_names_sim hnkB hnmB hrel8 hs8 hnm
                  cases r8 with
                  | Err e =>
                    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel9; cases Result.ok_injective hfin
                    exact ⟨σ9, hrel9, fun _ h => by cases h⟩
                  | Ok p8 =>
                    rcases p8 with ⟨nmHashes, dispHashes⟩
                    obtain ⟨s9, hs9, hmono9, hnmBuf⟩ := hnmSim nmHashes dispHashes w8 pl3 rfl
                    obtain ⟨⟨r9, w9, pl4⟩, q10, hdc, hrun⟩ := body_bind_ok hrun
                    obtain ⟨σ10, hrel10, hdcSim⟩ := write_decls_sim hdB hrel9 hs9 hdc
                    cases r9 with
                    | Err e =>
                      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel10; cases Result.ok_injective hfin
                      exact ⟨σ10, hrel10, fun _ h => by cases h⟩
                    | Ok declIdx =>
                      obtain ⟨s10, hs10, hmono10, hdcBuf⟩ := hdcSim declIdx w9 pl4 rfl
                      -- Base WORDS section copy
                      obtain ⟨sW, q11, hsWRun, hrun⟩ := body_bind_ok hrun
                      obtain ⟨σ11, hrel11, hsWErr, hsWInl⟩ :=
                        encode_base_words_step (baseImg := baseImg) (w9 := w9) (pl4 := pl4) hrel10 hs10 hsWRun
                      cases sW with
                      | inr r10 =>
                        obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel11; cases Result.ok_injective hfin
                        exact ⟨σ11, hrel11, fun bw' heq => absurd heq (hsWErr res rfl bw')⟩
                      | inl tW =>
                        rcases tW with ⟨w10, bi1, pl5⟩
                        obtain ⟨s11, hs11, hmono11, hsWBuf⟩ := hsWInl w10 bi1 pl5 rfl
                        obtain ⟨⟨r10, w11⟩, q12, hwWords, hrun⟩ := body_bind_ok hrun
                        obtain ⟨σ12, hrel12, hwWordsSim⟩ := writer_u32s_sim hrel11 hs11 hwWords
                        cases r10 with
                        | Err e =>
                          obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel12; cases Result.ok_injective hfin
                          exact ⟨σ12, hrel12, fun _ h => by cases h⟩
                        | Ok _ =>
                          obtain ⟨s12, hs12, hmono12, hwWordsBuf⟩ := hwWordsSim w11 rfl
                          -- Base BYTES section copy
                          obtain ⟨sB, q13, hsBRun, hrun⟩ := body_bind_ok hrun
                          obtain ⟨σ13, hrel13, hsBErr, hsBInl⟩ :=
                            encode_base_bytes_step (bi1 := bi1) (w11 := w11) hrel12 hs12 hsBRun
                          cases sB with
                          | inr r11 =>
                            obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel13; cases Result.ok_injective hfin
                            exact ⟨σ13, hrel13, fun bw' heq => absurd heq (hsBErr res rfl bw')⟩
                          | inl tB =>
                            rcases tB with ⟨w12, bi2⟩
                            obtain ⟨s13, hs13, hmono13, hsBBuf⟩ := hsBInl w12 bi2 rfl
                            obtain ⟨⟨r11, w13⟩, q14, hwBytes, hrun⟩ := body_bind_ok hrun
                            obtain ⟨σ14, hrel14, hwBytesSim⟩ := writer_put_sim hrel13 hs13 hwBytes
                            cases r11 with
                            | Err e =>
                              obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel14; cases Result.ok_injective hfin
                              exact ⟨σ14, hrel14, fun _ h => by cases h⟩
                            | Ok _ =>
                              obtain ⟨s14, hs14, hmono14, hwBytesBuf⟩ := hwBytesSim w13 rfl
                              obtain ⟨_, hdrop5, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨stH, hstH, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨nlH, hnlH, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨ncH, hncH, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨nmcH, hnmcH, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨oH, hoH, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨i1H, hi1H, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨o1H, ho1H, hrun⟩ := body_bind_lift_ok hrun
                              obtain ⟨tkH, htkH, hrun⟩ := body_bind_lift_ok hrun
                              -- Hints section (fresh or extending)
                              obtain ⟨sH, q15, hsHRun, hrun⟩ := body_bind_ok hrun
                              obtain ⟨σ15, hrel15, hsHErr, hsHInl⟩ := encode_hints_step
                                (inp := inp) (bi2 := bi2) (w13 := w13) (ncH := ncH) (nmcH := nmcH) (tkH := tkH)
                                hpB heB hlaB hwmB hnB hstB hrel14 hs14 hsHRun
                              cases sH with
                              | inr r12 =>
                                obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel15; cases Result.ok_injective hfin
                                exact ⟨σ15, hrel15, fun bw' heq => absurd heq (hsHErr res rfl bw')⟩
                              | inl w14 =>
                                obtain ⟨s15, hs15, hmono15, hsHBuf⟩ := hsHInl w14 rfl
                                dsimp only at hrun
                                obtain ⟨σ', hrel', htailSim⟩ := encode_tail_step
                                  (inp := inp) (w14 := w14) (lvHashes := lvHashes) (nmHashes := nmHashes)
                                  (dispHashes := dispHashes) (declIdx := declIdx) (fn := fn) (fb := fb)
                                  (bootstrap := bootstrap) (sections := sections) (count := inp.count) (source := source)
                                  hrel15 hs15 hrun
                                refine ⟨σ', hrel', fun bw' heq => ?_⟩
                                obtain ⟨s_end, hsEnd, hcap15, htailBuf⟩ := htailSim bw' heq
                                have hcap14 := Nat.le_trans hmono15 hcap15
                                have hcap13 := Nat.le_trans hmono14 hcap14
                                have hcap12 := Nat.le_trans hmono13 hcap13
                                have hcap11 := Nat.le_trans hmono12 hcap12
                                have hcap10 := Nat.le_trans hmono11 hcap11
                                have hcap9 := Nat.le_trans hmono10 hcap10
                                have hcap8 := Nat.le_trans hmono9 hcap9
                                have hcap7 := Nat.le_trans hmono8 hcap8
                                have hcap6 := Nat.le_trans hmono7 hcap7
                                have hcap5 := Nat.le_trans hmono6 hcap6
                                have hcap4 := Nat.le_trans hmono5 hcap5
                                have hcap3 := Nat.le_trans hmono4 hcap4
                                have hcap2 := Nat.le_trans hmono3 hcap3
                                refine ⟨s_end, rPtr, hsEnd, ?_⟩
                                unfold Layered.Check.encodeReply Layered.Check.encodeBody
                                rw [hnewBuf, Std.bind_ok]; dsimp only
                                rw [hbaseReply, Std.bind_ok]
                                refine Eq.trans (congrArg (fun m => Std.bind m _)
                                  (by cases baseImg <;> exact hpool0 : _ = Result.ok pool0)) ?_
                                rw [Std.bind_ok]
                                rw [hpnBuf hcap2, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hexBuf hcap3, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hlaBuf hcap4, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hwmBuf hcap5, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hnatBuf hcap6, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hstrBuf hcap7, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hlvBuf hcap8, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hnmA, Std.bind_ok, htotNames, Std.bind_ok]
                                rw [hnmBuf hcap9, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hdcBuf hcap10, Std.bind_ok]; dsimp only [Std.uncurry]
                                refine Eq.trans (congrArg (fun m => Std.bind m _)
                                  (by cases baseImg <;> exact hsWBuf hcap11 :
                                    _ = (Result.ok (Sum.inl (writerOfSink w10 s11, bi1, pl5)) :
                                      Result (_root_.Sum
                                        (flat.writer.Writer ByteBuf × Option (alloc.sync.Arc flat.Image) × snapshot.encode.Pools)
                                        (core.result.Result ByteBuf core.io.error.Error))))) ?_
                                rw [Std.bind_ok]; dsimp only
                                rw [hwWordsBuf hcap12, Std.bind_ok]; dsimp only [Std.uncurry]
                                refine Eq.trans (congrArg (fun m => Std.bind m _)
                                  (by cases bi1 <;> exact hsBBuf hcap13 :
                                    _ = (Result.ok (Sum.inl (writerOfSink w12 s13, bi2)) :
                                      Result (_root_.Sum
                                        (flat.writer.Writer ByteBuf × Option (alloc.sync.Arc flat.Image))
                                        (core.result.Result ByteBuf core.io.error.Error))))) ?_
                                rw [Std.bind_ok]; dsimp only
                                rw [hwBytesBuf hcap14, Std.bind_ok]; dsimp only [Std.uncurry]
                                rw [hdrop5, Std.bind_ok, hstH, Std.bind_ok, hnlH, Std.bind_ok,
                                  hncH, Std.bind_ok, hnmcH, Std.bind_ok, hoH, Std.bind_ok,
                                  hi1H, Std.bind_ok, ho1H, Std.bind_ok, htkH, Std.bind_ok]
                                refine Eq.trans (congrArg (fun m => Std.bind m _)
                                  (by cases bi2 <;> exact hsHBuf hcap15 :
                                    _ = (Result.ok (Sum.inl (writerOfSink w14 s15)) :
                                      Result (_root_.Sum (flat.writer.Writer ByteBuf)
                                        (core.result.Result ByteBuf core.io.error.Error))))) ?_
                                rw [Std.bind_ok]; dsimp only
                                exact htailBuf

/-! ### Part D. `Staged.discard`, `write_staged`, `Staged.rename`, and `write_bootstrap` -/

private theorem staged_discard_sim {own : Option InputId}
    {st : snapshot.Staged} {err : core.io.error.Error}
    {σ σ_end : ReplyState} {q rest : Cursor pureSignature} {res : core.io.error.Error}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hrun : (Twin.Body.Kernel.snapshot.Staged.discard st err).eval
      (Twin.Body.Kernel.snapshot.Staged.discard st err).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end := by
  rw [Twin.Body.Kernel.snapshot.Staged.discard.eq_body] at hrun
  obtain ⟨_, _, q1, hq1, hrun⟩ := body_bind_read_ok hrun
  rw [hq1] at hrel
  cases hrel with | cons _ hrel1 =>
  obtain ⟨_, hq⟩ := body_lift_ok hrun
  rw [← hq] at hrel1
  exact ⟨_, hrel1⟩

private theorem write_staged_sim {own : Option InputId}
    {inp : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {dest : std.path.Path} {bootstrap : Slice U8}
    {sections : Slice (U32 × Array U8 32#usize)} {source : U64 × U64}
    {σ σ_end : ReplyState} {q rest : Cursor pureSignature}
    {res : core.result.Result snapshot.Staged core.io.error.Error}
    (hrep : RepM inp k g ctr)
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hrun : (Twin.Body.Kernel.snapshot.write_staged dest inp bootstrap sections source).eval
      (Twin.Body.Kernel.snapshot.write_staged dest inp bootstrap sections source).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      ∀ st, res = .Ok st →
        ∃ (s_end : Sink) (r : PtrEqReplies),
          σ'.staged = some s_end ∧
          Layered.Check.encodeReply r (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
            inp bootstrap sections source ByteBuf.empty = .ok (.Ok (byteBufOfSink s_end)) := by
  rw [Twin.Body.Kernel.snapshot.write_staged.eq_body] at hrun
  obtain ⟨rc, _, q1, hq1, hrun⟩ := body_bind_read_ok hrun
  rw [hq1] at hrel
  cases hrel with | cons hr1 hrel1 =>
  cases rc with
  | Err e =>
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel1; cases Result.ok_injective hfin
    exact ⟨_, hrel1, fun _ h => by cases h⟩
  | Ok created =>
    cases hr1 with | stagedCreateOk =>
    obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨bw, _, q2, hq2, hrun⟩ := body_bind_read_ok hrun
    rw [hq2] at hrel1
    cases hrel1 with | cons hr2 hrel2 =>
    cases hr2 with | bufNew =>
    obtain ⟨re, q3, henc, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ3, hrel3, hencSim⟩ := encode_sim hrep hrel2 rfl henc
    cases re with
    | Err e =>
      obtain ⟨_, q4, hdisc, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ4, hrel4⟩ := staged_discard_sim hrel3 hdisc
      obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel4; cases Result.ok_injective hfin
      exact ⟨σ4, hrel4, fun _ h => by cases h⟩
    | Ok bw1 =>
      obtain ⟨s_end, rPtr, hsEnd, hencEq⟩ := hencSim bw1 rfl
      obtain ⟨ri, _, q4, hq4, hrun⟩ := body_bind_read_ok hrun
      rw [hq4] at hrel3
      cases hrel3 with | cons hr4 hrel4 =>
      cases hr4 with | bufIntoInner hf4 =>
      cases ri with
      | Err e =>
        obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨_, q5, hdisc, hrun⟩ := body_bind_ok hrun
        obtain ⟨σ5, hrel5⟩ := staged_discard_sim hrel4 hdisc
        obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel5; cases Result.ok_injective hfin
        exact ⟨σ5, hrel5, fun _ h => by cases h⟩
      | Ok file1 =>
        obtain ⟨s4a, s4b, hs4a, hstep4, hs4b⟩ := hf4.2.2.2 rfl
        rw [hsEnd] at hs4a; cases Option.some.inj hs4a; cases Option.some.inj hstep4
        obtain ⟨rs, _, q5, hq5, hrun⟩ := body_bind_read_ok hrun
        rw [hq5] at hrel4
        cases hrel4 with | cons hr5 hrel5 =>
        cases hr5 with | fileSyncAll hf5 =>
        cases rs with
        | Err e =>
          obtain ⟨_, q6, hdisc, hrun⟩ := body_bind_ok hrun
          obtain ⟨σ6, hrel6⟩ := staged_discard_sim hrel5 hdisc
          obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel6; cases Result.ok_injective hfin
          exact ⟨σ6, hrel6, fun _ h => by cases h⟩
        | Ok _ =>
          obtain ⟨s5a, s5b, hs5a, hstep5, hs5b⟩ := hf5.2.2.2 rfl
          rw [hs4b] at hs5a; cases Option.some.inj hs5a; cases Option.some.inj hstep5
          obtain ⟨hfin, hq⟩ := body_lift_ok hrun
          rw [← hq] at hrel5; cases Result.ok_injective hfin
          exact ⟨_, hrel5, fun _ _ => ⟨s_end, rPtr, hs5b, hencEq⟩⟩

private theorem staged_rename_sim {own : Option InputId}
    {st : snapshot.Staged} {dest : std.path.Path}
    {σ σ_end : ReplyState} {s_end : Sink}
    {q rest : Cursor pureSignature} {res : core.result.Result Unit core.io.error.Error}
    (hrel : SimpleReplies pureClosures own σ q σ_end)
    (hs : σ.staged = some s_end)
    (hrun : (Twin.Body.Kernel.snapshot.Staged.rename st dest).eval
      (Twin.Body.Kernel.snapshot.Staged.rename st dest).entry q = .ok (res, rest)) :
    ∃ σ', SimpleReplies pureClosures own σ' rest σ_end ∧
      (res = .Ok () → σ'.published = some s_end.bytes) := by
  rw [Twin.Body.Kernel.snapshot.Staged.rename.eq_body] at hrun
  obtain ⟨rr, _, q1, hq1, hrun⟩ := body_bind_read_ok hrun
  rw [hq1] at hrel
  cases hrel with | cons hr1 hrel1 =>
  cases rr with
  | Err e =>
    obtain ⟨_, q2, hdisc, hrun⟩ := body_bind_ok hrun
    obtain ⟨σ2, hrel2⟩ := staged_discard_sim hrel1 hdisc
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun; rw [← hq] at hrel2; cases Result.ok_injective hfin
    exact ⟨σ2, hrel2, fun h => by cases h⟩
  | Ok _ =>
    cases hr1 with | renameOk hs' =>
    rw [hs] at hs'; cases Option.some.inj hs'
    obtain ⟨hfin, hq⟩ := body_lift_ok hrun
    rw [← hq] at hrel1; cases Result.ok_injective hfin
    exact ⟨_, hrel1, fun _ => rfl⟩

/-- On an accepting `snapshot.write_bootstrap` Twin run under `SimpleReplies`, the source
quiescence check and `encode_bootstrap_registry_head` succeed, `σ'.published` holds the exact
`ByteBuf`-encoded snapshot bytes, and `encodeReply r` produces that `ByteBuf` for some
`r : PtrEqReplies`. -/
theorem write_bootstrap_simple_ok {own : Option InputId}
    {inp : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {dest : std.path.Path}
    {secs : Slice (U32 × Array U8 32#usize)} {tc : Array U8 32#usize}
    {σ σ' : ReplyState} {q : Cursor pureSignature}
    (hrep : RepM inp k g ctr)
    (hrel : SimpleReplies pureClosures own σ q σ')
    (hrun : (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry q = .ok (.Ok (), [])) :
    parse.Input.ensure_quiescent inp = .ok (.Ok ()) ∧
    ∃ (reg : alloc.vec.Vec U8) (s_end : Sink) (r : PtrEqReplies),
      parse.artifact.io.bootstrap.encode_bootstrap_registry_head inp secs tc = .ok (.Ok reg) ∧
      σ'.published = some s_end.bytes ∧
      Layered.Check.encodeReply r (ByteBuf.writeInst defaultIoErr) (ByteBuf.seekInst defaultIoErr)
        inp (alloc.vec.Vec.deref reg) secs snapshot.BOOTSTRAP_SOURCE ByteBuf.empty =
        .ok (.Ok (byteBufOfSink s_end)) := by
  rw [Twin.Body.Kernel.snapshot.write_bootstrap.eq_body] at hrun
  obtain ⟨rq, hrq, hrun⟩ := body_bind_lift_ok hrun
  cases rq with
  | Err e =>
    obtain ⟨hfin, _⟩ := body_lift_ok hrun; cases Result.ok_injective hfin
  | Ok _ =>
    obtain ⟨rreg, q1, hregRun, hrun⟩ := body_bind_ok hrun
    have hregSrc := parse.artifact.io.bootstrap.encode_bootstrap_registry_head_src
      (SimpleReplies.allLegal hrel) hregRun
    have hrel1 := simpleReplies_after_stateless (by reads_within) hrel hregRun
    cases rreg with
    | Err e =>
      obtain ⟨hfin, _⟩ := body_lift_ok hrun
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
    | Ok reg =>
      obtain ⟨_, q2, hslock, hrun⟩ := body_bind_ok hrun
      have hrel2 := simpleReplies_after_stateless (by reads_within) hrel1 hslock
      obtain ⟨lk, _, q3, hq3, hrun⟩ := body_bind_read_ok hrun
      rw [hq3] at hrel2
      cases hrel2 with | cons hr3 hrel3 =>
      cases hr3 with | stagingLock =>
      obtain ⟨guard, _, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨rst, q4, hws, hrun⟩ := body_bind_ok hrun
      obtain ⟨σ4, hrel4, hwsSim⟩ := write_staged_sim hrep hrel3 hws
      cases rst with
      | Err e =>
        obtain ⟨_, _, q5, hq5, hrun⟩ := body_bind_read_ok hrun
        rw [hq5] at hrel4
        cases hrel4 with | cons _ hrel5 =>
        obtain ⟨hfin, _⟩ := body_lift_ok hrun; cases Result.ok_injective hfin
      | Ok st =>
        obtain ⟨s_end, rPtr, hsEnd, hencEq⟩ := hwsSim st rfl
        obtain ⟨rren, q5, hren, hrun⟩ := body_bind_ok hrun
        obtain ⟨σ5, hrel5, hrenSim⟩ := staged_rename_sim hrel4 hsEnd hren
        obtain ⟨_, _, q6, hq6, hrun⟩ := body_bind_read_ok hrun
        rw [hq6] at hrel5
        cases hrel5 with | cons hr6 hrel6 =>
        cases hr6 with | stagingUnlock =>
        obtain ⟨hfin, hqEnd⟩ := body_lift_ok hrun
        rw [← hqEnd] at hrel6
        cases hrel6
        have hrrenOk : rren = .Ok () := Result.ok_injective hfin
        exact ⟨hrq, reg, s_end, rPtr, hregSrc, hrenSim hrrenOk, hencEq⟩

private theorem write_bootstrap_ensure_quiescent
    {inp : parse.Input} {dest : std.path.Path}
    {secs : Slice (U32 × Array U8 32#usize)} {tc : Array U8 32#usize}
    {q : Cursor pureSignature}
    (hrun : (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).eval
      (Twin.Body.Kernel.snapshot.write_bootstrap inp dest secs tc).entry q = .ok (.Ok (), [])) :
    parse.Input.ensure_quiescent inp = .ok (.Ok ()) := by
  rw [Twin.Body.Kernel.snapshot.write_bootstrap.eq_body] at hrun
  obtain ⟨rq, hrq, hrun⟩ := body_bind_lift_ok hrun
  cases rq with
  | Err _ =>
    obtain ⟨hfin, _⟩ := body_lift_ok hrun; cases Result.ok_injective hfin
  | Ok _ => exact hrq

private theorem ensure_quiescent_fields {s : parse.Input}
    (call : parse.Input.ensure_quiescent s = .ok (.Ok ())) :
    s.root = false ∧ s.jobs.val = [] ∧ s.transaction = none ∧
      s.clique = none ∧ s.transaction_failed = false := by
  unfold parse.Input.ensure_quiescent at call
  obtain ⟨r, publishing, call⟩ := bind_eq_ok call
  cases r with
  | Err _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | Ok _ =>
    have root : s.root = false := by
      unfold parse.Input.ensure_publishes at publishing
      cases h : s.root <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at publishing
      · rfl
      · obtain ⟨_, _, fail⟩ := bind_eq_ok publishing; cases Result.ok_injective fail
    obtain ⟨empty, hEmpty, call⟩ := bind_eq_ok call
    cases empty with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call
    | true =>
      simp only [↓reduceIte] at call
      have emptyQueue : s.jobs.val = [] := by
        simpa [alloc.vec.Vec.is_empty, alloc.vec.Vec.len] using hEmpty
      cases ht : s.transaction <;> cases hc : s.clique <;> cases hf : s.transaction_failed <;>
        simp only [ht, hc, hf, core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at call
      all_goals first
        | exact ⟨root, emptyQueue, rfl, rfl, rfl⟩
        | (obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call)

private theorem encode_bootstrap_registry_current_none {s : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize}
    {reg : alloc.vec.Vec U8}
    (call : parse.artifact.io.bootstrap.encode_bootstrap_registry_head s sections toolchain = .ok (.Ok reg)) :
    s.views.current = none := by
  unfold parse.artifact.io.bootstrap.encode_bootstrap_registry_head at call
  obtain ⟨b, hlayout, call⟩ := bind_eq_ok call
  cases b with
  | false =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call
  | true =>
    unfold parse.views.bootstrap.Input.bootstrap_layout_writable at hlayout
    have hbase : s.views.base = 0#usize := by
      by_contra no; simp [no] at hlayout
    simp only [hbase, ↓reduceIte] at hlayout
    have hcur : core.option.Option.is_none s.views.current = true := by
      by_contra no
      simp only [no, ite_false, Result.ok.injEq, Bool.false_eq_true] at hlayout
    cases hc : s.views.current with
    | none => rfl
    | some _ => simp [hc, core.option.Option.is_none] at hcur

private theorem digestOfArray_abiDigest_wb (d : Model.Digest) :
    MultiProcess.digestOfArray (MultiProcess.abiDigest d) = d := by
  apply Vector.ext
  intro i hi
  simp only [MultiProcess.digestOfArray, MultiProcess.abiDigest, Array.from_val, List.map_map, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_map, Function.comp_def, MultiProcess.u8OfUInt8, UScalar.ofNatCore_val_eq]
  exact UInt8.ofNat_toNat

/-- Full M6 certification bundle for a returning `.Ok ()` run of `snapshot.write_bootstrap` under
`SimpleReplies`: certifies quiescence (`k.failed = false`, `k.Quiescent`),
`Model.NoUnowned k`, `Model.SectionsMatch k`, `RepM inp k g ctr`, and `WriteBootstrapBytes` whenever
the published bytes match `bytes.map u8OfUInt8`. -/
theorem write_bootstrap_cert_ok {own : Option InputId}
    {inp : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {dest : std.path.Path}
    {secs : List (U32 × Model.Digest)} {hsecs : secs.length ≤ Usize.max}
    {tc : Model.Digest}
    {σ σ' : ReplyState} {q : Cursor pureSignature}
    (hrep : if k.failed then RepMFailed inp k g ctr else RepM inp k g ctr)
    (hinv : Model.KM.Inv k)
    (hrel : SimpleReplies pureClosures own σ q σ')
    (hrun : (Twin.Body.Kernel.snapshot.write_bootstrap inp dest (MultiProcess.abiSections secs hsecs) (MultiProcess.abiDigest tc)).eval
      (Twin.Body.Kernel.snapshot.write_bootstrap inp dest (MultiProcess.abiSections secs hsecs) (MultiProcess.abiDigest tc)).entry q =
      .ok (.Ok (), [])) :
    k.failed = false ∧
    k.Quiescent ∧
    Model.NoUnowned k ∧
    Model.SectionsMatch k (secs.map fun p => (UInt32.ofNat p.1.val, p.2)) tc ∧
    RepM inp k g ctr ∧
    (∀ bytes : List UInt8, σ'.published = some (bytes.map MultiProcess.u8OfUInt8) →
      WriteBootstrapBytes inp secs tc bytes) := by
  have hq := write_bootstrap_ensure_quiescent hrun
  obtain ⟨hroot, hjobs, htx, _, htf⟩ := ensure_quiescent_fields hq
  cases hkf : k.failed with
  | true =>
    have hfail : RepMFailed inp k g ctr := by simpa only [hkf, ↓reduceIte] using hrep
    rw [hfail.failed.1] at htf
    cases htf
  | false =>
    have hlive : RepM inp k g ctr := by simpa only [hkf, Bool.false_eq_true, ↓reduceIte] using hrep
    obtain ⟨_, reg, s_end, rPtr, hregEnc, hpub, henc⟩ := write_bootstrap_simple_ok hlive hrel hrun
    have hcur := encode_bootstrap_registry_current_none hregEnc
    have hgMarks : g.marks = [] := by
      have htxM := hlive.marks.transaction
      rw [htx] at htxM
      cases hs : g.marks with
      | nil => rfl
      | cons _ _ => simp [hs] at htxM
    have hkMarks : k.marks = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa only [hgMarks, List.length_nil] using hlive.marks.model.lenEq.symm
    have hchecked : Model.AllChecked k := by
      intro e mem
      exact hlive.jobs.model.all_checked_of_empty hjobs _ (List.mem_map.mpr ⟨e, mem, rfl⟩)
    have hquiet : k.Quiescent :=
      ⟨hkf, hlive.views.rootEq ▸ hroot, hkMarks, hlive.views.viewMatch.1.mp hcur, hchecked⟩
    obtain ⟨hnoUn, hsecsM⟩ := encode_bootstrap_registry_sim hlive hinv hregEnc
    have hsecsMap : ((MultiProcess.abiSections secs hsecs).val.map fun p =>
        (UInt32.ofNat p.1.val, MultiProcess.digestOfArray p.2)) =
        secs.map fun p => (UInt32.ofNat p.1.val, p.2) := by
      simp only [MultiProcess.abiSections, MultiProcess.abiSlice, Slice.from_val, List.map_map, Function.comp_def,
        digestOfArray_abiDigest_wb]
    rw [hsecsMap, digestOfArray_abiDigest_wb] at hsecsM
    refine ⟨rfl, hquiet, hnoUn, hsecsM, hlive, ?_⟩
    intro bytes hσpub
    have hsBytes : s_end.bytes = bytes.map MultiProcess.u8OfUInt8 := Option.some.inj (hpub.symm.trans hσpub)
    refine ⟨hsecs, reg, reg.property, rPtr, defaultIoErr, byteBufOfSink s_end, hq, hregEnc, ?_, ?_⟩
    · simpa only [alloc.vec.Vec.deref, snapshot.BOOTSTRAP_SOURCE] using henc
    · simp only [byteBufOfSink, hsBytes, bytesOfU8List_map_u8OfUInt8]

end Layered.Stateful.WriteBootstrap
