module

public import LeapRefinement.Host.Concurrent
public import LeapRefinement.Host.FineReplies
public import LeapRefinement.Host.Twin.Bodies.L006_4
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.ReadsWithin

/-! Relied `writeBootstrap` publication bridge:
connects fine `FileState` + `FileEffect` + `EnvFilePreservesStaging` + `STAGING_LOCK`
exclusion to the simple host's `SimpleReplies` (`Sink` / `ReplyOK`) for `write_bootstrap`. -/

@[expose] public section
noncomputable section

namespace Leap.Host.FilePublication

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.Statement Leap.EndStatement

/-! ### 1. `Sink` ↔ `FileState` correspondence -/

/-- Writing `xs` then `ys` to a `Sink` equals writing `xs ++ ys`. -/
theorem Sink.write_append (s : Sink) (xs ys : List U8) :
    (s.write xs).write ys = s.write (xs ++ ys) := by
  cases xs with
  | nil => simp [Sink.write]
  | cons x xs' =>
    cases ys with
    | nil => simp [Sink.write]
    | cons y ys' =>
      simp only [Sink.write, List.cons_append]
      set p := s.pos
      set bs1 := x :: xs'
      set bs2 := y :: ys'
      set pad1 := s.bytes ++ List.replicate (p - s.bytes.length) 0#u8
      have hpad1_len : p ≤ pad1.length := by simp [pad1]; omega
      have htake1_len : (pad1.take p).length = p := by simp [List.length_take]; omega
      set s1bytes := pad1.take p ++ bs1 ++ pad1.drop (p + bs1.length)
      have hs1_len : p + bs1.length ≤ s1bytes.length := by simp [s1bytes, htake1_len]
      have hzero : p + bs1.length - s1bytes.length = 0 := by omega
      simp only [hzero, List.replicate_zero, List.append_nil]
      have htake2 : s1bytes.take (p + bs1.length) = pad1.take p ++ bs1 := by
        simp only [s1bytes, List.take_append_of_le_length (by simp [htake1_len] : p + bs1.length ≤ (pad1.take p ++ bs1).length)]
        exact List.take_of_length_le (by simp [htake1_len])
      have hdrop2 : s1bytes.drop (p + bs1.length + bs2.length) = pad1.drop (p + (bs1.length + bs2.length)) := by
        rw [show s1bytes = (pad1.take p ++ bs1) ++ pad1.drop (p + bs1.length) from rfl]
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp [htake1_len]), List.nil_append]
        simp only [List.length_append, htake1_len, List.drop_drop]
        congr 1; omega
      have hcat : bs1 ++ bs2 = x :: (xs' ++ bs2) := rfl
      have hlen : bs1.length + bs2.length = (x :: (xs' ++ bs2)).length := by
        simp only [bs1, bs2, List.length_cons, List.length_append]; omega
      congr 1
      · rw [htake2, hdrop2, hlen]
        simp only [List.append_assoc, hcat]
      · omega

/-- `Sink.write ⟨content, pos⟩ data` agrees with `FileState.writeAt` for nonempty `data`. -/
theorem Sink.write_eq_writeAt (content : List U8) (pos : Nat) (data : List U8) (hne : data ≠ []) :
    (Sink.mk content pos).write data = ⟨FileState.writeAt content pos data, pos + data.length⟩ := by
  cases data with
  | nil => exact absurd rfl hne
  | cons x xs => rfl

/-- Virtual `Sink` represented by an open non-appending buffer `b → h → iSrc` in `fs`. -/
def BufSink (fs : FileState) (b h iSrc : Nat) (s : Sink) : Prop :=
  ∃ pending fh content,
    fs.buffers b = some (h, pending) ∧
    fs.handles h = some fh ∧
    fh.inode = iSrc ∧
    fh.append = false ∧
    fs.inodes iSrc = some content ∧
    (Sink.mk content fh.pos).write pending = s

/-- `FileState.write` on a non-appending handle advances `⟨content, pos⟩` by `Sink.write`. -/
theorem FileState.write_sink {fs fs' : FileState} {h iSrc : Nat} {fh : FileHandle}
    {content data : List U8}
    (hh : fs.handles h = some fh) (hi : fh.inode = iSrc) (ha : fh.append = false)
    (hc : fs.inodes iSrc = some content) (hw : FileState.write fs fs' h data) :
    ∃ fh' content',
      fs'.handles h = some fh' ∧
      fh'.inode = iSrc ∧
      fh'.append = false ∧
      fs'.inodes iSrc = some content' ∧
      fs'.paths = fs.paths ∧
      fs'.buffers = fs.buffers ∧
      Sink.mk content' fh'.pos = (Sink.mk content fh.pos).write data := by
  obtain ⟨fh0, content0, hh0, hc0, heq⟩ := hw
  rw [hh] at hh0; cases hh0
  rw [hi, hc] at hc0; cases hc0
  by_cases hd : data = []
  · subst hd
    simp only [↓reduceIte] at heq
    subst heq
    exact ⟨fh, content, hh, hi, ha, hc, rfl, rfl, rfl⟩
  · simp only [hd, ↓reduceIte, ha, Bool.false_eq_true] at heq
    subst heq
    refine ⟨{ fh with pos := fh.pos + data.length }, FileState.writeAt content fh.pos data, ?_, hi, ha, ?_, rfl, rfl, ?_⟩
    · simp [ha]
    · simp [hi]
    · exact (Sink.write_eq_writeAt content fh.pos data hd).symm

/-- `FileState.flushPrefix` preserves `BufSink`, `paths`, and the set of live buffer keys. -/
theorem FileState.flushPrefix_bufSink {fs fs' : FileState} {b h iSrc k : Nat} {s : Sink}
    (hbs : BufSink fs b h iSrc s) (hfp : FileState.flushPrefix fs fs' b k) :
    BufSink fs' b h iSrc s ∧ fs'.paths = fs.paths ∧
    (∀ c, c ≠ b → fs'.buffers c = fs.buffers c) := by
  obtain ⟨pending, fh, content, hb, hh, hi, ha, hc, hs⟩ := hbs
  obtain ⟨h0, pending0, mid, hb0, _, hw, rfl⟩ := hfp
  rw [hb] at hb0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb0)
  obtain ⟨fh', content', hh', hi', ha', hc', hpaths, _, hs_mid⟩ :=
    FileState.write_sink hh hi ha hc hw
  refine ⟨⟨pending.drop k, fh', content', by simp, hh', hi', ha', hc', ?_⟩, hpaths, fun c hne => by
    simp [hne]⟩
  rw [hs_mid, Sink.write_append, List.take_append_drop, hs]

/-- `FileState.flushAll` flushes all pending bytes of `b` to `iSrc`, leaving `pending = []`,
`inodes iSrc = some s.bytes`, and `handles h = some ⟨iSrc, s.pos, false⟩`. -/
theorem FileState.flushAll_bufSink {fs fs' : FileState} {b h iSrc : Nat} {s : Sink}
    (hbs : BufSink fs b h iSrc s) (hfa : FileState.flushAll fs fs' b) :
    fs'.buffers b = some (h, []) ∧
    (∃ fh', fs'.handles h = some fh' ∧ fh'.inode = iSrc ∧ fh'.append = false ∧ fh'.pos = s.pos) ∧
    fs'.inodes iSrc = some s.bytes ∧
    fs'.paths = fs.paths ∧
    (∀ c, c ≠ b → fs'.buffers c = fs.buffers c) := by
  obtain ⟨pending, fh, content, hb, hh, hi, ha, hc, hs⟩ := hbs
  obtain ⟨h0, pending0, hb0, ⟨h1, pending1, mid, hb1, _, hw, rfl⟩⟩ := hfa
  rw [hb] at hb0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb0)
  rw [hb] at hb1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb1)
  obtain ⟨fh', content', hh', hi', ha', hc', hpaths, _, hs_mid⟩ :=
    FileState.write_sink hh hi ha hc hw
  rw [List.take_length, hs] at hs_mid
  have hcb : content' = s.bytes := congrArg Sink.bytes hs_mid
  have hpos : fh'.pos = s.pos := congrArg Sink.pos hs_mid
  exact ⟨by simp, ⟨fh', hh', hi', ha', hpos⟩, hcb ▸ hc', hpaths, fun c hne => by simp [hne]⟩

/-- `FileState.seekTo` returning `some n` implies `Sink.seek` returns `some n`. -/
theorem FileState.seekTo_implies_sinkSeek {fh : FileHandle} {s : Sink} {sf : core.io.seek.SeekFrom} {n : Nat}
    (hpos : fh.pos = s.pos) (h : FileState.seekTo fh s.bytes.length sf = some n) :
    s.seek sf = some n := by
  cases sf with
  | Start m => simpa [FileState.seekTo, Sink.seek] using h
  | Current d =>
    simp only [FileState.seekTo, hpos] at h
    split at h
    · rename_i hcond
      cases h
      simp [Sink.seek, hcond.1]
    · cases h
  | End d =>
    simp only [FileState.seekTo] at h
    split at h
    · rename_i hcond
      cases h
      simp [Sink.seek, hcond.1]
    · cases h

/-- `FileEffect` for `.bufNew` establishes `BufSink` at `⟨[], 0⟩`. -/
theorem bufNew_bufSink {fs fs' : FileState} {cap : Usize} {f : std.fs.File}
    {bw : alloc.io.buffered.bufwriter.BufWriter std.fs.File} {iSrc : Nat}
    (hh : fs.handles f.handle = some ⟨iSrc, 0, false⟩)
    (hc : fs.inodes iSrc = some [])
    (heff : FileEffect .bufNew (cap, f) bw fs fs') :
    BufSink fs' bw.buffer f.handle iSrc ⟨[], 0⟩ ∧
    bw.inner = f ∧
    fs'.paths = fs.paths := by
  obtain ⟨rfl, _, rfl⟩ := heff
  exact ⟨⟨[], ⟨iSrc, 0, false⟩, [], by simp, hh, rfl, rfl, hc, rfl⟩, rfl, rfl⟩

/-- `FileEffect` for `.bufWriteAll` returning `.Ok ()` advances `BufSink` by `Sink.write`. -/
theorem bufWriteAll_ok_bufSink {fs fs' : FileState} {b h iSrc : Nat} {s : Sink}
    {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File} {data : Slice U8}
    (hw : w.buffer = b)
    (hbs : BufSink fs b h iSrc s)
    (heff : FileEffect .bufWriteAll (w, data) (.Ok (), w') fs fs') :
    BufSink fs' b h iSrc (s.write data.val) ∧
    fs'.paths = fs.paths := by
  subst hw
  obtain ⟨_, h0, pending0, mid, k, hwb, hmid, hfp⟩ := heff
  obtain ⟨pending, fh, content, hb, hh, hi, ha, hc, hs⟩ := hbs
  rw [hb] at hwb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hwb)
  have hmid_bs : BufSink mid w.buffer h iSrc (s.write data.val) := by
    refine ⟨pending ++ data.val, fh, content, by simp [hmid], by simp [hmid, hh], hi, ha,
      by simp [hmid, hc], ?_⟩
    rw [← Sink.write_append, hs]
  obtain ⟨hbs', hpaths', _⟩ := FileState.flushPrefix_bufSink hmid_bs hfp
  exact ⟨hbs', by rw [hpaths', hmid]⟩

/-- `FileEffect` for `.bufFlush` returning `.Ok ()` preserves `BufSink`. -/
theorem bufFlush_ok_bufSink {fs fs' : FileState} {b h iSrc : Nat} {s : Sink}
    {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File}
    (hw : w.buffer = b)
    (hbs : BufSink fs b h iSrc s)
    (heff : FileEffect .bufFlush w (.Ok (), w') fs fs') :
    BufSink fs' b h iSrc s ∧
    fs'.paths = fs.paths := by
  subst hw
  obtain ⟨_, hfa⟩ := heff
  obtain ⟨hb', ⟨fh', hh', hi', ha', hpos'⟩, hc', hpaths', _⟩ := FileState.flushAll_bufSink hbs hfa
  exact ⟨⟨[], fh', s.bytes, hb', hh', hi', ha', hc', by simp [Sink.write, hpos']⟩, hpaths'⟩

/-- `FileEffect` for `.bufSeek` returning `.Ok pos` updates `BufSink` to `{ s with pos := pos.val }`
and proves `s.seek sf = some pos.val`. -/
theorem bufSeek_ok_bufSink {fs fs' : FileState} {b h iSrc : Nat} {s : Sink}
    {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File} {sf : core.io.seek.SeekFrom} {pos : U64}
    (hw : w.buffer = b)
    (hbs : BufSink fs b h iSrc s)
    (heff : FileEffect .bufSeek (w, sf) (.Ok pos, w') fs fs') :
    s.seek sf = some pos.val ∧
    BufSink fs' b h iSrc { s with pos := pos.val } ∧
    fs'.paths = fs.paths := by
  subst hw
  obtain ⟨_, mid, h0, fh0, content0, hfa, hmb, hmh, hmc, hseek, rfl⟩ := heff
  obtain ⟨hb', ⟨fh', hh', hi', ha', hpos'⟩, hc', hpaths', _⟩ := FileState.flushAll_bufSink hbs hfa
  rw [hb'] at hmb; cases hmb
  rw [hh'] at hmh; cases hmh
  rw [hi', hc'] at hmc; cases hmc
  have hs_seek := FileState.seekTo_implies_sinkSeek hpos' hseek
  exact ⟨hs_seek, ⟨[], { fh0 with pos := pos.val }, s.bytes, hb', by simp, hi', ha', hc',
    by simp [Sink.write]⟩, hpaths'⟩

/-- `FileEffect` for `.bufStreamPosition` returning `.Ok pos` gives `pos.val = s.pos` and preserves `BufSink`. -/
theorem bufStreamPosition_ok_bufSink {fs fs' : FileState} {b h iSrc : Nat} {s : Sink}
    {w w' : alloc.io.buffered.bufwriter.BufWriter std.fs.File} {pos : U64}
    (hw : w.buffer = b)
    (hbs : BufSink fs b h iSrc s)
    (heff : FileEffect .bufStreamPosition w (.Ok pos, w') fs fs') :
    pos.val = s.pos ∧ fs' = fs := by
  subst hw
  obtain ⟨_, rfl, h0, pending0, fh0, hwb, hh0, hpos⟩ := heff
  obtain ⟨pending, fh, content, hb, hh, _, _, _, hs⟩ := hbs
  rw [hb] at hwb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hwb)
  rw [hh] at hh0; cases hh0
  have hsp : s.pos = fh0.pos + pending.length := by
    rw [← hs]
    cases pending <;> simp [Sink.write]
  exact ⟨by omega, rfl⟩

/-- `FileEffect` for `.bufIntoInner` returning `.Ok f` flushes `s.bytes` into `inodes iSrc`. -/
theorem bufIntoInner_ok_bufSink {fs fs' : FileState} {b h iSrc : Nat} {s : Sink}
    {w : alloc.io.buffered.bufwriter.BufWriter std.fs.File} {f : std.fs.File}
    (hw : w.buffer = b)
    (hbs : BufSink fs b h iSrc s)
    (heff : FileEffect .bufIntoInner w (.Ok f) fs fs') :
    fs'.inodes iSrc = some s.bytes ∧
    fs'.paths = fs.paths := by
  subst hw
  obtain ⟨_, mid, hfa, rfl⟩ := heff
  obtain ⟨_, _, hc', hpaths', _⟩ := FileState.flushAll_bufSink hbs hfa
  exact ⟨hc', hpaths'⟩

/-- `FileEnvRow` leaves `handles` and `buffers` unchanged. -/
theorem FileEnvRow.preserves_handles_buffers {e : FileEnvEvent} {fs fs' : FileState}
    (h : FileEnvRow e fs fs') :
    fs'.handles = fs.handles ∧ fs'.buffers = fs.buffers := by
  obtain ⟨heff, _⟩ := h
  cases e with
  | write i pos data =>
    obtain ⟨_, _, heq⟩ := heff
    split at heq <;> subst heq <;> exact ⟨rfl, rfl⟩
  | replace _ _ | create _ _ | unlink _ | rebind _ _ =>
    obtain ⟨_, rfl⟩ := heff
    exact ⟨rfl, rfl⟩

end Leap.Host.FilePublication

/-! ### 2. `NoBufErrOn` / `NeverOk` combinators for `encode'` and `write_staged` -/

namespace Leap.Host.FilePublication

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.Statement Leap.EndStatement Leap.Refinement.Fixpoint

/-- Whether a coarse reply is a failing `BufWriter` operation. -/
def isBufErr : ReplyAt pureSignature → Bool
  | ⟨.bufWriteAll, _, (.Err _, _), _⟩
  | ⟨.bufSeek, _, (.Err _, _), _⟩
  | ⟨.bufFlush, _, (.Err _, _), _⟩
  | ⟨.bufStreamPosition, _, (.Err _, _), _⟩ => true
  | _ => false

/-- Coarse sites other than the four `BufWriter` operations checked by `isBufErr`. -/
def nonBufSite : PureSite → Bool
  | .bufWriteAll | .bufSeek | .bufFlush | .bufStreamPosition => false
  | _ => true

/-- Whether a Rust `Result` is `.Ok _`. -/
def resOk {α β : Type} : core.result.Result α β → Prop
  | .Ok _ => True
  | .Err _ => False

/-- Postcondition: whenever the return value satisfies `P`, the consumed prefix has no `isBufErr`. -/
def bufOkSpec {α : Type} (P : α → Prop) : Cursor pureSignature → α → Cursor pureSignature → Prop :=
  fun q v mid => P v → ∃ pre, q = pre ++ mid ∧ ∀ r ∈ pre, isBufErr r = false

/-- Every returning run of `b` whose result satisfies `P` consumes a prefix with no `isBufErr`. -/
def NoBufErrOn {α : Type} (b : Body pureSignature α) (P : α → Prop) : Prop :=
  ∀ q v mid, b.eval b.entry q = ok (v, mid) → bufOkSpec P q v mid

/-- `b` never returns a value satisfying `P`. -/
def NeverOk {α : Type} (b : Body pureSignature α) (P : α → Prop) : Prop :=
  ∀ q v mid, b.eval b.entry q = ok (v, mid) → ¬ P v

theorem NoBufErrOn.of_readsWithin {α : Type} {b : Body pureSignature α}
    (h : b.ReadsWithin (fun s => nonBufSite s = true)) : NoBufErrOn b (fun _ => True) := by
  intro q v mid hev _
  obtain ⟨pre, hq, hpre⟩ := h.eval_consumed hev
  refine ⟨pre, hq, fun r hr => ?_⟩
  have hnb := hpre r hr
  cases r with
  | mk k a val t =>
    cases k <;> simp [nonBufSite, isBufErr] at hnb ⊢

theorem NoBufErrOn.weaken {α : Type} {b : Body pureSignature α} {P Q : α → Prop}
    (hb : NoBufErrOn b P) (h : ∀ a, Q a → P a) : NoBufErrOn b Q :=
  fun q v mid hev hq => hb q v mid hev (h v hq)

theorem NoBufErrOn.of_neverOk {α : Type} {b : Body pureSignature α} {P : α → Prop}
    (hb : NeverOk b P) : NoBufErrOn b P :=
  fun q v mid hev hp => absurd hp (hb q v mid hev)

theorem NoBufErrOn.lift {α : Type} (v : Result α) (P : α → Prop) :
    NoBufErrOn (Body.lift (σ := pureSignature) v) P := by
  intro q a mid hev _
  obtain ⟨_, rfl⟩ := FinePages.glift_ok hev
  exact ⟨[], rfl, fun _ h => nomatch h⟩

theorem NoBufErrOn.read_nonBuf {k : PureSite} (arg : PureSite.Arg k) (hk : nonBufSite k = true)
    (P : PureSite.Reply k → Prop) : NoBufErrOn (Body.read (σ := pureSignature) k arg) P := by
  intro q v mid hev _
  obtain ⟨t, rfl⟩ := gread_ok hev
  refine ⟨[⟨k, arg, v, t⟩], rfl, fun r hr => ?_⟩
  rw [List.mem_singleton.mp hr]
  cases k <;> simp [nonBufSite, isBufErr] at hk ⊢

theorem NoBufErrOn.read_bufWriteAll (arg : PureSite.Arg .bufWriteAll) :
    NoBufErrOn (Body.read (σ := pureSignature) .bufWriteAll arg) (fun r => resOk r.1) := by
  intro q v mid hev hok
  obtain ⟨t, rfl⟩ := gread_ok hev
  obtain ⟨r, w⟩ := v
  cases r with
  | Ok _ => exact ⟨[⟨.bufWriteAll, arg, (.Ok (), w), t⟩], rfl, fun x hx => by rw [List.mem_singleton.mp hx]; rfl⟩
  | Err _ => cases hok

theorem NoBufErrOn.read_bufSeek (arg : PureSite.Arg .bufSeek) :
    NoBufErrOn (Body.read (σ := pureSignature) .bufSeek arg) (fun r => resOk r.1) := by
  intro q v mid hev hok
  obtain ⟨t, rfl⟩ := gread_ok hev
  obtain ⟨r, w⟩ := v
  cases r with
  | Ok _ => exact ⟨[⟨.bufSeek, arg, (.Ok _, w), t⟩], rfl, fun x hx => by rw [List.mem_singleton.mp hx]; rfl⟩
  | Err _ => cases hok

theorem NoBufErrOn.read_bufFlush (arg : PureSite.Arg .bufFlush) :
    NoBufErrOn (Body.read (σ := pureSignature) .bufFlush arg) (fun r => resOk r.1) := by
  intro q v mid hev hok
  obtain ⟨t, rfl⟩ := gread_ok hev
  obtain ⟨r, w⟩ := v
  cases r with
  | Ok _ => exact ⟨[⟨.bufFlush, arg, (.Ok (), w), t⟩], rfl, fun x hx => by rw [List.mem_singleton.mp hx]; rfl⟩
  | Err _ => cases hok

theorem NoBufErrOn.read_bufStreamPosition (arg : PureSite.Arg .bufStreamPosition) :
    NoBufErrOn (Body.read (σ := pureSignature) .bufStreamPosition arg) (fun r => resOk r.1) := by
  intro q v mid hev hok
  obtain ⟨t, rfl⟩ := gread_ok hev
  obtain ⟨r, w⟩ := v
  cases r with
  | Ok _ => exact ⟨[⟨.bufStreamPosition, arg, (.Ok _, w), t⟩], rfl, fun x hx => by rw [List.mem_singleton.mp hx]; rfl⟩
  | Err _ => cases hok

theorem NoBufErrOn.bind_guard {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {P : α → Prop} {Q : β → Prop}
    (hb : NoBufErrOn b P)
    (hg_ok : ∀ a, P a → NoBufErrOn (g a) Q)
    (hg_err : ∀ a, ¬ P a → NeverOk (g a) Q) :
    NoBufErrOn (b.bind g) Q := by
  intro q v mid hev hq
  obtain ⟨a, mid₁, h1, h2⟩ := FinePages.gbind_ok hev
  by_cases hpa : P a
  · obtain ⟨p₁, hq1, hp1⟩ := hb q a mid₁ h1 hpa
    obtain ⟨p₂, hq2, hp2⟩ := hg_ok a hpa mid₁ v mid h2 hq
    refine ⟨p₁ ++ p₂, by rw [hq1, hq2, List.append_assoc], fun r hr => ?_⟩
    rcases List.mem_append.mp hr with h | h
    · exact hp1 r h
    · exact hp2 r h
  · exact absurd hq (hg_err a hpa mid₁ v mid h2)

theorem NoBufErrOn.bind_true {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {Q : β → Prop}
    (hb : NoBufErrOn b (fun _ => True)) (hg : ∀ a, NoBufErrOn (g a) Q) :
    NoBufErrOn (b.bind g) Q :=
  NoBufErrOn.bind_guard hb (fun a _ => hg a) (fun _ h => absurd trivial h)

theorem NeverOk.lift {α : Type} {v : Result α} {Q : α → Prop}
    (h : ∀ a, v = ok a → ¬ Q a) : NeverOk (Body.lift (σ := pureSignature) v) Q := by
  intro q a mid hev
  obtain ⟨hv, _⟩ := FinePages.glift_ok hev
  exact h a hv

theorem NeverOk.bind {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {Q : β → Prop} (hg : ∀ a, NeverOk (g a) Q) : NeverOk (b.bind g) Q := by
  intro q v mid hev
  obtain ⟨a, mid₁, _, h2⟩ := FinePages.gbind_ok hev
  exact hg a mid₁ v mid h2

theorem NeverOk.dite {α : Type} {p : Prop} [Decidable p]
    {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α} {Q : α → Prop}
    (ht : ∀ h, NeverOk (t h) Q) (he : ∀ h, NeverOk (e h) Q) :
    NeverOk (if h : p then t h else e h) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem NoBufErrOn.dite {α : Type} {p : Prop} [Decidable p]
    {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α} {Q : α → Prop}
    (ht : ∀ h, NoBufErrOn (t h) Q) (he : ∀ h, NoBufErrOn (e h) Q) :
    NoBufErrOn (if h : p then t h else e h) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem NoBufErrOn.result_cases {α β γ : Type} {r : core.result.Result α β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ} {Q : γ → Prop}
    (hf : ∀ a, NoBufErrOn (f a) Q) (hg : ∀ b, NoBufErrOn (g b) Q) :
    NoBufErrOn (core.result.Result.casesOn (motive := fun _ => Body pureSignature γ) r f g) Q := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

theorem NeverOk.result_cases {α β γ : Type} {r : core.result.Result α β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ} {Q : γ → Prop}
    (hf : ∀ a, NeverOk (f a) Q) (hg : ∀ b, NeverOk (g b) Q) :
    NeverOk (core.result.Result.casesOn (motive := fun _ => Body pureSignature γ) r f g) Q := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

theorem NoBufErrOn.option_cases {α γ : Type} {o : Option α}
    {n : Body pureSignature γ} {s : α → Body pureSignature γ} {Q : γ → Prop}
    (hn : NoBufErrOn n Q) (hs : ∀ a, NoBufErrOn (s a) Q) :
    NoBufErrOn (Option.casesOn (motive := fun _ => Body pureSignature γ) o n s) Q := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem NoBufErrOn.sum_cases {α β γ : Type} {x : α ⊕ β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ} {Q : γ → Prop}
    (hf : ∀ a, NoBufErrOn (f a) Q) (hg : ∀ b, NoBufErrOn (g b) Q) :
    NoBufErrOn (Sum.casesOn (motive := fun _ => Body pureSignature γ) x f g) Q := by
  cases x with
  | inl a => exact hf a
  | inr b => exact hg b

theorem NeverOk.sum_cases {α β γ : Type} {x : α ⊕ β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ} {Q : γ → Prop}
    (hf : ∀ a, NeverOk (f a) Q) (hg : ∀ b, NeverOk (g b) Q) :
    NeverOk (Sum.casesOn (motive := fun _ => Body pureSignature γ) x f g) Q := by
  cases x with
  | inl a => exact hf a
  | inr b => exact hg b

/-! `MBody`-level combinators for single- or multi-member mutual loops. -/

def MNoBufErrOn {I : Type} {In Out : I → Type}
    (spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop)
    {α : Type} (m : MBody pureSignature I In Out α) (P : α → Prop) : Prop :=
  MBodySpec spec (bufOkSpec P) m

def MNeverOk {I : Type} {In Out : I → Type}
    (spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop)
    {α : Type} (m : MBody pureSignature I In Out α) (P : α → Prop) : Prop :=
  MBodySpec spec (fun _ v _ => ¬ P v) m

theorem MNoBufErrOn.ofBody {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {b : Body pureSignature α} {P : α → Prop}
    (hb : NoBufErrOn b P) : MNoBufErrOn spec (MBody.ofBody b) P :=
  MBodySpec.ofBody hb

theorem MNoBufErrOn.lift {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} (v : Result α) (P : α → Prop) :
    MNoBufErrOn spec (MBody.lift v) P :=
  (MBodySpec.lift v).mono fun _ _ _ ⟨_, h⟩ _ => ⟨[], by simpa using h.symm, fun _ hm => nomatch hm⟩

theorem MNoBufErrOn.of_neverOk {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {m : MBody pureSignature I In Out α} {P : α → Prop}
    (hm : MNeverOk spec m P) : MNoBufErrOn spec m P :=
  hm.mono fun _ _ _ hnp hp => absurd hp hnp

theorem MNoBufErrOn.weaken {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {m : MBody pureSignature I In Out α} {P Q : α → Prop}
    (hm : MNoBufErrOn spec m P) (h : ∀ a, Q a → P a) : MNoBufErrOn spec m Q :=
  hm.mono fun _ _ _ hsp hq => hsp (h _ hq)

theorem MNoBufErrOn.bind_guard {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {P : α → Prop} {Q : β → Prop}
    (hm : MNoBufErrOn spec m P)
    (hg_ok : ∀ a, P a → MNoBufErrOn spec (g a) Q)
    (hg_err : ∀ a, ¬ P a → MNeverOk spec (g a) Q) :
    MNoBufErrOn spec (m.bind g) Q := by
  have hg' : ∀ a, MBodySpec spec (fun q v mid => (P a → bufOkSpec Q q v mid) ∧ (¬ P a → ¬ Q v)) (g a) := by
    intro a
    by_cases hpa : P a
    · exact (hg_ok a hpa).mono fun _ _ _ h => ⟨fun _ => h, fun hn => absurd hpa hn⟩
    · exact (hg_err a hpa).mono fun _ _ _ h => ⟨fun hp => absurd hp hpa, fun _ => h⟩
  exact (MBodySpec.bind hm hg').mono fun q v mid ⟨a, mid₁, h1, h2⟩ hq => by
    by_cases hpa : P a
    · obtain ⟨p₁, hq1, hp1⟩ := h1 hpa
      obtain ⟨p₂, hq2, hp2⟩ := h2.1 hpa hq
      refine ⟨p₁ ++ p₂, by rw [hq1, hq2, List.append_assoc], fun r hr => ?_⟩
      rcases List.mem_append.mp hr with h | h
      · exact hp1 r h
      · exact hp2 r h
    · exact absurd hq (h2.2 hpa)

theorem MNoBufErrOn.bind_true {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {Q : β → Prop}
    (hm : MNoBufErrOn spec m (fun _ => True)) (hg : ∀ a, MNoBufErrOn spec (g a) Q) :
    MNoBufErrOn spec (m.bind g) Q :=
  MNoBufErrOn.bind_guard hm (fun a _ => hg a) (fun _ h => absurd trivial h)

theorem MNeverOk.lift {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {v : Result α} {Q : α → Prop}
    (h : ∀ a, v = ok a → ¬ Q a) : MNeverOk spec (MBody.lift v) Q :=
  (MBodySpec.lift v).mono fun _ a _ ⟨hv, _⟩ => h a hv

theorem MNeverOk.ofBody {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {b : Body pureSignature α} {Q : α → Prop}
    (hb : NeverOk b Q) : MNeverOk spec (MBody.ofBody b) Q :=
  MBodySpec.ofBody hb

theorem MNeverOk.bind {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {Q : β → Prop} (hg : ∀ a, MNeverOk spec (g a) Q) : MNeverOk spec (m.bind g) Q :=
  (MBodySpec.bind (MBodySpec.true fun _ _ _ => trivial) hg).mono fun _ _ _ ⟨_, _, _, h2⟩ => h2

theorem MNoBufErrOn.dite {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {p : Prop} [Decidable p]
    {t : p → MBody pureSignature I In Out α} {e : ¬ p → MBody pureSignature I In Out α} {Q : α → Prop}
    (ht : ∀ h, MNoBufErrOn spec (t h) Q) (he : ∀ h, MNoBufErrOn spec (e h) Q) :
    MNoBufErrOn spec (if h : p then t h else e h) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem MNoBufErrOn.result_cases {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β γ : Type} {r : core.result.Result α β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ} {Q : γ → Prop}
    (hf : ∀ a, MNoBufErrOn spec (f a) Q) (hg : ∀ b, MNoBufErrOn spec (g b) Q) :
    MNoBufErrOn spec (core.result.Result.casesOn (motive := fun _ => MBody pureSignature I In Out γ) r f g) Q := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

theorem MNoBufErrOn.option_cases {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α γ : Type} {o : Option α}
    {n : MBody pureSignature I In Out γ} {s : α → MBody pureSignature I In Out γ} {Q : γ → Prop}
    (hn : MNoBufErrOn spec n Q) (hs : ∀ a, MNoBufErrOn spec (s a) Q) :
    MNoBufErrOn spec (Option.casesOn (motive := fun _ => MBody pureSignature I In Out γ) o n s) Q := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem MNoBufErrOn.sum_cases {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β γ : Type} {x : α ⊕ β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ} {Q : γ → Prop}
    (hf : ∀ a, MNoBufErrOn spec (f a) Q) (hg : ∀ b, MNoBufErrOn spec (g b) Q) :
    MNoBufErrOn spec (Sum.casesOn (motive := fun _ => MBody pureSignature I In Out γ) x f g) Q := by
  cases x with
  | inl a => exact hf a
  | inr b => exact hg b

theorem NoBufErrOn.mutual {I : Type} {In Out : I → Type}
    (bodies : ∀ i, In i → MBody pureSignature I In Out (Out i))
    (P : ∀ i, Out i → Prop)
    (hrec : ∀ i x, MNoBufErrOn (fun j _ => bufOkSpec (P j)) (bodies i x) (P i))
    (i₀ : I) (x₀ : In i₀) :
    NoBufErrOn (Body.mutual bodies i₀ x₀) (P i₀) :=
  fun q v mid hev => Body.mutual_spec (spec := fun j _ => bufOkSpec (P j)) bodies hrec i₀ x₀ q v mid hev

theorem MNoBufErrOn.call {I : Type} {In Out : I → Type}
    (P : ∀ i, Out i → Prop) (j : I) (arg : In j) :
    MNoBufErrOn (fun i _ => bufOkSpec (P i)) (MBody.call j arg) (P j) :=
  MBodySpec.call j arg

end Leap.Host.FilePublication

namespace Leap.Host.FilePublication

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.Statement Leap.EndStatement

theorem NeverOk.result_cases_of_not_ok {α β γ : Type} {r : core.result.Result α β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ} {Q : γ → Prop}
    (hr : ¬ resOk r) (hg : ∀ b, NeverOk (g b) Q) :
    NeverOk (core.result.Result.casesOn (motive := fun _ => Body pureSignature γ) r f g) Q := by
  cases r with
  | Ok _ => exact absurd trivial hr
  | Err b => exact hg b

theorem MNeverOk.result_cases_of_not_ok {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β γ : Type} {r : core.result.Result α β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ} {Q : γ → Prop}
    (hr : ¬ resOk r) (hg : ∀ b, MNeverOk spec (g b) Q) :
    MNeverOk spec (core.result.Result.casesOn (motive := fun _ => MBody pureSignature I In Out γ) r f g) Q := by
  cases r with
  | Ok _ => exact absurd trivial hr
  | Err b => exact hg b

theorem NeverOk.sum_cases_of_not_ok {α β δ γ γ' : Type}
    {s : (core.result.Result α β × δ) ⊕ γ}
    {f : core.result.Result α β × δ → Body pureSignature γ'}
    {g : γ → Body pureSignature γ'} {Q : γ' → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s (fun r => resOk r.1) (fun _ => True))
    (hf : ∀ r, ¬ resOk r.1 → NeverOk (f r) Q) :
    NeverOk (Sum.casesOn (motive := fun _ => Body pureSignature γ') s f g) Q := by
  cases s with
  | inl r => exact hf r hs
  | inr _ => exact absurd trivial hs

theorem MNeverOk.sum_cases_of_not_ok {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β δ γ γ' : Type}
    {s : (core.result.Result α β × δ) ⊕ γ}
    {f : core.result.Result α β × δ → MBody pureSignature I In Out γ'}
    {g : γ → MBody pureSignature I In Out γ'} {Q : γ' → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s (fun r => resOk r.1) (fun _ => True))
    (hf : ∀ r, ¬ resOk r.1 → MNeverOk spec (f r) Q) :
    MNeverOk spec (Sum.casesOn (motive := fun _ => MBody pureSignature I In Out γ') s f g) Q := by
  cases s with
  | inl r => exact hf r hs
  | inr _ => exact absurd trivial hs

theorem MNeverOk.dite {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {p : Prop} [Decidable p]
    {t : p → MBody pureSignature I In Out α} {e : ¬ p → MBody pureSignature I In Out α} {Q : α → Prop}
    (ht : ∀ h, MNeverOk spec (t h) Q) (he : ∀ h, MNeverOk spec (e h) Q) :
    MNeverOk spec (if h : p then t h else e h) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem MNeverOk.result_cases {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β γ : Type} {r : core.result.Result α β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ} {Q : γ → Prop}
    (hf : ∀ a, MNeverOk spec (f a) Q) (hg : ∀ b, MNeverOk spec (g b) Q) :
    MNeverOk spec (core.result.Result.casesOn (motive := fun _ => MBody pureSignature I In Out γ) r f g) Q := by
  cases r with
  | Ok a => exact hf a
  | Err b => exact hg b

end Leap.Host.FilePublication

namespace Leap.Host.FilePublication
open Aeneas Aeneas.Std Result Kernel

theorem notOk_result_cases {α β γ : Type} {r : core.result.Result α β}
    {f : α → Result γ} {g : β → Result γ} {Q : γ → Prop}
    (hr : ¬ resOk r) (hg : ∀ b a, g b = ok a → ¬ Q a) :
    ∀ a, (core.result.Result.casesOn (motive := fun _ => Result γ) r f g) = ok a → ¬ Q a := by
  cases r with
  | Ok _ => exact absurd trivial hr
  | Err b => exact hg b

theorem notOk_bind {α β : Type} {mx : Result α} {f : α → Result β} {Q : β → Prop}
    (hf : ∀ x a, f x = ok a → ¬ Q a) :
    ∀ a, (mx >>= f) = ok a → ¬ Q a := by
  intro a hv
  obtain ⟨x, _, hv2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
  exact hf x a hv2

end Leap.Host.FilePublication

namespace Leap.Host.FilePublication
open Aeneas Aeneas.Std Result Kernel

theorem notOk_uncurry_res {α β δ γ : Type} {f : core.result.Result α β → δ → Result γ}
    {p : core.result.Result α β × δ} {Q : γ → Prop}
    (hp : ¬ resOk p.1)
    (hf : ∀ x y, ¬ resOk x → ∀ a, f x y = ok a → ¬ Q a) :
    ∀ a, Aeneas.Std.uncurry f p = ok a → ¬ Q a := by
  cases p; exact hf _ _ hp

end Leap.Host.FilePublication

namespace Leap.Host.FilePublication
open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Statement

theorem NeverOk.sum_cases_of_not_ok_inr {α β δ γ γ' : Type}
    {s : γ ⊕ (core.result.Result α β × δ)}
    {f : γ → Body pureSignature γ'}
    {g : core.result.Result α β × δ → Body pureSignature γ'} {Q : γ' → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s (fun _ => True) (fun r => resOk r.1))
    (hg : ∀ r, ¬ resOk r.1 → NeverOk (g r) Q) :
    NeverOk (Sum.casesOn (motive := fun _ => Body pureSignature γ') s f g) Q := by
  cases s with
  | inl _ => exact absurd trivial hs
  | inr r => exact hg r hs

theorem MNeverOk.sum_cases_of_not_ok_inr {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β δ γ γ' : Type}
    {s : γ ⊕ (core.result.Result α β × δ)}
    {f : γ → MBody pureSignature I In Out γ'}
    {g : core.result.Result α β × δ → MBody pureSignature I In Out γ'} {Q : γ' → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s (fun _ => True) (fun r => resOk r.1))
    (hg : ∀ r, ¬ resOk r.1 → MNeverOk spec (g r) Q) :
    MNeverOk spec (Sum.casesOn (motive := fun _ => MBody pureSignature I In Out γ') s f g) Q := by
  cases s with
  | inl _ => exact absurd trivial hs
  | inr r => exact hg r hs


theorem NeverOk.sum_cases_of_not {α β γ : Type} {s : α ⊕ β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ}
    {P₁ : α → Prop} {P₂ : β → Prop} {Q : γ → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s P₁ P₂)
    (hf : ∀ a, ¬ P₁ a → NeverOk (f a) Q)
    (hg : ∀ b, ¬ P₂ b → NeverOk (g b) Q) :
    NeverOk (Sum.casesOn (motive := fun _ => Body pureSignature γ) s f g) Q := by
  cases s with
  | inl a => exact hf a hs
  | inr b => exact hg b hs

theorem MNeverOk.sum_cases_of_not {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β γ : Type} {s : α ⊕ β}
    {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ}
    {P₁ : α → Prop} {P₂ : β → Prop} {Q : γ → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s P₁ P₂)
    (hf : ∀ a, ¬ P₁ a → MNeverOk spec (f a) Q)
    (hg : ∀ b, ¬ P₂ b → MNeverOk spec (g b) Q) :
    MNeverOk spec (Sum.casesOn (motive := fun _ => MBody pureSignature I In Out γ) s f g) Q := by
  cases s with
  | inl a => exact hf a hs
  | inr b => exact hg b hs

theorem notOk_sum_cases {α β γ : Type} {s : α ⊕ β}
    {f : α → Result γ} {g : β → Result γ}
    {P₁ : α → Prop} {P₂ : β → Prop} {Q : γ → Prop}
    (hs : ¬ Sum.casesOn (motive := fun _ => Prop) s P₁ P₂)
    (hf : ∀ a, ¬ P₁ a → ∀ c, f a = ok c → ¬ Q c)
    (hg : ∀ b, ¬ P₂ b → ∀ c, g b = ok c → ¬ Q c) :
    ∀ c, (Sum.casesOn (motive := fun _ => Result γ) s f g) = ok c → ¬ Q c := by
  cases s with
  | inl a => exact hf a hs
  | inr b => exact hg b hs


theorem NeverOk.bind_guard {α β : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {P : α → Prop} {Q : β → Prop}
    (hb : NeverOk b P) (hg : ∀ a, ¬ P a → NeverOk (g a) Q) :
    NeverOk (Body.bind b g) Q := by
  intro q v rest h
  obtain ⟨a, mid, hb1, hg2⟩ := FinePages.gbind_ok h
  exact hg a (hb q a mid hb1) mid v rest hg2

theorem MNeverOk.bind_guard {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α β : Type} {b : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {P : α → Prop} {Q : β → Prop}
    (hb : MNeverOk spec b P) (hg : ∀ a, ¬ P a → MNeverOk spec (g a) Q) :
    MNeverOk spec (MBody.bind b g) Q :=
  (MBodySpec.bind hb fun a =>
    match Classical.em (P a) with
    | Or.inl h => MBodySpec.true (fun _ _ _ hnp => absurd h hnp)
    | Or.inr h => (hg a h).mono (fun _ _ _ hnq _ => hnq)
  ).mono fun _ _ _ ⟨_, _, hnp, h2⟩ => h2 hnp


theorem notOk_uncurry {α β γ : Type} {f : α → β → Result γ} {p : α × β} {Q : γ → Prop}
    (hf : ∀ x y a, f x y = ok a → ¬ Q a) :
    ∀ a, Aeneas.Std.uncurry f p = ok a → ¬ Q a := by
  cases p with | mk x y => exact hf x y


theorem NoBufErrOn.ordering_cases {α : Type} {o : Ordering}
    {flt feq fgt : Body pureSignature α} {Q : α → Prop}
    (hlt : NoBufErrOn flt Q) (heq : NoBufErrOn feq Q) (hgt : NoBufErrOn fgt Q) :
    NoBufErrOn (Ordering.casesOn (motive := fun _ => Body pureSignature α) o flt feq fgt) Q := by
  cases o <;> assumption

theorem MNoBufErrOn.ordering_cases {I : Type} {In Out : I → Type}
    {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
    {α : Type} {o : Ordering}
    {flt feq fgt : MBody pureSignature I In Out α} {Q : α → Prop}
    (hlt : MNoBufErrOn spec flt Q) (heq : MNoBufErrOn spec feq Q) (hgt : MNoBufErrOn spec fgt Q) :
    MNoBufErrOn spec (Ordering.casesOn (motive := fun _ => MBody pureSignature I In Out α) o flt feq fgt) Q := by
  cases o <;> assumption


theorem notOk_aeneas_bind {α β : Type} {mx : Aeneas.Std.Result α} {f : α → Aeneas.Std.Result β} {Q : β → Prop}
    (hf : ∀ x y, f x = ok y → ¬ Q y) :
    ∀ y, Aeneas.Std.bind mx f = ok y → ¬ Q y := by
  intro y hy
  obtain ⟨x, -, hfy⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hy
  exact hf x y hfy

theorem notOk_aeneas_bind_guard {α β : Type} {mx : Aeneas.Std.Result α} {f : α → Aeneas.Std.Result β}
    {P : α → Prop} {Q : β → Prop}
    (hmx : ∀ x, mx = ok x → ¬ P x)
    (hf : ∀ x, ¬ P x → ∀ y, f x = ok y → ¬ Q y) :
    ∀ y, Aeneas.Std.bind mx f = ok y → ¬ Q y := by
  intro y hy
  obtain ⟨x, hx, hfy⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hy
  exact hf x (hmx x hx) y hfy

theorem notOk_bind_guard {α β : Type} {mx : Aeneas.Std.Result α} {f : α → Aeneas.Std.Result β}
    {P : α → Prop} {Q : β → Prop}
    (hmx : ∀ x, mx = ok x → ¬ P x)
    (hf : ∀ x, ¬ P x → ∀ y, f x = ok y → ¬ Q y) :
    ∀ y, (mx >>= f) = ok y → ¬ Q y :=
  notOk_aeneas_bind_guard hmx hf

end Leap.Host.FilePublication


/-! ### 3. `BufTrackOn` / `MBufTrackOn` combinators for `encode'` buffer-identity tracking -/

namespace Leap.Host.FilePublication

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.Statement Leap.EndStatement Leap.Refinement.Fixpoint

abbrev FileBufWriter := alloc.io.buffered.bufwriter.BufWriter std.fs.File

/-- Whether a coarse reply preserves the `BufWriter` identity (true for all `.Ok` `buf*` replies
from `FileEffect`, and trivially true for non-`buf*` sites). -/
def sameBwReply : ReplyAt pureSignature → Prop
  | ⟨.bufWriteAll, (w, _), (_, w'), _⟩ => w' = w
  | ⟨.bufSeek, (w, _), (_, w'), _⟩ => w' = w
  | ⟨.bufFlush, w, (_, w'), _⟩ => w' = w
  | ⟨.bufStreamPosition, w, (_, w'), _⟩ => w' = w
  | _ => True

/-- Whether a coarse reply, if it is one of the four `BufWriter` operations, takes `bw0`. -/
def argBwEq (bw0 : FileBufWriter) : ReplyAt pureSignature → Prop
  | ⟨.bufWriteAll, (w, _), _, _⟩ => w = bw0
  | ⟨.bufSeek, (w, _), _, _⟩ => w = bw0
  | ⟨.bufFlush, w, _, _⟩ => w = bw0
  | ⟨.bufStreamPosition, w, _, _⟩ => w = bw0
  | _ => True

/-- Postcondition: under `AllReplies sameBwReply q`, the return value satisfies `P` and every
consumed reply satisfies `argBwEq bw0`. -/
def bufTrackSpec {α : Type} (bw0 : FileBufWriter) (P : α → Prop) :
    Cursor pureSignature → α → Cursor pureSignature → Prop :=
  fun q v mid =>
    AllReplies sameBwReply q →
    P v ∧ ∃ pre, q = pre ++ mid ∧ ∀ r ∈ pre, argBwEq bw0 r

/-- Every returning run of `b` preserves `BufWriter` identity `bw0` into `P` and all consumed `buf*` sites. -/
def BufTrackOn {α : Type} (bw0 : FileBufWriter) (b : Body pureSignature α) (P : α → Prop) : Prop :=
  ∀ q v mid, b.eval b.entry q = ok (v, mid) → bufTrackSpec bw0 P q v mid

/-- Mutual-body version of `BufTrackOn` with input precondition `Pin` and output postcondition `Pout`. -/
def MBufTrackOn {I : Type} {In Out : I → Type} (bw0 : FileBufWriter)
    (Pin : ∀ i, In i → Prop) (Pout : ∀ i, Out i → Prop)
    {α : Type} (b : MBody pureSignature I In Out α) (P : α → Prop) : Prop :=
  MBodySpec (fun i x q v mid => Pin i x → bufTrackSpec bw0 (Pout i) q v mid) (bufTrackSpec bw0 P) b

theorem BufTrackOn.of_readsWithin {α : Type} {bw0 : FileBufWriter} {b : Body pureSignature α}
    (h : b.ReadsWithin (fun s => nonBufSite s = true)) : BufTrackOn bw0 b (fun _ => True) := by
  intro q v mid hev _
  obtain ⟨pre, hq, hpre⟩ := h.eval_consumed hev
  refine ⟨trivial, pre, hq, fun r hr => ?_⟩
  have hnb := hpre r hr
  cases r with
  | mk k a val t =>
    cases k <;> simp [nonBufSite, argBwEq] at hnb ⊢

theorem BufTrackOn.lift {α : Type} {bw0 : FileBufWriter} {m : Result α} {P : α → Prop}
    (hm : ∀ a, m = ok a → P a) : BufTrackOn bw0 (Body.lift (σ := pureSignature) m) P := by
  intro q a mid hev _
  obtain ⟨hok, rfl⟩ := FinePages.glift_ok hev
  exact ⟨hm a hok, [], rfl, fun _ h => nomatch h⟩

theorem MBufTrackOn.lift {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α : Type} {m : Result α} {P : α → Prop}
    (hm : ∀ a, m = ok a → P a) :
    MBufTrackOn bw0 Pin Pout (MBody.lift (σ := pureSignature) m) P :=
  (MBodySpec.lift m).mono fun _ _ _ ⟨hok, hq⟩ _ =>
    ⟨hm _ hok, [], by simpa using hq.symm, fun _ h => nomatch h⟩

theorem BufTrackOn.lift_true {α : Type} {bw0 : FileBufWriter} (m : Result α) :
    BufTrackOn bw0 (Body.lift (σ := pureSignature) m) (fun _ => True) :=
  BufTrackOn.lift (fun _ _ => trivial)

theorem MBufTrackOn.lift_true {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop} {α : Type} (m : Result α) :
    MBufTrackOn bw0 Pin Pout (MBody.lift (σ := pureSignature) m) (fun _ => True) :=
  MBufTrackOn.lift (fun _ _ => trivial)

theorem BufTrackOn.read_nonBuf {bw0 : FileBufWriter} (k : PureSite) (a : PureSite.Arg k)
    (hnb : nonBufSite k = true) : BufTrackOn bw0 (Body.read (σ := pureSignature) k a) (fun _ => True) := by
  intro q v mid hev _
  obtain ⟨t, rfl⟩ := gread_ok hev
  refine ⟨trivial, [⟨k, a, v, t⟩], rfl, fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr; subst hr
  cases k <;> simp [nonBufSite, argBwEq] at hnb ⊢

theorem BufTrackOn.read_bufWriteAll {bw0 : FileBufWriter}
    (a : PureSite.Arg .bufWriteAll) (ha : a.1 = bw0) :
    BufTrackOn bw0 (Body.read (σ := pureSignature) .bufWriteAll a) (fun r => True ∧ r.2 = bw0) := by
  intro q v mid hev hq
  obtain ⟨t, rfl⟩ := gread_ok hev
  have hsame : v.2 = a.1 := hq _ List.mem_cons_self
  refine ⟨⟨trivial, hsame.trans ha⟩, [⟨.bufWriteAll, a, v, t⟩], rfl, fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact ha

theorem BufTrackOn.read_bufSeek {bw0 : FileBufWriter}
    (a : PureSite.Arg .bufSeek) (ha : a.1 = bw0) :
    BufTrackOn bw0 (Body.read (σ := pureSignature) .bufSeek a) (fun r => True ∧ r.2 = bw0) := by
  intro q v mid hev hq
  obtain ⟨t, rfl⟩ := gread_ok hev
  have hsame : v.2 = a.1 := hq _ List.mem_cons_self
  refine ⟨⟨trivial, hsame.trans ha⟩, [⟨.bufSeek, a, v, t⟩], rfl, fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact ha

theorem BufTrackOn.read_bufFlush {bw0 : FileBufWriter}
    (a : PureSite.Arg .bufFlush) (ha : a = bw0) :
    BufTrackOn bw0 (Body.read (σ := pureSignature) .bufFlush a) (fun r => True ∧ r.2 = bw0) := by
  intro q v mid hev hq
  obtain ⟨t, rfl⟩ := gread_ok hev
  have hsame : v.2 = a := hq _ List.mem_cons_self
  refine ⟨⟨trivial, hsame.trans ha⟩, [⟨.bufFlush, a, v, t⟩], rfl, fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact ha

theorem BufTrackOn.read_bufStreamPosition {bw0 : FileBufWriter}
    (a : PureSite.Arg .bufStreamPosition) (ha : a = bw0) :
    BufTrackOn bw0 (Body.read (σ := pureSignature) .bufStreamPosition a) (fun r => True ∧ r.2 = bw0) := by
  intro q v mid hev hq
  obtain ⟨t, rfl⟩ := gread_ok hev
  have hsame : v.2 = a := hq _ List.mem_cons_self
  refine ⟨⟨trivial, hsame.trans ha⟩, [⟨.bufStreamPosition, a, v, t⟩], rfl, fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact ha

theorem BufTrackOn.bind {α β : Type} {bw0 : FileBufWriter}
    {b : Body pureSignature α} {g : α → Body pureSignature β} {P : α → Prop} {Q : β → Prop}
    (hb : BufTrackOn bw0 b P) (hg : ∀ a, P a → BufTrackOn bw0 (g a) Q) :
    BufTrackOn bw0 (Body.bind b g) Q := by
  intro q v rest hev hq
  obtain ⟨a, mid, hb1, hg2⟩ := FinePages.gbind_ok hev
  obtain ⟨hPa, pre1, hq1, harg1⟩ := hb q a mid hb1 hq
  have hmid : AllReplies sameBwReply mid := fun r hr => hq r (by rw [hq1]; exact List.mem_append_right _ hr)
  obtain ⟨hQv, pre2, hq2, harg2⟩ := hg a hPa mid v rest hg2 hmid
  refine ⟨hQv, pre1 ++ pre2, by rw [hq1, hq2, List.append_assoc], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with h1 | h2
  · exact harg1 r h1
  · exact harg2 r h2

theorem MBufTrackOn.bind {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α β : Type} {b : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {P : α → Prop} {Q : β → Prop}
    (hb : MBufTrackOn bw0 Pin Pout b P) (hg : ∀ a, P a → MBufTrackOn bw0 Pin Pout (g a) Q) :
    MBufTrackOn bw0 Pin Pout (MBody.bind b g) Q := by
  have hg' : ∀ a, MBodySpec (fun i x q v mid => Pin i x → bufTrackSpec bw0 (Pout i) q v mid)
      (fun q v mid => P a → bufTrackSpec bw0 Q q v mid) (g a) := by
    intro a
    by_cases hpa : P a
    · exact (hg a hpa).mono (fun _ _ _ hq _ => hq)
    · exact MBodySpec.true (fun _ _ _ hp => absurd hp hpa)
  exact (MBodySpec.bind hb hg').mono fun q v rest ⟨a, mid, h1, h2⟩ hq => by
    obtain ⟨hPa, pre1, hq1, harg1⟩ := h1 hq
    have hmid : AllReplies sameBwReply mid := fun r hr => hq r (by rw [hq1]; exact List.mem_append_right _ hr)
    obtain ⟨hQv, pre2, hq2, harg2⟩ := h2 hPa hmid
    refine ⟨hQv, pre1 ++ pre2, by rw [hq1, hq2, List.append_assoc], fun r hr => ?_⟩
    rcases List.mem_append.mp hr with h1' | h2'
    · exact harg1 r h1'
    · exact harg2 r h2'

theorem MBufTrackOn.ofBody {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α : Type} {b : Body pureSignature α} {P : α → Prop}
    (hb : BufTrackOn bw0 b P) :
    MBufTrackOn bw0 Pin Pout (MBody.ofBody b) P :=
  MBodySpec.ofBody hb

theorem MBufTrackOn.call {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    (j : I) (x : In j) (hx : Pin j x) :
    MBufTrackOn bw0 Pin Pout (MBody.call j x) (Pout j) :=
  (MBodySpec.call j x).mono (fun _ _ _ h => h hx)

theorem BufTrackOn.mutual {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {bodies : ∀ i, In i → MBody pureSignature I In Out (Out i)}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    (hrec : ∀ i x, Pin i x → MBufTrackOn bw0 Pin Pout (bodies i x) (Pout i))
    (i0 : I) (x0 : In i0) (hx0 : Pin i0 x0) :
    BufTrackOn bw0 (Body.mutual bodies i0 x0) (Pout i0) := by
  intro q v mid hev
  have hm := Body.mutual_spec (bodies := bodies)
    (spec := fun i x q v mid => Pin i x → bufTrackSpec bw0 (Pout i) q v mid)
    (fun i x =>
      match Classical.em (Pin i x) with
      | Or.inl h => (hrec i x h).mono (fun _ _ _ hb _ => hb)
      | Or.inr h => MBodySpec.true (fun _ _ _ hp => absurd hp h))
    i0 x0 q v mid hev
  exact hm hx0

theorem BufTrackOn.dite {α : Type} {bw0 : FileBufWriter} {p : Prop} [Decidable p]
    {t : p → Body pureSignature α} {e : ¬ p → Body pureSignature α} {Q : α → Prop}
    (ht : ∀ h, BufTrackOn bw0 (t h) Q) (he : ∀ h, BufTrackOn bw0 (e h) Q) :
    BufTrackOn bw0 (dite p t e) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem MBufTrackOn.dite {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α : Type} {p : Prop} [Decidable p]
    {t : p → MBody pureSignature I In Out α} {e : ¬ p → MBody pureSignature I In Out α} {Q : α → Prop}
    (ht : ∀ h, MBufTrackOn bw0 Pin Pout (t h) Q) (he : ∀ h, MBufTrackOn bw0 Pin Pout (e h) Q) :
    MBufTrackOn bw0 Pin Pout (dite p t e) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem BufTrackOn.ite {α : Type} {bw0 : FileBufWriter} {p : Prop} [Decidable p]
    {t e : Body pureSignature α} {Q : α → Prop}
    (ht : p → BufTrackOn bw0 t Q) (he : ¬ p → BufTrackOn bw0 e Q) :
    BufTrackOn bw0 (ite p t e) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem MBufTrackOn.ite {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α : Type} {p : Prop} [Decidable p]
    {t e : MBody pureSignature I In Out α} {Q : α → Prop}
    (ht : p → MBufTrackOn bw0 Pin Pout t Q) (he : ¬ p → MBufTrackOn bw0 Pin Pout e Q) :
    MBufTrackOn bw0 Pin Pout (ite p t e) Q := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem BufTrackOn.bool_cases {α : Type} {bw0 : FileBufWriter} {b : Bool}
    {f e : Body pureSignature α} {Q : α → Prop}
    (hf : BufTrackOn bw0 f Q) (he : BufTrackOn bw0 e Q) :
    BufTrackOn bw0 (Bool.casesOn (motive := fun _ => Body pureSignature α) b f e) Q := by
  cases b <;> assumption

theorem MBufTrackOn.bool_cases {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α : Type} {b : Bool} {f e : MBody pureSignature I In Out α} {Q : α → Prop}
    (hf : MBufTrackOn bw0 Pin Pout f Q) (he : MBufTrackOn bw0 Pin Pout e Q) :
    MBufTrackOn bw0 Pin Pout (Bool.casesOn (motive := fun _ => MBody pureSignature I In Out α) b f e) Q := by
  cases b <;> assumption

theorem BufTrackOn.ordering_cases {α : Type} {bw0 : FileBufWriter} {o : Ordering}
    {flt feq fgt : Body pureSignature α} {Q : α → Prop}
    (hlt : BufTrackOn bw0 flt Q) (heq : BufTrackOn bw0 feq Q) (hgt : BufTrackOn bw0 fgt Q) :
    BufTrackOn bw0 (Ordering.casesOn (motive := fun _ => Body pureSignature α) o flt feq fgt) Q := by
  cases o <;> assumption

theorem MBufTrackOn.ordering_cases {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α : Type} {o : Ordering} {flt feq fgt : MBody pureSignature I In Out α} {Q : α → Prop}
    (hlt : MBufTrackOn bw0 Pin Pout flt Q) (heq : MBufTrackOn bw0 Pin Pout feq Q) (hgt : MBufTrackOn bw0 Pin Pout fgt Q) :
    MBufTrackOn bw0 Pin Pout (Ordering.casesOn (motive := fun _ => MBody pureSignature I In Out α) o flt feq fgt) Q := by
  cases o <;> assumption

theorem BufTrackOn.option_cases {α β : Type} {bw0 : FileBufWriter} {o : Option α}
    {fn : Body pureSignature β} {fs : α → Body pureSignature β} {Q : β → Prop}
    (hn : BufTrackOn bw0 fn Q) (hs : ∀ a, BufTrackOn bw0 (fs a) Q) :
    BufTrackOn bw0 (Option.casesOn (motive := fun _ => Body pureSignature β) o fn fs) Q := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem MBufTrackOn.option_cases {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α β : Type} {o : Option α} {fn : MBody pureSignature I In Out β} {fs : α → MBody pureSignature I In Out β} {Q : β → Prop}
    (hn : MBufTrackOn bw0 Pin Pout fn Q) (hs : ∀ a, MBufTrackOn bw0 Pin Pout (fs a) Q) :
    MBufTrackOn bw0 Pin Pout (Option.casesOn (motive := fun _ => MBody pureSignature I In Out β) o fn fs) Q := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem BufTrackOn.prod_cases {α β γ : Type} {bw0 : FileBufWriter} {p : α × β}
    {f : α → β → Body pureSignature γ} {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hp : Pa p.1 ∧ Pb p.2)
    (hf : ∀ a b, Pa a → Pb b → BufTrackOn bw0 (f a b) Q) :
    BufTrackOn bw0 (Prod.casesOn (motive := fun _ => Body pureSignature γ) p f) Q := by
  cases p with | mk a b => exact hf a b hp.1 hp.2

theorem MBufTrackOn.prod_cases {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α β γ : Type} {p : α × β} {f : α → β → MBody pureSignature I In Out γ}
    {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hp : Pa p.1 ∧ Pb p.2)
    (hf : ∀ a b, Pa a → Pb b → MBufTrackOn bw0 Pin Pout (f a b) Q) :
    MBufTrackOn bw0 Pin Pout (Prod.casesOn (motive := fun _ => MBody pureSignature I In Out γ) p f) Q := by
  cases p with | mk a b => exact hf a b hp.1 hp.2

theorem BufTrackOn.result_cases {α ε β : Type} {bw0 : FileBufWriter} {r : core.result.Result α ε}
    {fok : α → Body pureSignature β} {ferr : ε → Body pureSignature β}
    {Pa : α → Prop} {Q : β → Prop}
    (hr : core.result.Result.casesOn (motive := fun _ => Prop) r Pa (fun _ => True))
    (hok : ∀ a, Pa a → BufTrackOn bw0 (fok a) Q) (herr : ∀ e, BufTrackOn bw0 (ferr e) Q) :
    BufTrackOn bw0 (core.result.Result.casesOn (motive := fun _ => Body pureSignature β) r fok ferr) Q := by
  cases r with
  | Ok a => exact hok a hr
  | Err e => exact herr e

theorem MBufTrackOn.result_cases {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α ε β : Type} {r : core.result.Result α ε}
    {fok : α → MBody pureSignature I In Out β} {ferr : ε → MBody pureSignature I In Out β}
    {Pa : α → Prop} {Q : β → Prop}
    (hr : core.result.Result.casesOn (motive := fun _ => Prop) r Pa (fun _ => True))
    (hok : ∀ a, Pa a → MBufTrackOn bw0 Pin Pout (fok a) Q) (herr : ∀ e, MBufTrackOn bw0 Pin Pout (ferr e) Q) :
    MBufTrackOn bw0 Pin Pout (core.result.Result.casesOn (motive := fun _ => MBody pureSignature I In Out β) r fok ferr) Q := by
  cases r with
  | Ok a => exact hok a hr
  | Err e => exact herr e

theorem BufTrackOn.sum_cases {α β γ : Type} {bw0 : FileBufWriter} {s : α ⊕ β}
    {f : α → Body pureSignature γ} {g : β → Body pureSignature γ}
    {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hs : Sum.casesOn (motive := fun _ => Prop) s Pa Pb)
    (hf : ∀ a, Pa a → BufTrackOn bw0 (f a) Q) (hg : ∀ b, Pb b → BufTrackOn bw0 (g b) Q) :
    BufTrackOn bw0 (Sum.casesOn (motive := fun _ => Body pureSignature γ) s f g) Q := by
  cases s with
  | inl a => exact hf a hs
  | inr b => exact hg b hs

theorem MBufTrackOn.sum_cases {I : Type} {In Out : I → Type} {bw0 : FileBufWriter}
    {Pin : ∀ i, In i → Prop} {Pout : ∀ i, Out i → Prop}
    {α β γ : Type} {s : α ⊕ β} {f : α → MBody pureSignature I In Out γ} {g : β → MBody pureSignature I In Out γ}
    {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hs : Sum.casesOn (motive := fun _ => Prop) s Pa Pb)
    (hf : ∀ a, Pa a → MBufTrackOn bw0 Pin Pout (f a) Q) (hg : ∀ b, Pb b → MBufTrackOn bw0 Pin Pout (g b) Q) :
    MBufTrackOn bw0 Pin Pout (Sum.casesOn (motive := fun _ => MBody pureSignature I In Out γ) s f g) Q := by
  cases s with
  | inl a => exact hf a hs
  | inr b => exact hg b hs

/-- Lift-expression combinators for `∀ a, m = ok a → P a`. -/
theorem okPred_ok {α : Type} {a : α} {P : α → Prop} (h : P a) :
    ∀ x, Result.ok a = ok x → P x := by
  intro x hx; cases Result.ok_injective hx; exact h

theorem okPred_fail {α : Type} {e : Aeneas.Std.Error} {P : α → Prop} :
    ∀ x, Result.fail (α := α) e = ok x → P x := by
  intro _ hx; simp at hx

theorem okPred_bind {α β : Type} {mx : Result α} {f : α → Result β} {P : β → Prop}
    (hf : ∀ a b, f a = ok b → P b) :
    ∀ b, (mx >>= f) = ok b → P b := by
  intro b hb
  obtain ⟨a, -, hfa⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
  exact hf a b hfa

theorem okPred_aeneas_bind {α β : Type} {mx : Result α} {f : α → Result β} {P : β → Prop}
    (hf : ∀ a b, f a = ok b → P b) :
    ∀ b, Aeneas.Std.bind mx f = ok b → P b := by
  intro b hb
  obtain ⟨a, -, hfa⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
  exact hf a b hfa

theorem okPred_prod_cases {α β γ : Type} {p : α × β} {f : α → β → Result γ}
    {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hp : Pa p.1 ∧ Pb p.2)
    (hf : ∀ a b, Pa a → Pb b → ∀ c, f a b = ok c → Q c) :
    ∀ c, Prod.casesOn (motive := fun _ => Result γ) p f = ok c → Q c := by
  cases p with | mk a b => exact hf a b hp.1 hp.2

theorem okPred_result_cases {α ε γ : Type} {r : core.result.Result α ε}
    {fok : α → Result γ} {ferr : ε → Result γ} {Pa : α → Prop} {Q : γ → Prop}
    (hr : core.result.Result.casesOn (motive := fun _ => Prop) r Pa (fun _ => True))
    (hok : ∀ a, Pa a → ∀ c, fok a = ok c → Q c)
    (herr : ∀ e c, ferr e = ok c → Q c) :
    ∀ c, core.result.Result.casesOn (motive := fun _ => Result γ) r fok ferr = ok c → Q c := by
  cases r with
  | Ok a => exact hok a hr
  | Err e => exact herr e

theorem okPred_dite {α : Type} {p : Prop} [Decidable p]
    {t : p → Result α} {e : ¬ p → Result α} {Q : α → Prop}
    (ht : ∀ h a, t h = ok a → Q a) (he : ∀ h a, e h = ok a → Q a) :
    ∀ a, dite p t e = ok a → Q a := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem okPred_ite {α : Type} {p : Prop} [Decidable p]
    {t e : Result α} {Q : α → Prop}
    (ht : p → ∀ a, t = ok a → Q a) (he : ¬ p → ∀ a, e = ok a → Q a) :
    ∀ a, ite p t e = ok a → Q a := by
  split
  · exact ht ‹_›
  · exact he ‹_›

theorem okPred_bool_cases {α : Type} {b : Bool} {f e : Result α} {Q : α → Prop}
    (hf : ∀ a, f = ok a → Q a) (he : ∀ a, e = ok a → Q a) :
    ∀ a, Bool.casesOn (motive := fun _ => Result α) b f e = ok a → Q a := by
  cases b <;> assumption

theorem okPred_option_cases {α β : Type} {o : Option α}
    {fn : Result β} {fs : α → Result β} {Q : β → Prop}
    (hn : ∀ b, fn = ok b → Q b) (hs : ∀ a b, fs a = ok b → Q b) :
    ∀ b, Option.casesOn (motive := fun _ => Result β) o fn fs = ok b → Q b := by
  cases o with
  | none => exact hn
  | some a => exact hs a

theorem okPred_uncurry {α β γ : Type} {f : α → β → Result γ} {p : α × β}
    {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hp : Pa p.1 ∧ Pb p.2)
    (hf : ∀ a b, Pa a → Pb b → ∀ c, f a b = ok c → Q c) :
    ∀ c, Aeneas.Std.uncurry f p = ok c → Q c := by
  cases p with | mk a b => exact hf a b hp.1 hp.2

theorem resTrue {α ε : Type} (r : core.result.Result α ε) :
    core.result.Result.casesOn (motive := fun _ => Prop) r (fun _ => True) (fun _ => True) := by
  cases r <;> trivial

theorem sumTrue {α β : Type} (s : α ⊕ β) :
    Sum.casesOn (motive := fun _ => Prop) s (fun _ => True) (fun _ => True) := by
  cases s <;> trivial

theorem okPred_sum_cases {α β γ : Type} {s : α ⊕ β}
    {f : α → Result γ} {g : β → Result γ}
    {Pa : α → Prop} {Pb : β → Prop} {Q : γ → Prop}
    (hs : Sum.casesOn (motive := fun _ => Prop) s Pa Pb)
    (hf : ∀ a, Pa a → ∀ c, f a = ok c → Q c)
    (hg : ∀ b, Pb b → ∀ c, g b = ok c → Q c) :
    ∀ c, Sum.casesOn (motive := fun _ => Result γ) s f g = ok c → Q c := by
  cases s with
  | inl a => exact hf a hs
  | inr b => exact hg b hs

theorem okPred_bind_guard {α β : Type} {mx : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hmx : ∀ a, mx = ok a → P a)
    (hf : ∀ a, P a → ∀ b, f a = ok b → Q b) :
    ∀ b, (mx >>= f) = ok b → Q b := by
  intro b hb
  obtain ⟨a, ha, hfa⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
  exact hf a (hmx a ha) b hfa

theorem okPred_aeneas_bind_guard {α β : Type} {mx : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hmx : ∀ a, mx = ok a → P a)
    (hf : ∀ a, P a → ∀ b, f a = ok b → Q b) :
    ∀ b, Aeneas.Std.bind mx f = ok b → Q b := by
  intro b hb
  obtain ⟨a, ha, hfa⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
  exact hf a (hmx a ha) b hfa

end Leap.Host.FilePublication
